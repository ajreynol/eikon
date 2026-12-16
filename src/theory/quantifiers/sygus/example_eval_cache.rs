//! Port of src/theory/quantifiers/sygus/example_eval_cache.{h,cpp}.
//!
//! This class caches the evaluation of nodes on a fixed list of examples.
//!
//! eikon: the enumerator value manager owns this class and lends it to the
//! synthesis conjecture, the enumerator callback and the invariance tests
//! (cvc5: a `std::unique_ptr` handed out as a pointer), so it lives in an
//! `Rc` and its members are in `RefCell`s, so that its methods take `&self`
//! (docs/porting.md, "Conventions decided by an agent"). It keeps the sygus
//! term database by a `Weak` (docs/porting.md, "Mutual references"). The
//! `Trace` statements are not ported.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::expr::node::Node;
use crate::expr::node_trie::NodeTrie;
use crate::expr::type_node::TypeNode;
use crate::theory::quantifiers::sygus::example_min_eval::{EmeEvalTds, ExampleMinEval};
use crate::theory::quantifiers::sygus::term_database_sygus::TermDbSygus;
use crate::{Assert, AssertEqual};

/// ExampleEvalCache
///
/// This class caches the evaluation of nodes on a fixed list of examples. It
/// serves two purposes:
/// (1) To maintain a cache of the results of evaluation of nodes so that
/// evaluation is not recomputed in different contexts, and
/// (2) To maintain a trie of terms indexed by their evaluation on the list
/// of examples to recognize when two terms are equivalent up to examples.
///
/// This class is associated with a function to synthesize and an enumerator,
/// which determine which examples are taken from the conjecture and how
/// to evaluate builtin terms.
///
/// The use of (1) is required since we may be interested in computing the
/// evaluation of terms on a fixed set of points P, and reusing it in multiple
/// contexts, including:
/// - Computing whether a term evaluates the same as another one on P,
/// - Computing which I/O pairs a term satisfies (for decision tree learning)
///   whose inputs are P,
/// - Checking whether the term satisfies refinement lemmas where the function
///   to synthesize is solely applied to points in P.
///
/// A typical use case of (2) is the following.
/// During search, the extension of quantifier-free datatypes procedure for
/// SyGuS datatypes may ask this class whether current candidates can be
/// discarded based on inferring when two candidate solutions are equivalent
/// up to examples. For example, the candidate solutions:
///     f = \x ite( x < 0, x+1, x ) and f = \x x
/// are equivalent up to examples on a conjecture like:
///     exists f. f(0) = 1 ^ f(5) = 2 ^ f(6) = 3
/// since they have the same value on the points x = 0,5,6. Hence, we need only
/// consider one of them. The interface for querying this is
///       ExampleEvalCache::addSearchVal(...).
/// For details, see Reynolds et al. SYNT 2017.
pub struct ExampleEvalCache {
    /// Pointer to the sygus term database
    d_tds: Weak<TermDbSygus>,
    /// pointer to the example inference class
    d_examples: RefCell<Vec<Vec<Node>>>,
    /// The SyGuS type of the enumerator
    d_stn: TypeNode,
    /// Whether we should index search values. This flag is false if the
    /// enumerator of this class is variable agnostic.
    d_indexSearchVals: bool,
    /// trie of search values
    ///
    /// This trie is an index of candidate solutions for PBE synthesis and their
    /// (concrete) evaluation on the set of input examples. For example, if the
    /// set of input examples for (x,y) is (0,1), (1,3), then:
    ///   term x is indexed by 0,1
    ///   term x+y is indexed by 1,4
    ///   term 0 is indexed by 0,0.
    /// This is used for symmetry breaking in quantifier-free reasoning
    /// about SyGuS datatypes.
    d_trie: RefCell<BTreeMap<TypeNode, NodeTrie>>,
    /// cache for evaluate
    d_exOutCache: RefCell<BTreeMap<Node, Vec<Node>>>,
}

impl ExampleEvalCache {
    /// Construct this class
    ///
    /// This initializes this class for function-to-synthesize f and enumerator
    /// e. In particular, the terms that will be evaluated by this class
    /// are builtin terms that the analog of values taken by enumerator e that
    /// is associated with f.
    pub fn new(tds: &Rc<TermDbSygus>, e: &Node) -> Self {
        let d_indexSearchVals = !tds.isVariableAgnosticEnumerator(e);
        ExampleEvalCache {
            d_tds: Rc::downgrade(tds),
            d_examples: RefCell::new(Vec::new()),
            d_stn: e.getType(None),
            d_indexSearchVals,
            d_trie: RefCell::new(BTreeMap::new()),
            d_exOutCache: RefCell::new(BTreeMap::new()),
        }
    }

    /// Add example to the list of examples maintained by this class.
    pub fn addExample(&self, ex: &[Node]) {
        self.d_examples.borrow_mut().push(ex.to_vec());
    }

    /// Add search value
    ///
    /// This function can be called by the extension of quantifier-free
    /// datatypes procedure for SyGuS datatypes or the SyGuS fast enumerator
    /// when we are considering a value of enumerator e passed to the
    /// constructor of this class whose analog in the signature of builtin
    /// theory is bvr.
    ///
    /// The type tn passed to this function is the sygus type of the term whose
    /// builtin equivalent is bvr. Terms with distinct types must be cached
    /// independently since two sygus types may not generate the same terms.
    ///
    /// This returns either:
    /// - A term that is equivalent to bvr up to examples that was passed as
    ///   the argument to a previous call to addSearchVal, or
    /// - bvr, indicating that no previous terms are equivalent to bvr up to
    ///   examples,
    /// - null, indicating that symmetry breaking could not be applied (e.g.
    ///   if the enumerator of this class is variable agnostic).
    ///
    /// If this method returns bvr (indicating it is not redundant), the
    /// result of the evaluation of bvr is cached by this class, and can be
    /// later accessed by evaluateVec below.
    pub fn addSearchVal(&self, tn: &TypeNode, bv: &Node) -> Node {
        if !self.d_indexSearchVals {
            // not indexing search values
            return Node::null();
        }
        let mut vals: Vec<Node> = Vec::new();
        self.evaluateVec(bv, &mut vals, Some(true));
        let ret = self
            .d_trie
            .borrow_mut()
            .entry(tn.clone())
            .or_default()
            .addOrGetTerm(bv, &vals);
        // Only save the cache data if necessary: if the enumerated term
        // is redundant, its cached data will not be used later and thus should
        // be discarded. This applies also to the case where the evaluation
        // was cached prior to this call.
        if ret != *bv {
            self.clearEvaluationCache(bv);
        }
        AssertEqual!(ret.getType(None), bv.getType(None));
        ret
    }

    //----------------------------------- evaluating terms
    /// Evaluate vector
    ///
    /// This adds to exOut the result of evaluating builtin term bv on the set
    /// of examples managed by this class. Term bv is the builtin version of a
    /// term generated for enumerator e that is associated with a
    /// function-to-synthesize f, which were passed to the constructor of this
    /// class. It stores the resulting output for each example in exOut.
    ///
    /// If doCache is true, the result of the evaluation is cached internally.
    ///
    /// eikon: `doCache = false` is the default, `None`.
    pub fn evaluateVec(&self, bv: &Node, exOut: &mut Vec<Node>, doCache: Option<bool>) {
        let doCache = doCache.unwrap_or(false);
        // is it in the cache?
        if let Some(it) = self.d_exOutCache.borrow().get(bv) {
            exOut.extend(it.iter().cloned());
            return;
        }
        // get the evaluation
        self.evaluateVecInternal(bv, exOut);
        // store in cache if necessary
        if doCache {
            let mut cache = self.d_exOutCache.borrow_mut();
            let eocv = cache.entry(bv.clone()).or_default();
            eocv.extend(exOut.iter().cloned());
        }
    }

    /// evaluate builtin
    ///
    /// This returns the evaluation of bn on the i^th example for the
    /// function-to-synthesis associated with enumerator e. If there are not at
    /// least i examples, it returns the rewritten form of bn. For example, if
    /// bn = x+5, e is an enumerator for f in the example [EX#1] from SygusPbe,
    /// then
    ///   evaluateBuiltin( tn, bn, e, 0 ) = 7
    ///   evaluateBuiltin( tn, bn, e, 1 ) = 9
    ///   evaluateBuiltin( tn, bn, e, 2 ) = 10
    pub fn evaluate(&self, bn: &Node, i: u32) -> Node {
        Assert!((i as usize) < self.d_examples.borrow().len());
        let ex = self.d_examples.borrow()[i as usize].clone();
        self.d_tds.get().evaluateBuiltin(&self.d_stn, bn, &ex, None)
    }

    /// clear evaluation cache for bv
    pub fn clearEvaluationCache(&self, bv: &Node) {
        Assert!(self.d_exOutCache.borrow().contains_key(bv));
        self.d_exOutCache.borrow_mut().remove(bv);
    }

    /// clear the entire evaluation cache
    pub fn clearEvaluationAll(&self) {
        self.d_exOutCache.borrow_mut().clear();
    }
    //----------------------------------- end evaluating terms

    /// Version of evaluateVec that does not do caching
    fn evaluateVecInternal(&self, bv: &Node, exOut: &mut Vec<Node>) {
        // use ExampleMinEval
        let tds = self.d_tds.get();
        let ti = tds.getTypeInfo(&self.d_stn);
        let varlist: Vec<Node> = ti.getVarList().clone();
        let emetds = EmeEvalTds::new(&tds, &self.d_stn);
        let mut eme = ExampleMinEval::new(bv, &varlist, &emetds);
        let esize = self.d_examples.borrow().len();
        for j in 0..esize {
            let ex = self.d_examples.borrow()[j].clone();
            let res = eme.evaluate(&ex);
            exOut.push(res);
        }
    }
}
