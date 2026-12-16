//! Port of src/theory/quantifiers/sygus/example_infer.{h,cpp}.
//!
//! Utility for inferring whether a formula is in examples form
//! (functions applied to concrete arguments only).
//!
//! eikon: the synthesis conjecture owns this class and lends it (cvc5's
//! `getExampleInfer` returns a pointer to it), so its members are in
//! `RefCell`s and its methods take `&self`. The `Trace` statements, and the
//! code under `TraceIsOn`, are not ported.
//!
//! Left out: `isExamples` and its member `d_isExamples`, which the
//! constructor sets to false, nothing sets to true, and nothing reads
//! (cvc5-changes.md, "Code that nothing reaches").

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::Rc;

use crate::expr::node::Node;
use crate::expr::node_manager::NodeManager;
use crate::theory::quantifiers::quant_util::QuantPhaseReq;
use crate::util::hash::HashSet;
use crate::{Assert, DebugUnhandled, Kind};

/// Example Inference
///
/// This class determines whether a formula "has examples", for details
/// see the method hasExamples below. This is important for certain
/// optimizations in enumerative SyGuS, include example-based symmetry breaking
/// (discarding terms that are equivalent to a previous one up to examples).
///
/// Additionally, it provides helper methods for retrieving the examples
/// for a function-to-synthesize and for evaluating terms under the inferred
/// set of examples.
pub struct ExampleInfer {
    /// Pointer to the node manager
    d_nm: Rc<NodeManager>,
    /// For each candidate variable f (a function-to-synthesize), whether the
    /// conjecture has examples for that function. In other words, all
    /// occurrences of f are applied to constants only.
    d_examples_invalid: RefCell<BTreeMap<Node, bool>>,
    /// For each function-to-synthesize , whether the conjecture is purely PBE
    /// for f. In other words, is the specification for f a set of concrete I/O
    /// pairs? An example of a conjecture for which d_examples_invalid is false
    /// but d_examplesOut_invalid is true is:
    ///   exists f. forall x. ( f( 0 ) > 2 )
    /// another example is:
    ///   exists f. forall x. f( 0 ) = 2 V f( 3 ) = 3
    /// since the formula is not a conjunction (the example values are not
    /// entailed). However, the domain of f in both cases is finite, which can
    /// be used for search space pruning.
    d_examplesOut_invalid: RefCell<BTreeMap<Node, bool>>,
    /// For each function-to-synthesize f, the list of concrete inputs to f.
    d_examples: RefCell<BTreeMap<Node, Vec<Vec<Node>>>>,
    /// For each function-to-synthesize f, the list of outputs according to the
    /// I/O specification for f.
    /// The vector d_examplesOut[f] is valid only if
    /// d_examplesOut_invalid[f]=true.
    d_examplesOut: RefCell<BTreeMap<Node, Vec<Node>>>,
    /// the list of example terms
    /// For example, if exists f. f( 1 ) = 3 ^ f( 2 ) = 4 is our conjecture,
    /// this is f( 1 ), f( 2 ).
    d_examplesTerm: RefCell<BTreeMap<Node, Vec<Node>>>,
    /// Map from example input terms to their output, for the example above,
    /// this is { f( 0 ) -> 2, f( 5 ) -> 7, f( 6 ) -> 8 }.
    d_exampleTermMap: RefCell<BTreeMap<Node, Node>>,
}

impl ExampleInfer {
    pub fn new(nm: &NodeManager) -> Self {
        ExampleInfer {
            d_nm: nm.this(),
            d_examples_invalid: RefCell::new(BTreeMap::new()),
            d_examplesOut_invalid: RefCell::new(BTreeMap::new()),
            d_examples: RefCell::new(BTreeMap::new()),
            d_examplesOut: RefCell::new(BTreeMap::new()),
            d_examplesTerm: RefCell::new(BTreeMap::new()),
            d_exampleTermMap: RefCell::new(BTreeMap::new()),
        }
    }

    /// initialize
    ///
    /// This method initializes the data of this class so that examples are
    /// inferred for functions-to-synthesize candidates in n, where
    /// n is the "base instantiation" of the deep-embedding version of the
    /// synthesis conjecture under candidates (see SynthConjecture::d_base_inst).
    ///
    /// Returns false if and only if n has a conflicting example input/output,
    /// for example if n is ( f(0) = 1 ^ f(0) = 2 ).
    pub fn initialize(&self, n: &Node, candidates: &[Node]) -> bool {
        for v in candidates {
            self.d_examples
                .borrow_mut()
                .entry(v.clone())
                .or_default()
                .clear();
            self.d_examplesOut
                .borrow_mut()
                .entry(v.clone())
                .or_default()
                .clear();
            self.d_examplesTerm
                .borrow_mut()
                .entry(v.clone())
                .or_default()
                .clear();
        }
        let mut visited: BTreeMap<(bool, bool), HashSet<Node>> = BTreeMap::new();
        // n is negated conjecture
        self.collectExamples(n, &mut visited, true, false)
    }

    /// Is the enumerator e associated with examples? This is true if the
    /// function-to-synthesize associated with e is only applied to concrete
    /// arguments. Notice that the conjecture need not be in PBE form for this
    /// to be the case. For example, f has examples in:
    ///   exists f. f( 1 ) = 3 ^ f( 2 ) = 4
    ///   exists f. f( 45 ) > 0 ^ f( 99 ) > 0
    ///   exists f. forall x. ( x > 5 => f( 4 ) < x )
    /// It does not have examples in:
    ///   exists f. forall x. f( x ) > 5
    ///   exists f. f( f( 4 ) ) = 5
    /// This class implements techniques for functions-to-synthesize that
    /// have examples. In particular, the method addSearchVal below can be
    /// called.
    pub fn hasExamples(&self, f: &Node) -> bool {
        if !self.d_examples_invalid.borrow().contains_key(f) {
            return self.d_examples.borrow().contains_key(f);
        }
        false
    }

    /// get number of examples for enumerator e
    pub fn getNumExamples(&self, f: &Node) -> u32 {
        if let Some(it) = self.d_examples.borrow().get(f) {
            return it.len() as u32;
        }
        0
    }

    /// Get the input arguments for i^th example for function-to-synthesize f,
    /// which is added to the vector ex.
    pub fn getExample(&self, f: &Node, i: u32, ex: &mut Vec<Node>) {
        Assert!(!f.isNull());
        if let Some(it) = self.d_examples.borrow().get(f) {
            Assert!((i as usize) < it.len());
            ex.extend(it[i as usize].iter().cloned());
        } else {
            DebugUnhandled!();
        }
    }

    /// get example terms
    ///
    /// Add the list of example terms (see d_examplesTerm below) for
    /// function-to-synthesize f to the vector exTerms.
    pub fn getExampleTerms(&self, f: &Node, exTerms: &mut Vec<Node>) {
        let terms = self.d_examplesTerm.borrow();
        let Some(itt) = terms.get(f) else {
            return;
        };
        exTerms.extend(itt.iter().cloned());
    }

    /// Get the output value of the i^th example for enumerator e, or null if
    /// it does not exist (an example does not have an associate output if it
    /// is not a top-level equality).
    pub fn getExampleOut(&self, f: &Node, i: u32) -> Node {
        Assert!(!f.isNull());
        if let Some(it) = self.d_examplesOut.borrow().get(f) {
            Assert!((i as usize) < it.len());
            return it[i as usize].clone();
        }
        DebugUnhandled!();
        Node::null()
    }

    /// Is example output valid? Returns true if all examples are associated
    /// with an output value, e.g. they return a non-null value for
    /// getExampleOut above.
    pub fn hasExamplesOut(&self, f: &Node) -> bool {
        !self.d_examplesOut_invalid.borrow().contains_key(f)
    }

    /// collect the PBE examples in n
    /// This is called on the input conjecture, and will populate the above
    /// vectors, where hasPol/pol denote the polarity of n in the conjecture.
    /// This function returns false if it finds two examples that are
    /// contradictory.
    ///
    /// visited[b] stores the cache of nodes we have visited with (hasPol, pol).
    fn collectExamples(
        &self,
        n: &Node,
        visited: &mut BTreeMap<(bool, bool), HashSet<Node>>,
        hasPol: bool,
        pol: bool,
    ) -> bool {
        let cacheIndex = (hasPol, pol);
        if visited.entry(cacheIndex).or_default().contains(n) {
            // already visited
            return true;
        }
        visited.entry(cacheIndex).or_default().insert(n.clone());
        let mut neval = Node::null();
        let mut n_output = Node::null();
        let mut neval_is_evalapp = false;
        if n.getKind() == Kind::DT_SYGUS_EVAL {
            neval = n.clone();
            if hasPol {
                n_output = self.d_nm.mkConst(&pol);
            }
            neval_is_evalapp = true;
        } else if n.getKind() == Kind::EQUAL && hasPol && pol {
            for r in 0..2 {
                if n[r].getKind() == Kind::DT_SYGUS_EVAL {
                    neval = Node::from(&n[r]);
                    if n[1 - r].isConst() {
                        n_output = Node::from(&n[1 - r]);
                    }
                    neval_is_evalapp = true;
                    break;
                }
            }
        }
        // is it an evaluation function?
        if neval_is_evalapp && self.d_examples.borrow().contains_key(&neval[0]) {
            // If n_output is null, then neval does not have a constant value
            // If n_output is non-null, then neval is constrained to always be
            // that value.
            if !n_output.isNull() {
                let mut exampleTermMap = self.d_exampleTermMap.borrow_mut();
                match exampleTermMap.get(&neval) {
                    None => {
                        exampleTermMap.insert(neval.clone(), n_output.clone());
                    }
                    Some(itet) => {
                        if *itet != n_output {
                            // We have a conflicting pair f( c ) = d1 ^ f( c ) =
                            // d2 for d1 != d2, the conjecture is infeasible.
                            return false;
                        }
                    }
                }
            }
            // get the evaluation head
            let eh = Node::from(&neval[0]);
            let itx = self.d_examples_invalid.borrow().contains_key(&eh);
            if !itx {
                // have we already processed this as an example term?
                let processed = self
                    .d_examplesTerm
                    .borrow_mut()
                    .entry(eh.clone())
                    .or_default()
                    .contains(&neval);
                if !processed {
                    // collect example
                    let mut success = true;
                    let mut ex: Vec<Node> = Vec::new();
                    for j in 1..neval.getNumChildren() {
                        if !neval[j].isConst() {
                            success = false;
                            break;
                        }
                        ex.push(Node::from(&neval[j]));
                    }
                    if success {
                        self.d_examples
                            .borrow_mut()
                            .entry(eh.clone())
                            .or_default()
                            .push(ex);
                        self.d_examplesOut
                            .borrow_mut()
                            .entry(eh.clone())
                            .or_default()
                            .push(n_output.clone());
                        self.d_examplesTerm
                            .borrow_mut()
                            .entry(eh.clone())
                            .or_default()
                            .push(neval.clone());
                        if n_output.isNull() {
                            self.d_examplesOut_invalid
                                .borrow_mut()
                                .insert(eh.clone(), true);
                        } else {
                            Assert!(n_output.isConst());
                            // finished processing this node if it was an I/O
                            // pair
                            return true;
                        }
                    } else {
                        self.d_examples_invalid
                            .borrow_mut()
                            .insert(eh.clone(), true);
                        self.d_examplesOut_invalid
                            .borrow_mut()
                            .insert(eh.clone(), true);
                    }
                }
            }
        }
        for i in 0..n.getNumChildren() {
            let mut newHasPol = false;
            let mut newPol = false;
            QuantPhaseReq::getEntailPolarity(n, i, hasPol, pol, &mut newHasPol, &mut newPol);
            if !self.collectExamples(&Node::from(&n[i]), visited, newHasPol, newPol) {
                return false;
            }
        }
        true
    }
}
