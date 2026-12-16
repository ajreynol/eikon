//! Port of src/theory/quantifiers/sygus_sampler.{h,cpp}.
//!
//! sygus_sampler
//!
//! eikon: `SygusSampler` declares virtual methods, but no class derives from
//! it, so it is a struct whose methods are inherent; it implements the trait
//! `LazyTrieEvaluator`. The expression miners and the candidate rewrite
//! filter point to the sampler that their owner owns, so it lives in an `Rc`
//! and they keep a `Weak` (docs/porting.md, "Mutual references"); its methods
//! take `&self`, with its state in `Cell`s and `RefCell`s. The nested class
//! `PtTrie` sits beside it (docs/porting.md, "Conventions"). Where cvc5
//! indexes a map with `operator[]`, which inserts a default value, eikon does
//! the same. The `Trace` statements are not ported.
//!
//! The alphabet of random strings is collected in a hash set, so its order,
//! and with it the strings that a random choice of letters makes, is that of
//! eikon's hash sets (docs/porting.md, "Hash tables iterate in their own
//! order").
//!
//! Simplified, as safe mode fixes the options:
//! - `--sygus-sample-grammar` is expert and on, and cvc5 never sets it, so
//!   the sample points always start from the grammar where there is one.
//! - `--sygus-rr-synth-filter-order` and `--sygus-rr-synth-filter-nl`, the
//!   arguments that the only caller of `checkVariables`, the candidate
//!   rewrite filter, passes it, are expert, on and off: so `checkVariables`
//!   checks only the order of the variables, and takes no flags.
//!
//! Left out, for what safe mode excludes: the floating-point values of
//! `getRandomValue` (and with them `--sygus-sample-fp-uniform`), as safe
//! mode disables the theory.
//!
//! Also left out (cvc5-changes.md, "Code that nothing reaches"):
//! `isContiguous`, `isOrdered`, `isLinear` and `getDiffSamplePointIndex`,
//! which nothing calls, and the members `d_use_sygus_type`, which nothing
//! reads, and `d_builtin_to_sygus` and `d_type_consts`, which nothing uses.

use std::cell::{Cell, Ref, RefCell};
use std::collections::BTreeMap;
use std::rc::Rc;

use crate::Assert;
use crate::expr::kind::Kind;
use crate::expr::node::{Node, TNode};
use crate::expr::type_node::TypeNode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::datatypes::sygus_datatype_utils as utils;
use crate::theory::quantifiers::lazy_trie::{LazyTrie, LazyTrieEvaluator};
use crate::theory::quantifiers::term_enumeration::TermEnumeration;
use crate::util::hash::HashSet;
use crate::util::random::Random;
use crate::util::rational::Rational;
use crate::util::sampler::Sampler;
use crate::util::string::String;

/// SygusSampler
///
/// This class can be used to test whether two expressions are equivalent
/// by random sampling. We use this class for the following options:
///
/// sygus-rr-synth: synthesize candidate rewrite rules by finding two terms
/// t1 and t2 do not rewrite to the same term, but are identical when
/// considering a set of sample points, and
///
/// sygus-rr-verify: detect unsound rewrite rules by finding two terms t1 and
/// t2 that rewrite to the same term, but not identical when considering a set
/// of sample points.
///
/// To use this class:
/// (1) Call initialize( tds, f, nsamples) where f is sygus datatype term.
/// (2) For terms n1....nm enumerated that correspond to builtin analog of
/// sygus term f, we call registerTerm( n1 )....registerTerm( nm ). It may be
/// the case that registerTerm( ni ) returns nj for some j < i. In this case,
/// we have that ni and nj are equivalent under the sample points in this
/// class.
///
/// For example, say the grammar for f is:
///   A = 0 | 1 | x | y | A+A | ite( B, A, A )
///   B = A <= A
/// If we call initialize( tds, f, 5 ), this class will generate 5 random
/// sample points for (x,y), say (0,0), (1,1), (0,1), (1,0), (2,2). The return
/// values of successive calls to registerTerm are listed below.
///   registerTerm( 0 ) -> 0
///   registerTerm( x ) -> x
///   registerTerm( x+y ) -> x+y
///   registerTerm( y+x ) -> x+y
///   registerTerm( x+ite(x <= 1+1, 0, y ) ) -> x
/// Notice that the number of sample points can be configured for the above
/// options using sygus-samples=N.
pub struct SygusSampler {
    base: EnvObj,
    /// term enumerator object (used for random sampling)
    d_tenum: TermEnumeration,
    /// samples
    d_samples: RefCell<Vec<Vec<Node>>>,
    /// a trie for samples
    d_samples_trie: RefCell<PtTrie>,
    /// the sygus type for this sampler (if applicable).
    d_ftn: RefCell<TypeNode>,
    /// all variables we are sampling values for
    d_vars: RefCell<Vec<Node>>,
    /// type variables
    ///
    /// We group variables according to "type ids". Two variables have the
    /// same type id if they have indistinguishable status according to this
    /// sampler. This is a finer-grained grouping than types. For example, two
    /// variables of the same type may have different type ids if they occur
    /// as constructors of a different set of sygus types in the grammar we
    /// are considering. For instance, we assign x and y different type ids in
    /// this grammar:
    ///   A -> B + C
    ///   B -> x | 0 | 1
    ///   C -> y
    /// Type ids are computed for each variable in d_vars during
    /// initialize(...).
    ///
    /// For each type id, a list of variables in the grammar we are
    /// considering, for that type. These typically correspond to the
    /// arguments of the function-to-synthesize whose grammar we are
    /// considering.
    d_type_vars: RefCell<BTreeMap<u32, Vec<Node>>>,
    /// A map all variables in the grammar we are considering to their index
    /// in d_type_vars.
    d_var_index: RefCell<BTreeMap<Node, u32>>,
    /// Map from variables to the id (the domain of d_type_vars).
    d_type_ids: RefCell<BTreeMap<Node, u32>>,
    /// a lazy trie for each type
    ///
    /// This stores the evaluation of all terms registered to this class.
    ///
    /// Notice if we are registering sygus terms with this class, then terms
    /// are grouped into this trie according to their sygus type, and not
    /// their builtin type. For example, for grammar:
    ///   A -> x | B+1
    ///   B -> x | 0 | 1 | B+B
    /// If we register C^B_+( C^B_x(), C^B_0() ) and C^A_x() with this class,
    /// then x+0 is registered to d_trie[B] and x is registered to d_trie[A],
    /// and no rewrite rule is reported. The reason for this is that otherwise
    /// we would end up reporting many useless rewrites since the same builtin
    /// term can be generated by multiple sygus types (e.g. C^B_x() and
    /// C^A_x()).
    d_trie: RefCell<BTreeMap<TypeNode, LazyTrie>>,
    /// is this sampler valid?
    ///
    /// A sampler can be invalid if sample points cannot be generated for a
    /// type of an argument to function f.
    d_is_valid: Cell<bool>,
    /// map from sygus types to non-variable constructors
    d_rvalue_cindices: RefCell<BTreeMap<TypeNode, Vec<u32>>>,
    /// map from sygus types to non-variable nullary constructors
    d_rvalue_null_cindices: RefCell<BTreeMap<TypeNode, Vec<u32>>>,
    /// the random string alphabet
    d_rstring_alphabet: RefCell<Vec<u32>>,
    /// map from variables to sygus types that include them
    d_var_sygus_types: RefCell<BTreeMap<Node, Vec<TypeNode>>>,
    /// map from constants to sygus types that include them
    d_const_sygus_types: RefCell<BTreeMap<Node, Vec<TypeNode>>>,
}

/// data structure to check duplication of sample points
#[derive(Default)]
struct PtTrie {
    /// the children of this node
    d_children: BTreeMap<Node, PtTrie>,
    /// eikon: whether a point added ends at this node (cvc5-changes.md,
    /// "SygusSampler::PtTrie::add accepts duplicate sample points").
    d_isPoint: bool,
}

impl PtTrie {
    /// add pt to this trie, returns true if pt is not a duplicate.
    ///
    /// eikon: cvc5 answers whether the node the point ends at has no
    /// children, which is true for every point, as all of a sampler's points
    /// have the same length, so it never finds a duplicate. eikon marks the
    /// end of each point and answers whether it was not marked yet
    /// (cvc5-changes.md, "SygusSampler::PtTrie::add accepts duplicate sample
    /// points").
    fn add(&mut self, pt: &[Node]) -> bool {
        let mut curr: &mut PtTrie = self;
        for p in pt {
            curr = curr.d_children.entry(p.clone()).or_default();
        }
        !std::mem::replace(&mut curr.d_isPoint, true)
    }

    /// eikon: forget the points added, as `initializeSamples` forgets the
    /// samples (cvc5-changes.md, "SygusSampler::PtTrie::add accepts
    /// duplicate sample points").
    fn clear(&mut self) {
        self.d_children.clear();
        self.d_isPoint = false;
    }
}

impl SygusSampler {
    pub fn new(env: &Rc<Env>) -> Self {
        Self {
            base: EnvObj::new(env),
            d_tenum: TermEnumeration::new(None),
            d_samples: RefCell::new(Vec::new()),
            d_samples_trie: RefCell::new(PtTrie::default()),
            d_ftn: RefCell::new(TypeNode::null()),
            d_vars: RefCell::new(Vec::new()),
            d_type_vars: RefCell::new(BTreeMap::new()),
            d_var_index: RefCell::new(BTreeMap::new()),
            d_type_ids: RefCell::new(BTreeMap::new()),
            d_trie: RefCell::new(BTreeMap::new()),
            d_is_valid: Cell::new(false),
            d_rvalue_cindices: RefCell::new(BTreeMap::new()),
            d_rvalue_null_cindices: RefCell::new(BTreeMap::new()),
            d_rstring_alphabet: RefCell::new(Vec::new()),
            d_var_sygus_types: RefCell::new(BTreeMap::new()),
            d_const_sygus_types: RefCell::new(BTreeMap::new()),
        }
    }

    /// initialize
    ///
    /// tn : the return type of terms we will be testing with this class,
    /// vars : the variables we are testing substitutions for,
    /// nsamples : number of sample points this class will test,
    /// unique_type_ids : if this is set to true, then we consider each
    /// variable in vars to have a unique "type id". A type id is a
    /// finer-grained notion of type that is used to determine when a rewrite
    /// rule is redundant.
    pub fn initialize(
        &self,
        _tn: &TypeNode,
        vars: &[Node],
        nsamples: u32,
        unique_type_ids: Option<bool>,
    ) {
        let unique_type_ids = unique_type_ids.unwrap_or(false);
        self.d_is_valid.set(true);
        *self.d_ftn.borrow_mut() = TypeNode::null();
        self.d_type_vars.borrow_mut().clear();
        self.d_vars.borrow_mut().clear();
        self.d_rvalue_cindices.borrow_mut().clear();
        self.d_rvalue_null_cindices.borrow_mut().clear();
        self.d_rstring_alphabet.borrow_mut().clear();
        self.d_var_sygus_types.borrow_mut().clear();
        self.d_const_sygus_types.borrow_mut().clear();
        self.d_vars.borrow_mut().extend(vars.iter().cloned());
        let mut type_to_type_id: BTreeMap<TypeNode, u32> = BTreeMap::new();
        let mut type_id_counter: u32 = 0;
        let d_vars = self.d_vars.borrow().clone();
        for sv in &d_vars {
            let svt = sv.getType(None);
            let mut tnid: u32 = 0;
            if unique_type_ids {
                tnid = type_id_counter;
                type_id_counter += 1;
            } else {
                match type_to_type_id.get(&svt) {
                    None => {
                        type_to_type_id.insert(svt, type_id_counter);
                        type_id_counter += 1;
                    }
                    Some(&id) => {
                        tnid = id;
                    }
                }
            }
            self.d_var_index.borrow_mut().insert(
                sv.clone(),
                self.d_type_vars.borrow_mut().entry(tnid).or_default().len() as u32,
            );
            self.d_type_vars
                .borrow_mut()
                .entry(tnid)
                .or_default()
                .push(sv.clone());
            self.d_type_ids.borrow_mut().insert(sv.clone(), tnid);
        }
        self.initializeSamples(nsamples);
    }

    /// initialize sygus
    ///
    /// qe : pointer to quantifiers engine,
    /// f : a term of some SyGuS datatype type whose values we will be
    /// testing under the free variables in the grammar of f,
    /// nsamples : number of sample points this class will test,
    /// useSygusType : whether we will register terms with this sampler that
    /// have the same type as f. If this flag is false, then we will be
    /// registering terms of the analog of the type of f, that is, the builtin
    /// type that f's type encodes in the deep embedding.
    pub fn initializeSygus(&self, ftn: &TypeNode, nsamples: u32) {
        self.d_is_valid.set(true);
        *self.d_ftn.borrow_mut() = ftn.clone();
        let d_ftn = self.d_ftn.borrow().clone();
        Assert!(d_ftn.isDatatype());
        let dt = d_ftn.getDType();
        Assert!(dt.isSygus());

        self.d_vars.borrow_mut().clear();
        self.d_type_vars.borrow_mut().clear();
        self.d_var_index.borrow_mut().clear();
        self.d_type_vars.borrow_mut().clear();
        self.d_rvalue_cindices.borrow_mut().clear();
        self.d_rvalue_null_cindices.borrow_mut().clear();
        self.d_var_sygus_types.borrow_mut().clear();
        // get the sygus variable list
        let var_list = dt.getSygusVarList();
        if !var_list.isNull() {
            for sv in &var_list {
                self.d_vars.borrow_mut().push(sv.into());
            }
        }
        // register sygus type
        self.registerSygusType(&d_ftn);
        // Variables are associated with type ids based on the set of sygus
        // types they appear in.
        let mut var_to_type_id: BTreeMap<Node, u32> = BTreeMap::new();
        let mut type_id_counter: u32 = 0;
        let d_vars = self.d_vars.borrow().clone();
        for sv in &d_vars {
            let svt = sv.getType(None);
            // is it equivalent to a previous variable?
            //
            // cvc5 iterates over the map while it inserts sv into it; sv,
            // which it may then visit, maps to its own id, so the keys of the
            // map before the loop are the ones that matter.
            let keys: Vec<Node> = var_to_type_id.keys().cloned().collect();
            for svc in keys {
                if svc.getType(None) == svt {
                    let mut vst = self.d_var_sygus_types.borrow_mut();
                    let sv_types = vst.entry(sv.clone()).or_default().clone();
                    let svc_types = vst.entry(svc.clone()).or_default();
                    if sv_types.len() == svc_types.len() {
                        let mut success = true;
                        for t in 0..sv_types.len() {
                            if sv_types[t] != svc_types[t] {
                                success = false;
                                break;
                            }
                        }
                        if success {
                            let id = var_to_type_id[&svc];
                            var_to_type_id.insert(sv.clone(), id);
                        }
                    }
                }
            }
            if !var_to_type_id.contains_key(sv) {
                var_to_type_id.insert(sv.clone(), type_id_counter);
                type_id_counter += 1;
            }
            let tnid = var_to_type_id[sv];
            self.d_var_index.borrow_mut().insert(
                sv.clone(),
                self.d_type_vars.borrow_mut().entry(tnid).or_default().len() as u32,
            );
            self.d_type_vars
                .borrow_mut()
                .entry(tnid)
                .or_default()
                .push(sv.clone());
            self.d_type_ids.borrow_mut().insert(sv.clone(), tnid);
        }

        self.initializeSamples(nsamples);
    }

    /// initialize samples
    ///
    /// Adds nsamples sample points to d_samples.
    fn initializeSamples(&self, nsamples: u32) {
        self.d_samples.borrow_mut().clear();
        // eikon: and the trie of their points, which cvc5 keeps
        // (cvc5-changes.md, "SygusSampler::PtTrie::add accepts duplicate
        // sample points").
        self.d_samples_trie.borrow_mut().clear();
        let d_vars = self.d_vars.borrow().clone();
        let mut types: Vec<TypeNode> = Vec::new();
        for v in &d_vars {
            let vt = v.getType(None);
            types.push(vt);
        }
        // cvc5 keeps an iterator into d_var_sygus_types for each variable,
        // which nothing inserts into while the samples are made; eikon looks
        // the variable up where cvc5 follows the iterator.

        let mut nduplicates: u32 = 0;
        let mut i: u32 = 0;
        while i < nsamples {
            let mut sample_pt: Vec<Node> = Vec::new();
            for j in 0..types.len() {
                let v = &d_vars[j];
                let mut r = Node::null();
                // choose a random start sygus type, if possible
                let ntypes = self.d_var_sygus_types.borrow().get(v).map(|s| s.len());
                if let Some(ntypes) = ntypes
                    && ntypes > 0
                {
                    let index = Random::getRandom().pick::<usize>(0, ntypes - 1);
                    if index < ntypes {
                        let stn = self.d_var_sygus_types.borrow()[v][index].clone();
                        // currently hard coded to 0.0, 0.5
                        r = self.getSygusRandomValue(&stn, 0.0, 0.5, None);
                    }
                }
                if r.isNull() {
                    r = self.getRandomValue(&types[j]);
                    if r.isNull() {
                        self.d_is_valid.set(false);
                    }
                }
                sample_pt.push(r);
            }
            if self.d_samples_trie.borrow_mut().add(&sample_pt) {
                self.d_samples.borrow_mut().push(sample_pt);
                i += 1;
            } else {
                nduplicates += 1;
                if nduplicates == nsamples * 10 {
                    break;
                }
            }
        }

        self.d_trie.borrow_mut().clear();
    }

    /// register term n with this sampler database
    ///
    /// forceKeep is whether we wish to force that n is chosen as a
    /// representative value in the trie.
    pub fn registerTerm(&self, n: &Node, forceKeep: Option<bool>) -> Node {
        let forceKeep = forceKeep.unwrap_or(false);
        if !self.d_is_valid.get() {
            // do nothing
            return n.clone();
        }
        let tn = n.getType(None);
        // cache based on the (original) type of n
        let ntotal = self.d_samples.borrow().len() as u32;
        self.d_trie
            .borrow_mut()
            .entry(tn)
            .or_default()
            .add(n, self, 0, ntotal, forceKeep)
    }

    /// Compute the variables from the domain of d_var_index that occur in n,
    /// store these in the vector fvs.
    pub fn computeFreeVariables(&self, n: &Node, fvs: &mut Vec<Node>) {
        let mut visited: HashSet<TNode> = HashSet::default();
        let mut visit: Vec<TNode> = Vec::new();
        visit.push(TNode::from(n));
        loop {
            let cur = visit.pop().unwrap();
            if !visited.contains(&cur) {
                visited.insert(cur.clone());
                if cur.isVar() && self.d_var_index.borrow().contains_key(&cur) {
                    fvs.push(cur.clone().into());
                }
                for cn in &cur {
                    visit.push(cn.clone());
                }
            }
            if visit.is_empty() {
                break;
            }
        }
    }

    //--------------------------queries about terms
    /// check variables
    ///
    /// This returns whether n's free variables are in order with respect to
    /// variables in d_type_vars for each type. For instance, if
    /// d_type_vars[id] = { x, y } for some id, then 0, x, x+y are ordered but
    /// y and y+x are not.
    pub fn checkVariables(&self, n: &Node) -> bool {
        // compute free variables in n for each type
        let mut fvs: BTreeMap<u32, Vec<Node>> = BTreeMap::new();

        let mut visited: HashSet<TNode> = HashSet::default();
        let mut visit: Vec<TNode> = Vec::new();
        visit.push(TNode::from(n));
        loop {
            let cur = visit.pop().unwrap();
            if !visited.contains(&cur) {
                visited.insert(cur.clone());
                if cur.isVar() {
                    let itv = self.d_var_index.borrow().get(&cur).copied();
                    if let Some(index) = itv {
                        let tnid = *self
                            .d_type_ids
                            .borrow_mut()
                            .entry(cur.clone().into())
                            .or_default();
                        let fv = fvs.entry(tnid).or_default();
                        // if this variable is out of order
                        if index as usize != fv.len() {
                            return false;
                        }
                        fv.push(cur.clone().into());
                    }
                }
                let nchildren = cur.getNumChildren();
                for j in 0..nchildren {
                    visit.push(cur[(nchildren - j) - 1].clone());
                }
            }
            if visit.is_empty() {
                break;
            }
        }
        true
    }

    /// contains free variables
    ///
    /// Returns true if the free variables of b are a subset of those in a,
    /// where we require a strict subset if strict is true. Free variables are
    /// those that occur in the range d_type_vars.
    pub fn containsFreeVariables(&self, a: &Node, b: &Node, strict: Option<bool>) -> bool {
        let strict = strict.unwrap_or(false);
        // compute free variables in a
        let mut fvs: Vec<Node> = Vec::new();
        self.computeFreeVariables(a, &mut fvs);
        let mut fv_found: Vec<Node> = Vec::new();

        let mut visited: HashSet<TNode> = HashSet::default();
        let mut visit: Vec<TNode> = Vec::new();
        visit.push(TNode::from(b));
        loop {
            let cur = visit.pop().unwrap();
            if !visited.contains(&cur) {
                visited.insert(cur.clone());
                if cur.isVar() {
                    if !fvs.iter().any(|v| *v == cur) {
                        return false;
                    } else if strict {
                        if fv_found.len() + 1 == fvs.len() {
                            return false;
                        }
                        // cur should only be visited once
                        Assert!(!fv_found.iter().any(|v| *v == cur));
                        fv_found.push(cur.clone().into());
                    }
                }
                for cn in &cur {
                    visit.push(cn.clone());
                }
            }
            if visit.is_empty() {
                break;
            }
        }
        true
    }
    //--------------------------end queries about terms

    /// get number of sample points
    pub fn getNumSamplePoints(&self) -> u32 {
        self.d_samples.borrow().len() as u32
    }

    /// get variables, adds d_vars to vars
    pub fn getVariables(&self, vars: &mut Vec<Node>) {
        vars.extend(self.d_vars.borrow().iter().cloned());
    }

    /// get sample point
    ///
    /// Appends sample point #index to the vector pt, d_vars to vars.
    pub fn getSamplePoint(&self, index: usize) -> Ref<'_, Vec<Node>> {
        Assert!(index < self.d_samples.borrow().len());
        Ref::map(self.d_samples.borrow(), |s| &s[index])
    }

    /// Add pt to the set of sample points considered by this sampler
    pub fn addSamplePoint(&self, pt: &[Node]) {
        Assert!(pt.len() == self.d_vars.borrow().len());
        self.d_samples.borrow_mut().push(pt.to_vec());
    }

    /// get random value for a type
    ///
    /// Returns a random value for the given type based on the random number
    /// generator. Currently, supported types:
    ///
    /// Bool, Bitvector : returns a random value in the range of that type.
    /// Int, String : returns a random string of values in (base 10) of random
    /// length, currently by a repeated coin flip.
    /// Real : returns the division of two random integers, where the
    /// denominator is omitted if it is zero.
    fn getRandomValue(&self, tn: &TypeNode) -> Node {
        let nm = self.base.nodeManager();
        if tn.isBoolean() {
            return nm.mkConst(&Random::getRandom().pickWithProb(0.5));
        } else if tn.isBitVector() {
            let sz = tn.getBitVectorSize();
            return nm.mkConst(&Sampler::pickBvUniform(sz));
        } else if tn.isString() || tn.isInteger() {
            // if string, determine the alphabet
            if tn.isString() && self.d_rstring_alphabet.borrow().is_empty() {
                let mut alphas: HashSet<u32> = HashSet::default();
                for c in self.d_const_sygus_types.borrow().keys() {
                    if c.getType(None).isString() {
                        Assert!(c.isConst());
                        let svec = c.getConst::<String>().getVec().clone();
                        for ch in svec {
                            alphas.insert(ch);
                        }
                    }
                }
                // can limit to 1 extra characters beyond those in the grammar
                // (2 if there are none in the grammar)
                let num_fresh_char: u32 = if alphas.is_empty() { 2 } else { 1 };
                let mut fresh_char: u32 = 0;
                for _ in 0..num_fresh_char {
                    while alphas.contains(&fresh_char) {
                        fresh_char += 1;
                    }
                    alphas.insert(fresh_char);
                }
                let mut alphabet = self.d_rstring_alphabet.borrow_mut();
                for ch in alphas {
                    alphabet.push(ch);
                }
            }

            let mut vec: Vec<u32> = Vec::new();
            let ext_freq = 0.5;
            let base: usize = if tn.isString() {
                self.d_rstring_alphabet.borrow().len()
            } else {
                10
            };
            while Random::getRandom().pickWithProb(ext_freq) {
                // add a digit
                let mut digit = Random::getRandom().pick::<usize>(0, base - 1);
                if tn.isString() {
                    digit = self.d_rstring_alphabet.borrow()[digit] as usize;
                }
                vec.push(digit as u32);
            }
            if tn.isString() {
                return nm.mkConst(&String::new(vec));
            } else if tn.isInteger() {
                let baser = Rational::from(base as u64);
                let mut curr = Rational::from(1u32);
                let mut sum: Vec<Node> = Vec::new();
                for v in &vec {
                    let digit = nm.mkConstInt(&(Rational::from(*v) * &curr));
                    sum.push(digit);
                    curr = &curr * &baser;
                }
                let mut ret = if sum.is_empty() {
                    nm.mkConstInt(&Rational::from(0u32))
                } else if sum.len() == 1 {
                    sum[0].clone()
                } else {
                    nm.mkNode(Kind::ADD, &sum)
                };

                if Random::getRandom().pickWithProb(0.5) {
                    // negative
                    ret = nm.mkNode(Kind::NEG, &[ret]);
                }
                ret = self.base.rewrite(&ret);
                Assert!(ret.isConst());
                Assert!(ret.getType(None) == *tn);
                return ret;
            }
        } else if tn.isReal() {
            let s = self.getRandomValue(&nm.integerType());
            let r = self.getRandomValue(&nm.integerType());
            if !s.isNull() && !r.isNull() {
                let sr = s.getConst::<Rational>().clone();
                let rr = r.getConst::<Rational>().clone();
                if rr.sgn() == 0 {
                    return nm.mkConstReal(&sr);
                }
                return nm.mkConstReal(&(sr / rr));
            }
        }
        // default: use type enumerator
        let mut counter: u32 = 0;
        while Random::getRandom().pickWithProb(0.5) {
            counter += 1;
        }
        let mut ret = self.d_tenum.getEnumerateTerm(tn, counter);
        if ret.isNull() {
            // beyond bounds, return the first
            ret = self.d_tenum.getEnumerateTerm(tn, 0);
        }
        ret
    }

    /// get sygus random value
    ///
    /// Returns a random value based on the sygus type tn. The return value is
    /// a constant in the analog type of tn. This function chooses either to
    /// return a random value, or otherwise will construct a constant based on
    /// a random constructor of tn whose builtin operator is not a variable.
    ///
    /// rchance: the chance that the call to this function will be forbidden
    /// from making recursive calls and instead must return a value based on
    /// a nullary constructor of tn or based on getRandomValue above.
    /// rinc: the percentage to increment rchance on recursive calls.
    ///
    /// For example, consider the grammar:
    ///   A -> x | y | 0 | 1 | +( A, A ) | ite( B, A, A )
    ///   B -> A = A
    /// If we call this function on A and rchance is 0.0, there are five
    /// evenly chosen possibilities, either we return a random value via
    /// getRandomValue above, or we choose one of the four non-variable
    /// constructors of A. Say we choose ite, then we recursively call this
    /// function for B, A, and A, which return constants c1, c2, and c3. Then,
    /// this function returns the rewritten form of ite( c1, c2, c3 ).
    /// If on the other hand, rchance was 0.5 and rand() < 0.5. Then, we force
    /// this call to terminate by either selecting a random value via
    /// getRandomValue, 0 or 1.
    fn getSygusRandomValue(
        &self,
        tn: &TypeNode,
        rchance: f64,
        rinc: f64,
        depth: Option<u32>,
    ) -> Node {
        let depth = depth.unwrap_or(0);
        if !tn.isDatatype() {
            return self.getRandomValue(tn);
        }
        let dt = tn.getDType();
        if !dt.isSygus() {
            return self.getRandomValue(tn);
        }
        Assert!(self.d_rvalue_cindices.borrow().contains_key(tn));
        // check if we terminate on this call
        // we refuse to enumerate terms of 10+ depth as a hard limit
        let terminate = Random::getRandom().pickWithProb(rchance) || depth >= 10;
        // if we terminate, only nullary constructors can be chosen
        let cindices = if terminate {
            self.d_rvalue_null_cindices
                .borrow_mut()
                .entry(tn.clone())
                .or_default()
                .clone()
        } else {
            self.d_rvalue_cindices
                .borrow_mut()
                .entry(tn.clone())
                .or_default()
                .clone()
        };
        let ncons = cindices.len();
        // select a random constructor, or random value when index=ncons.
        let index = Random::getRandom().pick::<usize>(0, ncons);
        if index < ncons {
            let cindex = cindices[index];
            Assert!((cindex as usize) < dt.getNumConstructors());
            let dtc = dt.index(cindex as usize);
            // more likely to terminate in recursive calls
            let rchance_new = rchance + (1.0 - rchance) * rinc;
            let mut success = true;
            // generate random values for all arguments
            let mut children: Vec<Node> = Vec::new();
            for i in 0..dtc.getNumArgs() {
                let tnc = dtc.getArgType(i);
                let c = self.getSygusRandomValue(&tnc, rchance_new, rinc, Some(depth + 1));
                if c.isNull() {
                    success = false;
                    break;
                }
                children.push(c);
            }
            if success {
                let mut ret = utils::mkSygusTerm(&dt, cindex, &children, None, None);
                ret = self.base.rewrite(&ret);
                // A rare case where we generate a non-constant value from
                // constant leaves is (/ n 0).
                if ret.isConst() {
                    return ret;
                }
            }
        }
        // if we did not generate based on the grammar, pick a random value
        self.getRandomValue(&dt.getSygusType())
    }

    /// register sygus type, initializes the above two data structures
    // recursion depth bounded by number of types in grammar (small)
    fn registerSygusType(&self, tn: &TypeNode) {
        if !self.d_rvalue_cindices.borrow().contains_key(tn) {
            self.d_rvalue_cindices
                .borrow_mut()
                .entry(tn.clone())
                .or_default()
                .clear();
            if !tn.isDatatype() {
                return;
            }
            let dt = tn.getDType();
            if !dt.isSygus() {
                return;
            }
            for i in 0..dt.getNumConstructors() {
                let dtc = dt.index(i);
                let sop = dtc.getSygusOp();
                let isVar = self.d_vars.borrow().contains(&sop);
                if isVar {
                    // if it is a variable, add it to the list of sygus types
                    // for that var
                    self.d_var_sygus_types
                        .borrow_mut()
                        .entry(sop)
                        .or_default()
                        .push(tn.clone());
                } else {
                    // otherwise, it is a constructor for sygus random value
                    self.d_rvalue_cindices
                        .borrow_mut()
                        .entry(tn.clone())
                        .or_default()
                        .push(i as u32);
                    if dtc.getNumArgs() == 0 {
                        self.d_rvalue_null_cindices
                            .borrow_mut()
                            .entry(tn.clone())
                            .or_default()
                            .push(i as u32);
                        if sop.isConst() {
                            self.d_const_sygus_types
                                .borrow_mut()
                                .entry(sop)
                                .or_default()
                                .push(tn.clone());
                        }
                    }
                }
                // recurse on all subfields
                for j in 0..dtc.getNumArgs() {
                    let tnc = dtc.getArgType(j);
                    self.registerSygusType(&tnc);
                }
            }
        }
    }
}

impl LazyTrieEvaluator for SygusSampler {
    /// evaluate n on sample point index
    fn evaluate(&self, n: &Node, index: u32) -> Node {
        Assert!((index as usize) < self.d_samples.borrow().len());
        // do beta-reductions in n first
        let n = self.base.rewrite(n);
        // use efficient rewrite for substitution + rewrite
        let ev = self.base.evaluate(
            &n,
            &self.d_vars.borrow(),
            &self.d_samples.borrow()[index as usize],
            true,
        );
        Assert!(!ev.isNull());
        ev
    }
}
