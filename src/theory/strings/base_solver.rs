//! Port of src/theory/strings/base_solver.{h,cpp}.
//!
//! Base solver for the theory of strings. This class implements term
//! indexing and constant inference for the theory of strings.
//!
//! The solver state, inference manager and term registry, which cvc5 holds
//! by reference, are `Weak`s. The methods take `&self`, so the maps are
//! behind `RefCell`s; no borrow of them is held across a call that sends an
//! inference. The counts of congruent terms that cvc5 keeps for tracing are
//! left out with the tracing.

use std::cell::{Ref, RefCell};
use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::context::cdhashset::CDHashSet;
use crate::expr::node::{Node, TNode};
use crate::expr::type_node::TypeNode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::incomplete_id::IncompleteId;
use crate::theory::inference_id::InferenceId;
use crate::theory::inference_manager_buffered::InferenceManagerBuffered;
use crate::theory::strings::inference_manager::InferenceManager;
use crate::theory::strings::solver_state::SolverState;
use crate::theory::strings::term_registry::TermRegistry;
use crate::theory::strings::theory_strings_utils::utils;
use crate::theory::strings::word::Word;
use crate::theory::theory_inference_manager::TheoryInferenceManager;
use crate::theory::theory_state::TheoryState;
use crate::theory::uf::equality_engine_iterator::{EqClassIterator, EqClassesIterator};
use crate::util::cardinality_class::isCardinalityClassFinite;
use crate::{AlwaysAssert, Assert, Kind, Rational};

type NodeSet = CDHashSet<Node>;

/// The response of getCardinalityReq.
#[allow(non_camel_case_types)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CardinalityResponse {
    /// we don't care about the cardinality of the type
    NO_REQ,
    /// the cardinality of the type is finite and we can check it
    REQ,
    /// the cardinality of the type is finite but we cannot check it
    UNHANDLED,
}

/// The information that we associated with each equivalence class.
///
/// Example 1. Consider the equivalence class { r, x++"a"++y, x++z }, and
/// assume x = "" and y = "bb" in the current context. We have that
///   d_bestContent = "abb",
///   d_base = x++"a"++y
///   d_exp = ( x = "" AND y = "bb" )
///
/// Example 2. Consider the equivalence class { r, x++"a"++w++y, x++z }, and
/// assume x = "" and y = "bb" in the current context. We have that
///   d_bestContent = "a" ++ w ++ "bb",
///   d_bestScore = 3
///   d_base = x++"a"++w++y
///   d_exp = ( x = "" AND y = "bb" )
///
/// This information is used by the core, regular expression, extended
/// function and code point solvers.
#[derive(Clone, Default)]
struct BaseEqcInfo {
    /// Either a constant or a concatenation of constants and variables that
    /// this equivalence class is entailed to be equal to. If it is a
    /// concatenation, this is the concatenation that is currently known to
    /// have the highest score (see `d_bestScore`).
    d_bestContent: Node,
    /// The sum of the number of characters in the string literals of
    /// `d_bestContent`.
    d_bestScore: usize,
    /// The term in the equivalence class that is entailed to be equal to
    /// `d_bestContent`.
    d_base: Node,
    /// This term explains why `d_bestContent` is equal to `d_base`.
    d_exp: Node,
}

/// A term index that considers term vectors modulo equality. It is used for
/// several purposes:
/// (1) To determine which terms are congruent, and
/// (2) For each equivalence class of terms f(t1...tn), determine whether
/// some term in its equivalence class is equal to a constant (when all of
/// the arguments are constants).
#[derive(Default)]
struct TermIndex {
    /// The data at this node of the trie
    d_data: Node,
    /// The children of this node of the trie
    d_children: BTreeMap<Node, TermIndex>,
}

impl TermIndex {
    /// Add n to this trie
    ///
    /// A term is indexed by flattening arguments of concatenation terms,
    /// and replacing them by (non-empty) constants when possible, for example
    /// if n is str.++( x, y ), where x = "abc" and y = "" are asserted, then
    /// n is indexed by ("abc"). Notice the empty string is not included.
    ///
    /// This function returns the term n' in the trie for the vector
    /// corresponding to n. In other words, this is the representative of n
    /// modulo congruence. The vector c is the vector corresponding to n.
    ///
    /// If overwrite is true, then n is set to be the data at the node of
    /// this trie corresponding to n.
    fn add(
        &mut self,
        n: &TNode,
        index: usize,
        s: &SolverState,
        er: &Node,
        overwrite: bool,
        c: &mut Vec<Node>,
    ) -> Node {
        if index == n.getNumChildren() {
            if overwrite || self.d_data.isNull() {
                self.d_data = Node::from(n);
            }
            return self.d_data.clone();
        }
        Assert!(index < n.getNumChildren());
        let nir = Node::from(&s.getRepresentative(&n[index]));
        // if it is empty, and doing CONCAT, ignore
        if nir == *er && n.getKind() == Kind::STRING_CONCAT {
            return self.add(n, index + 1, s, er, overwrite, c);
        }
        c.push(nir.clone());
        self.d_children
            .entry(nir)
            .or_default()
            .add(n, index + 1, s, er, overwrite, c)
    }

    /// Clear this trie
    #[allow(dead_code)]
    fn clear(&mut self) {
        self.d_children.clear();
    }
}

/// The base solver for the theory of strings
///
/// This implements techniques for inferring when terms are congruent in the
/// current context, and techniques for inferring when equivalence classes
/// are equivalent to constants.
pub struct BaseSolver {
    base: EnvObj,
    /// The solver state object
    d_state: Weak<SolverState>,
    /// The (custom) output channel of the theory of strings
    d_im: Weak<InferenceManager>,
    /// Reference to the term registry of theory of strings
    d_termReg: Weak<TermRegistry>,
    /// Commonly used constants
    #[allow(dead_code)]
    d_emptyString: Node,
    d_false: Node,
    /// The set of terms we have determined are congruent in the current
    /// context. This is SAT-context-dependent.
    d_congruent: NodeSet,
    /// Set of equalities that we have applied STRINGS_UNIT_INJ_OOB to
    d_strUnitOobEq: NodeSet,
    /// Maps equivalence classes to their info, see description of
    /// `BaseEqcInfo` for more information.
    d_eqcInfo: RefCell<BTreeMap<Node, BaseEqcInfo>>,
    /// The list of equivalence classes of string-like types
    d_stringLikeEqc: RefCell<Vec<Node>>,
    /// A term index for each type, function kind pair
    d_termIndex: RefCell<BTreeMap<TypeNode, BTreeMap<Kind, TermIndex>>>,
    /// the cardinality of the alphabet
    d_cardSize: u32,
}

/// Implements union find, with path compression
fn getRep(n: &Node, rep: &mut BTreeMap<Node, Node>) -> Node {
    let Some(it) = rep.get(n).cloned() else {
        return n.clone();
    };
    Assert!(*n != it);
    let r = getRep(&it, rep);
    rep.insert(n.clone(), r.clone());
    r
}

impl BaseSolver {
    pub fn new(
        env: &Rc<Env>,
        s: &Weak<SolverState>,
        im: &Weak<InferenceManager>,
        tr: &Weak<TermRegistry>,
    ) -> Self {
        let base = EnvObj::new(env);
        let d_congruent = CDHashSet::new(&base.context());
        let d_strUnitOobEq = CDHashSet::new(&base.userContext());
        let d_false = base.nodeManager().mkConst(&false);
        let d_cardSize = base.options().borrow().strings().stringsAlphaCard as u32;
        Self {
            base,
            d_state: s.clone(),
            d_im: im.clone(),
            d_termReg: tr.clone(),
            d_emptyString: Node::null(),
            d_false,
            d_congruent,
            d_strUnitOobEq,
            d_eqcInfo: RefCell::new(BTreeMap::new()),
            d_stringLikeEqc: RefCell::new(Vec::new()),
            d_termIndex: RefCell::new(BTreeMap::new()),
            d_cardSize,
        }
    }

    fn state(&self) -> Rc<SolverState> {
        self.d_state.get()
    }

    fn im(&self) -> Rc<InferenceManager> {
        self.d_im.get()
    }

    fn termReg(&self) -> Rc<TermRegistry> {
        self.d_termReg.get()
    }

    /// check initial
    ///
    /// This function initializes term indices for each strings function
    /// symbol. One key aspect of this construction is that concat terms are
    /// indexed by their list of non-empty components. For example, if x = ""
    /// is an equality asserted in this SAT context, then y ++ x ++ z may be
    /// indexed by (y,z). This method may infer various facts while building
    /// these term indices, for instance, based on congruence. An example
    /// would be inferring:
    ///   y ++ x ++ z = y ++ z
    /// if both terms are registered in this SAT context.
    ///
    /// This function should be called as a first step of any strategy.
    pub fn checkInit(&self) {
        // build term index
        self.d_eqcInfo.borrow_mut().clear();
        self.d_termIndex.borrow_mut().clear();
        self.d_stringLikeEqc.borrow_mut().clear();

        let termReg = self.termReg();
        let rlvSet = termReg.getRelevantTermSet();

        let state = self.state();
        let im = self.im();
        let ee = state.getEqualityEngine().expect("an equality engine");
        for eqc in EqClassesIterator::new(&ee) {
            let tn = eqc.getType(None);
            if tn.isRegExp() {
                continue;
            }
            let mut emps = Node::null();
            if tn.isStringLike() {
                self.d_stringLikeEqc.borrow_mut().push(eqc.clone());
                emps = Word::mkEmptyWord(&tn);
            }
            let mut var = Node::null();
            let mut prevConstLike: Vec<Node> = Vec::new();
            let isString = eqc.getType(None).isString();
            // have we found a constant in this equivalence class
            let mut foundConst = false;
            for n in EqClassIterator::new(&eqc, &ee) {
                let mut n = n;
                let k = n.getKind();
                // process constant-like terms
                if utils::isConstantLike(&n) {
                    // compare against the other constant-like terms in this
                    // equivalence class
                    for prev in &prevConstLike {
                        if self.processConstantLike(&n, prev) {
                            // in conflict, return
                            return;
                        }
                    }
                    let addToConstLike = isString && !foundConst;
                    // update best content
                    if prevConstLike.is_empty() || n.isConst() {
                        let mut eqcInfo = self.d_eqcInfo.borrow_mut();
                        let bei = eqcInfo.entry(eqc.clone()).or_default();
                        bei.d_bestContent = n.clone();
                        bei.d_bestScore = 0;
                        bei.d_base = n.clone();
                        bei.d_exp = Node::null();
                        if n.isConst() {
                            // only keep the current
                            prevConstLike.clear();
                            foundConst = true;
                        }
                    }
                    // Determine if we need to track n to compare it to other
                    // constant like terms in this equivalence class. This is
                    // done if we do not have any other constant-like terms we
                    // are tracking, or if we have not yet encountered a
                    // constant and we are a string equivalence class. This is
                    // because all *pairs* of str.unit must be compared to one
                    // another, whereas since seq.unit is injective, we can
                    // compare seq.unit with a single representative seq.unit
                    // term.
                    if prevConstLike.is_empty() || addToConstLike {
                        prevConstLike.push(n.clone());
                    }
                }

                if tn.isInteger() {
                    // do nothing
                    continue;
                } else if self.d_congruent.contains(&n) {
                    // skip congruent terms
                    continue;
                }

                // process indexing
                if n.getNumChildren() > 0 {
                    if k == Kind::EQUAL {
                        continue;
                    }

                    let mut c: Vec<Node> = Vec::new();
                    let mut nc = self
                        .d_termIndex
                        .borrow_mut()
                        .entry(tn.clone())
                        .or_default()
                        .entry(k)
                        .or_default()
                        .add(&n, 0, &state, &emps, false, &mut c);
                    if nc != n {
                        // check if we have inferred a new equality by removal
                        // of empty components
                        if k == Kind::STRING_CONCAT && !state.areEqual(&nc, &n) {
                            let mut exp: Vec<Node> = Vec::new();
                            // the number of empty components of n, nc
                            let mut count: [usize; 2] = [0, 0];
                            // We are explaining equal components, which may end
                            // up producing cycles in the explanation, e.g.
                            // explaining
                            //   (= (str.++ s t) (str.++ t s)) when s is equal
                            // to t, we would add (= s t) and (= t s) to the
                            // explanation. This leads to issues in proofs since
                            // we are treating explanations as substitutions. To
                            // address this we track a representative of the
                            // terms occurring in our explanation, such that
                            // after adding (= s t), expRep[s] = expRep[t] = s,
                            // and hence (= t s) is recognized as redundant.
                            // This also can lead to shorter explanations.
                            let mut expRep: BTreeMap<Node, Node> = BTreeMap::new();
                            while count[0] < nc.getNumChildren() || count[1] < n.getNumChildren() {
                                // explain empty prefixes
                                for t in 0..2 {
                                    let nn = if t == 0 { &nc } else { &n };
                                    while count[t] < nn.getNumChildren()
                                        && (nn[count[t]] == *emps
                                            || state.areEqual(&nn[count[t]], &emps))
                                    {
                                        if nn[count[t]] != *emps {
                                            exp.push(nn[count[t]].eqNode(&emps));
                                        }
                                        count[t] += 1;
                                    }
                                }
                                // explain equal components
                                if count[0] < nc.getNumChildren() {
                                    Assert!(count[1] < n.getNumChildren());
                                    if nc[count[0]] != n[count[1]] {
                                        let a = Node::from(&nc[count[0]]);
                                        let b = Node::from(&n[count[1]]);
                                        let ra = getRep(&a, &mut expRep);
                                        let rb = getRep(&b, &mut expRep);
                                        // if they do not already have an equal
                                        // representative
                                        if ra != rb {
                                            // update the representative
                                            expRep.insert(rb, ra);
                                            exp.push(a.eqNode(&b));
                                        }
                                    }
                                    count[0] += 1;
                                    count[1] += 1;
                                }
                            }
                            // infer the equality
                            im.sendInference(
                                &exp,
                                &n.eqNode(&nc),
                                InferenceId::STRINGS_I_NORM,
                                None,
                                None,
                            );
                        } else {
                            // We cannot mark one of the terms as reduced here
                            // (via ExtTheory::markCongruent) since extended
                            // function terms rely on reductions to other
                            // extended function terms. We may have a pair of
                            // extended function terms f(a)=f(b) where the
                            // reduction of argument a depends on the term b.
                            // Thus, marking f(b) as reduced by virtue of the
                            // fact we have f(a) is incorrect, since then we are
                            // effectively assuming that the reduction of f(a)
                            // depends on itself.
                        }
                        // this node is congruent to another one, we can ignore
                        // it
                        if rlvSet.contains(&n) && !rlvSet.contains(&nc) {
                            // If `n` is a relevant term and `nc` is not, then
                            // we change the term at its index to `n` and mark
                            // `nc` as congruent. This ensures that if we have
                            // mutliple congruent terms, we reason about one of
                            // the relevant ones (if available).
                            self.d_termIndex
                                .borrow_mut()
                                .entry(tn.clone())
                                .or_default()
                                .entry(k)
                                .or_default()
                                .add(&n, 0, &state, &emps, true, &mut c);
                            std::mem::swap(&mut nc, &mut n);
                        }
                        self.d_congruent.insert(&n);
                    } else if k == Kind::STRING_CONCAT && c.len() == 1 {
                        // singular case
                        if !state.areEqual(&c[0], &n) {
                            let mut ns = Node::null();
                            let mut exp: Vec<Node> = Vec::new();
                            // explain empty components
                            let mut foundNEmpty = false;
                            for nnc in &n {
                                if state.areEqual(nnc, &emps) {
                                    if *nnc != *emps {
                                        exp.push(nnc.eqNode(&emps));
                                    }
                                } else {
                                    Assert!(!foundNEmpty);
                                    ns = Node::from(nnc);
                                    foundNEmpty = true;
                                }
                            }
                            AlwaysAssert!(foundNEmpty);
                            // infer the equality
                            im.sendInference(
                                &exp,
                                &n.eqNode(&ns),
                                InferenceId::STRINGS_I_NORM_S,
                                None,
                                None,
                            );
                        }
                        self.d_congruent.insert(&n);
                    }
                } else if !n.isConst() {
                    // We mark all but the oldest variable in the equivalence
                    // class as congruent.
                    if var.isNull() {
                        var = n.clone();
                    } else if var > n {
                        self.d_congruent.insert(&var);
                        var = n.clone();
                    } else {
                        self.d_congruent.insert(&n);
                    }
                }
            }
        }
    }

    /// Process a pair of constant-like terms (string constants, str.unit or
    /// seq.unit terms) in the same equivalence class. Returns true if a
    /// conflict was sent.
    fn processConstantLike(&self, a: &Node, b: &Node) -> bool {
        let state = self.state();
        let im = self.im();
        // we have either (seq.unit x) = C, or (seq.unit x) = (seq.unit y)
        // where C is a sequence constant.
        let cval = if b.isConst() {
            b.clone()
        } else if a.isConst() {
            a.clone()
        } else {
            Node::null()
        };
        let mut exp: Vec<Node> = vec![b.eqNode(a)];
        let s;
        let t;
        if cval.isNull() {
            // injectivity of seq.unit
            s = Node::from(&b[0]);
            t = Node::from(&a[0]);
        } else {
            // should not have two constants in the same equivalence class
            let cchars = Word::getChars(&cval);
            if cchars.len() == 1 {
                let oval = if b.isConst() { a } else { b };
                Assert!(oval.getKind() == Kind::SEQ_UNIT || oval.getKind() == Kind::STRING_UNIT);
                s = Node::from(&oval[0]);
                t = Word::getNth(&cchars[0], 0);
                // oval is congruent (ignored) in this context
                self.d_congruent.insert(oval);
            } else {
                // (seq.unit x) = C => false if |C| != 1.
                im.sendInference(
                    &exp,
                    &self.d_false,
                    InferenceId::STRINGS_UNIT_CONST_CONFLICT,
                    None,
                    None,
                );
                return true;
            }
        }
        if !state.areEqual(&s, &t) {
            Assert!(s.getType(None) == t.getType(None));
            let eq = s.eqNode(&t);
            if a.getType(None).isString() {
                // String unit is not injective, due to invalid code points.
                // We do an inference scheme in two parts.
                // for (str.unit x), (str.unit y): x = y or x != y
                if !state.areDisequal(&s, &t) {
                    im.sendSplit(&s, &t, InferenceId::STRINGS_UNIT_SPLIT, None);
                } else if !self.d_strUnitOobEq.contains(&eq) {
                    // cache that we have performed this inference
                    let eqSym = t.eqNode(&s);
                    self.d_strUnitOobEq.insert(&eq);
                    self.d_strUnitOobEq.insert(&eqSym);
                    exp.push(eq.notNode());
                    // (str.unit x) = (str.unit y) ^ x != y =>
                    // x or y is not a valid code point
                    let scr = utils::mkCodeRange(&s, self.d_cardSize);
                    let tcr = utils::mkCodeRange(&t, self.d_cardSize);
                    let nm = self.base.nodeManager();
                    let conc = nm.mkNode(Kind::OR, (&scr.notNode(), &tcr.notNode()));
                    // We do not explain exp for two reasons. First, we are
                    // caching this inference based on the user context and
                    // thus it should not depend on the current explanation.
                    // Second, s or t may be concrete integers corresponding to
                    // code points of string constants, and thus are not
                    // guaranteed to be terms in the equality engine.
                    // We must send this lemma immediately, since otherwise if
                    // buffered, this lemma may be dropped if there is a fact
                    // or conflict that preempts it.
                    let lem = nm.mkNode(Kind::IMPLIES, (&nm.mkAnd(&exp), &conc));
                    im.lemma(&lem, InferenceId::STRINGS_UNIT_INJ_OOB, None);
                }
            } else {
                // (seq.unit x) = (seq.unit y) => x=y, or
                // (seq.unit x) = (seq.unit c) => x=c
                // Must send this as lemma since it may impact other theories,
                // or imply length constraints if the conclusion involves
                // strings/sequences.
                im.sendInference(
                    &exp,
                    &eq,
                    InferenceId::STRINGS_UNIT_INJ,
                    Some(false),
                    Some(true),
                );
            }
        }
        false
    }

    /// check constant equivalence classes
    ///
    /// This function infers whether CONCAT terms can be simplified to
    /// constants. For example, if x = "a" and y = "b" are equalities in the
    /// current SAT context, then we may infer x ++ "c" ++ y is equivalent to
    /// "acb". In this case, we infer the fact x ++ "c" ++ y = "acb".
    pub fn checkConstantEquivalenceClasses(&self) {
        let im = self.im();
        // do fixed point
        let mut vecc: Vec<Node> = Vec::new();
        loop {
            vecc.clear();
            let prevSize = self.d_eqcInfo.borrow().len();
            let termIndex = self.d_termIndex.borrow();
            for tindex in termIndex.values() {
                if let Some(ti) = tindex.get(&Kind::STRING_CONCAT) {
                    self.checkConstantEquivalenceClasses_ti(ti, &mut vecc, true, true);
                }
            }
            if im.hasProcessed() || self.d_eqcInfo.borrow().len() <= prevSize {
                break;
            }
        }

        if !im.hasProcessed() {
            // now, go back and set "most content" terms
            vecc.clear();
            let termIndex = self.d_termIndex.borrow();
            for tindex in termIndex.values() {
                if let Some(ti) = tindex.get(&Kind::STRING_CONCAT) {
                    self.checkConstantEquivalenceClasses_ti(ti, &mut vecc, false, true);
                }
            }
        }
    }

    /// Helper method for above. This recurses on the term index ti, where
    /// vecc is the current list of (non-null) constants or terms equal to
    /// constants. If ensureConst is true, then we only consider terms that
    /// are equal to constants. If isConst is true, then the vector vecc
    /// consists entirely of constants.
    fn checkConstantEquivalenceClasses_ti(
        &self,
        ti: &TermIndex,
        vecc: &mut Vec<Node>,
        ensureConst: bool,
        isConst: bool,
    ) {
        let state = self.state();
        let im = self.im();
        let termReg = self.termReg();
        let n = &ti.d_data;
        if !n.isNull() {
            // construct the constant if applicable
            let mut c = Node::null();
            if isConst {
                c = termReg.mkNConcat_vec(vecc, &n.getType(None));
            }
            if !isConst || !state.areEqual(n, &c) {
                let mut countc = 0;
                let mut exp: Vec<Node> = Vec::new();
                // non-constant vector
                let mut vecnc: Vec<Node> = Vec::new();
                let mut contentSize = 0;
                for count in 0..n.getNumChildren() {
                    let nc = Node::from(&n[count]);
                    // Add explanations for the empty children
                    let mut emps = Node::null();
                    if state.isEqualEmptyWord(&nc, &mut emps) {
                        im.addToExplanation(&nc, &emps, &mut exp);
                        continue;
                    } else if vecc[countc].isNull() {
                        Assert!(!isConst);
                        // no constant for this component, leave it as is
                        vecnc.push(nc);
                        continue;
                    }
                    // if we are not entirely a constant
                    if !isConst {
                        // use the constant component
                        vecnc.push(vecc[countc].clone());
                        Assert!(vecc[countc].isConst());
                        contentSize += Word::getLength(&vecc[countc]);
                    }
                    if !state.areEqual(&nc, &vecc[countc]) {
                        let nrr = Node::from(&state.getRepresentative(&nc));
                        let (bexp, bbase) = {
                            let eqcInfo = self.d_eqcInfo.borrow();
                            let bei = eqcInfo.get(&nrr);
                            Assert!(bei.is_some_and(
                                |b| !b.d_bestContent.isNull() && b.d_bestContent.isConst()
                            ));
                            let bei = bei.cloned().unwrap_or_default();
                            (bei.d_exp, bei.d_base)
                        };
                        // must flatten to avoid nested AND in explanations
                        utils::flattenOp(Kind::AND, &bexp, &mut exp);
                        // now explain equality to base
                        im.addToExplanation(&nc, &bbase, &mut exp);
                    } else {
                        im.addToExplanation(&nc, &vecc[countc], &mut exp);
                    }
                    countc += 1;
                }
                // exp contains an explanation of n==c
                Assert!(!isConst || countc == vecc.len());
                if !isConst {
                    // no use storing something with no content
                    if contentSize > 0 {
                        let nr = Node::from(&state.getRepresentative(n));
                        let mut nct = Node::null();
                        {
                            let mut eqcInfo = self.d_eqcInfo.borrow_mut();
                            let bei = eqcInfo.entry(nr.clone()).or_default();
                            if !bei.d_bestContent.isConst()
                                && (bei.d_bestContent.isNull() || contentSize > bei.d_bestScore)
                            {
                                // The equivalence class is not entailed to be
                                // equal to a constant and we found a better
                                // concatenation
                                nct = termReg.mkNConcat_vec(&vecnc, &n.getType(None));
                                Assert!(!nct.isConst());
                                bei.d_bestContent = nct.clone();
                                bei.d_bestScore = contentSize;
                                bei.d_base = n.clone();
                                if !exp.is_empty() {
                                    bei.d_exp = utils::mkAnd(&self.base.nodeManager(), &exp);
                                }
                            }
                        }
                        if !nct.isNull() {
                            // we have e.g. (= x (str.++ "A" x)), which is a
                            // conflict.
                            for nctc in &nct {
                                if state.areEqual(nctc, &nr) {
                                    im.sendInference(
                                        &exp,
                                        &nctc.eqNode(n).notNode(),
                                        InferenceId::STRINGS_I_CYCLE_CONFLICT,
                                        None,
                                        None,
                                    );
                                    return;
                                }
                            }
                        }
                    }
                } else if state.hasTerm(&c) {
                    im.sendInference(
                        &exp,
                        &n.eqNode(&c),
                        InferenceId::STRINGS_I_CONST_MERGE,
                        None,
                        None,
                    );
                    return;
                } else if !im.hasProcessed() {
                    let nr = Node::from(&state.getRepresentative(n));
                    let bei = self
                        .d_eqcInfo
                        .borrow()
                        .get(&nr)
                        .cloned()
                        .unwrap_or_default();
                    if !bei.d_bestContent.isConst() {
                        let mut eqcInfo = self.d_eqcInfo.borrow_mut();
                        let bei = eqcInfo.entry(nr).or_default();
                        bei.d_bestContent = c.clone();
                        bei.d_base = n.clone();
                        bei.d_exp = utils::mkAnd(&self.base.nodeManager(), &exp);
                    } else if c != bei.d_bestContent {
                        // conflict
                        if bei.d_exp.isNull() {
                            // n==c ^ n == c' => false
                            im.addToExplanation(n, &bei.d_bestContent, &mut exp);
                        } else {
                            // n==c ^ n == d_base == c' => false
                            exp.push(bei.d_exp.clone());
                            im.addToExplanation(n, &bei.d_base, &mut exp);
                        }
                        im.sendInference(
                            &exp,
                            &self.d_false,
                            InferenceId::STRINGS_I_CONST_CONFLICT,
                            None,
                            None,
                        );
                        return;
                    } else {
                        // Duplicate constant.
                    }
                }
            }
        }
        for (pfirst, psecond) in &ti.d_children {
            let best = self
                .d_eqcInfo
                .borrow()
                .get(pfirst)
                .map(|b| b.d_bestContent.clone())
                .filter(|b| b.isConst());
            if let Some(best) = best {
                vecc.push(best);
                self.checkConstantEquivalenceClasses_ti(psecond, vecc, ensureConst, isConst);
                vecc.pop();
            } else if !ensureConst {
                // can still proceed, with null
                vecc.push(Node::null());
                self.checkConstantEquivalenceClasses_ti(psecond, vecc, ensureConst, false);
                vecc.pop();
            }
            if im.hasProcessed() {
                break;
            }
        }
    }

    /// check cardinality
    ///
    /// This function checks whether a cardinality inference needs to be
    /// applied to a set of equivalence classes. For details, see
    /// Step 5 of the proof procedure from Liang et al, CAV 2014.
    pub fn checkCardinality(&self) {
        // This will create a partition of eqc, where each collection has
        // length that are pairwise propagated to be equal. We do not require
        // disequalities between the lengths of each collection, since we
        // split on disequalities between lengths of string terms that are
        // disequal (DEQ-LENGTH-SP).
        let mut cols: BTreeMap<TypeNode, Vec<Vec<Node>>> = BTreeMap::new();
        let mut lts: BTreeMap<TypeNode, Vec<Node>> = BTreeMap::new();
        let stringLikeEqc = self.d_stringLikeEqc.borrow().clone();
        self.state()
            .separateByLengthTyped(&stringLikeEqc, &mut cols, &mut lts);
        for (ctype, ccols) in &mut cols {
            let mut clts = lts.remove(ctype).unwrap_or_default();
            self.checkCardinalityType(ctype, ccols, &mut clts);
        }
    }

    /// Determine whether the cardinality of the type tn requires checking,
    /// and if so, set typeCardSize to the cardinality of its elements.
    pub fn getCardinalityReq(
        &self,
        tn: &TypeNode,
        typeCardSize: &mut usize,
    ) -> CardinalityResponse {
        if tn.isString() {
            // string-only
            *typeCardSize = self.d_cardSize as usize;
            return CardinalityResponse::REQ;
        }
        Assert!(tn.isSequence());
        let etn = tn.getSequenceElementType();
        if !self.base.env().isFiniteType(&etn) {
            // infinite cardinality, we are fine
            return CardinalityResponse::NO_REQ;
        }
        // we check the cardinality class of the type, assuming that FMF is
        // disabled.
        if isCardinalityClassFinite(etn.getCardinalityClass(), false) {
            let c = etn.getCardinality();
            let mut smallCardinality = false;
            if !c.isLargeFinite() {
                let ci = c.getFiniteCardinality();
                if ci.fitsUnsignedInt() {
                    smallCardinality = true;
                    *typeCardSize = ci.toUnsignedInt() as usize;
                }
            }
            if !smallCardinality {
                // if it is large finite, then there is no way we could have
                // constructed that many terms in memory, hence there is
                // nothing to do.
                return CardinalityResponse::NO_REQ;
            }
        } else {
            Assert!(self.base.options().borrow().quantifiers().finiteModelFind);
            // we are in a case where the cardinality of the type is infinite
            // if not FMF, and finite given the Env's option value for FMF. In
            // this case, FMF must be true, and the cardinality is finite and
            // dynamic (i.e. it depends on the model's finite interpretation
            // for uninterpreted sorts). We do not know how to handle this
            // case, we set incomplete.
            // TODO (cvc4-projects #23): how to handle sequence for finite
            // types?
            self.im()
                .setModelUnsound(IncompleteId::SEQ_FINITE_DYNAMIC_CARDINALITY);
            return CardinalityResponse::UNHANDLED;
        }
        CardinalityResponse::REQ
    }

    /// This returns true if the cardinality of a collection of eqcCount
    /// string-like terms whose length is lr is ok, where typeCardSize is the
    /// cardinality of the elements. If it returns false, it sets lenNeed to
    /// the length that the terms are required to have.
    pub fn isCardinalityOk_lenNeed(
        &self,
        typeCardSize: usize,
        lr: &Node,
        eqcCount: usize,
        lenNeed: &mut usize,
    ) -> bool {
        if eqcCount <= 1 {
            return true;
        }
        if typeCardSize == 1 {
            // For string-like types of cardinality 1, there is only a single
            // element of any length, thus we return false and set lenNeed to
            // zero. We will add a split in checkCardinalityType.
            *lenNeed = 0;
            return false;
        }
        *lenNeed = 1;
        let mut curr = eqcCount as f64;
        while curr > typeCardSize as f64 {
            curr /= typeCardSize as f64;
            *lenNeed += 1;
        }
        let nm = self.base.nodeManager();
        // check if we need to split
        let needsSplit;
        if lr.isConst() {
            // if constant, compare
            let mut cmp = nm.mkNode(
                Kind::GEQ,
                (lr, &nm.mkConstInt(&Rational::from(*lenNeed as i64))),
            );
            cmp = self.base.rewrite(&cmp);
            needsSplit = !*cmp.getConst::<bool>();
        } else {
            // find the minimimum constant that we are unknown to be disequal
            // from, or otherwise stop if we increment such that cardinality
            // does not apply. We always start with r=1 since by the
            // invariants of our term registry, a term is either equal to the
            // empty string, or has length >= 1.
            let state = self.state();
            let mut r = 1;
            let mut success = true;
            while r < *lenNeed && success {
                let rr = nm.mkConstInt(&Rational::from(r as i64));
                if state.areDisequal(&rr, lr) {
                    r += 1;
                } else {
                    success = false;
                }
            }
            needsSplit = r < *lenNeed;
        }
        !needsSplit
    }

    /// Same as above, without tracking lenNeed.
    pub fn isCardinalityOk(&self, typeCardSize: usize, lr: &Node, eqcCount: usize) -> bool {
        let mut lenNeed = 0;
        self.isCardinalityOk_lenNeed(typeCardSize, lr, eqcCount, &mut lenNeed)
    }

    /// Helper function for above, for a fixed type.
    ///
    /// @param tn The string-like type of terms we are considering,
    /// @param cols The list of collections of equivalence classes. This is a
    /// partition of all string equivalence classes, grouped by those with
    /// equal lengths.
    /// @param lts The length of the equivalence classes in each partition.
    fn checkCardinalityType(&self, tn: &TypeNode, cols: &mut [Vec<Node>], lts: &mut [Node]) {
        let nm = self.base.nodeManager();
        let state = self.state();
        let im = self.im();
        let mut typeCardSize = 0;
        let cr = self.getCardinalityReq(tn, &mut typeCardSize);
        if cr == CardinalityResponse::NO_REQ {
            // no requirements, return
            return;
        } else if cr == CardinalityResponse::UNHANDLED {
            // we are in a case where the cardinality of the type is infinite
            // if not FMF, and finite given the Env's option value for FMF. In
            // this case, FMF must be true, and the cardinality is finite and
            // dynamic (i.e. it depends on the model's finite interpretation
            // for uninterpreted sorts). We do not know how to handle this
            // case, we set incomplete.
            // TODO (cvc4-projects #23): how to handle sequence for finite
            // types?
            im.setModelUnsound(IncompleteId::SEQ_FINITE_DYNAMIC_CARDINALITY);
            return;
        }
        // for each collection
        for i in 0..cols.len() {
            let lr = lts[i].clone();
            let mut lenNeed = 0;
            if self.isCardinalityOk_lenNeed(typeCardSize, &lr, cols[i].len(), &mut lenNeed) {
                // based on cardinality, we are ok
                continue;
            }
            // first, try to split to merge equivalence classes
            for itr1 in 0..cols[i].len() {
                for itr2 in (itr1 + 1)..cols[i].len() {
                    if !state.areDisequal(&cols[i][itr1], &cols[i][itr2]) {
                        // add split lemma
                        if im.sendSplit(
                            &cols[i][itr1],
                            &cols[i][itr2],
                            InferenceId::STRINGS_CARD_SP,
                            None,
                        ) {
                            return;
                        }
                    }
                }
            }
            // otherwise, we need a length constraint
            let ei = state
                .getOrMakeEqcInfo(&lr, Some(true))
                .expect("an eqc info");
            if (lenNeed + 1) as u32 > *ei.d_cardinalityLemK.get() {
                let k_node = nm.mkConstInt(&Rational::from(lenNeed as i64));
                // add cardinality lemma
                let dist = nm.mkNode(Kind::DISTINCT, &cols[i]);
                let mut expn: Vec<Node> = vec![dist];
                for itr1 in &cols[i] {
                    let len = nm.mkNode(Kind::STRING_LENGTH, itr1);
                    if len != lr {
                        let len_eq_lr = len.eqNode(&lr);
                        expn.push(len_eq_lr);
                    }
                }
                let mut cons;
                if typeCardSize == 1 {
                    // For string-like types of cardinality 1, there is only a
                    // single element of any length, hence distinct terms of
                    // the same length are a conflict.
                    cons = nm.mkConst(&false);
                } else {
                    let len = nm.mkNode(Kind::STRING_LENGTH, &cols[i][0]);
                    cons = nm.mkNode(Kind::GEQ, (&len, &k_node));
                    cons = self.base.rewrite(&cons);
                }
                ei.d_cardinalityLemK.set(&((lenNeed + 1) as u32));
                if !cons.isConst() || !*cons.getConst::<bool>() {
                    im.sendInference_noExplain(
                        &expn,
                        &expn,
                        &cons,
                        InferenceId::STRINGS_CARDINALITY,
                        Some(false),
                        Some(true),
                    );
                    return;
                }
            }
        }
    }

    /// Is n congruent to another term in the current context that has not
    /// been marked congruent? If so, we can ignore n.
    ///
    /// Note this and the functions in this block below are valid during a
    /// full effort check after a call to checkInit.
    pub fn isCongruent(&self, n: &Node) -> bool {
        self.d_congruent.contains(n)
    }

    /// Returns the constant that the equivalence class eqc is entailed to be
    /// equal to, or null if none exist.
    pub fn getConstantEqc(&self, eqc: &Node) -> Node {
        if let Some(it) = self.d_eqcInfo.borrow().get(eqc) {
            if it.d_bestContent.isConst() {
                return it.d_bestContent.clone();
            }
        }
        Node::null()
    }

    /// Same as above, where the explanation for n = c is added to exp if c is
    /// the (non-null) return value of this function, where n is a term in
    /// the equivalence class of eqc.
    pub fn explainConstantEqc(&self, n: &Node, eqc: &Node, exp: &mut Vec<Node>) -> Node {
        let bei = self.d_eqcInfo.borrow().get(eqc).cloned();
        if let Some(bei) = bei {
            if !bei.d_bestContent.isConst() {
                return Node::null();
            }
            if !bei.d_exp.isNull() {
                utils::flattenOp(Kind::AND, &bei.d_exp, exp);
            }
            if !bei.d_base.isNull() {
                self.im().addToExplanation(n, &bei.d_base, exp);
            }
            return bei.d_bestContent;
        }
        Node::null()
    }

    /// Same as above, for "best content" terms.
    pub fn explainBestContentEqc(&self, n: &Node, eqc: &Node, exp: &mut Vec<Node>) -> Node {
        let bei = self.d_eqcInfo.borrow().get(eqc).cloned();
        if let Some(bei) = bei {
            Assert!(!bei.d_bestContent.isNull());
            if !bei.d_exp.isNull() {
                utils::flattenOp(Kind::AND, &bei.d_exp, exp);
            }
            if !bei.d_base.isNull() {
                self.im().addToExplanation(n, &bei.d_base, exp);
            }
            return bei.d_bestContent;
        }

        Node::null()
    }

    /// Get the set of equivalence classes of type string.
    pub fn getStringLikeEqc(&self) -> Ref<'_, Vec<Node>> {
        self.d_stringLikeEqc.borrow()
    }
}
