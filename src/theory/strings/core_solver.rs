//! Port of src/theory/strings/core_solver.{h,cpp}.
//!
//! Core solver for the theory of strings, responsible for reasoning
//! string concatenation plus length constraints.
//!
//! The solver state, inference manager, term registry and base solver, which
//! cvc5 holds by reference, are `Weak`s. The solver hands itself to the
//! inferences it sends as the class that processes their side effects
//! (`ii.d_sim = this` in checkNormalFormsEq), so it is made with
//! `Rc::new_cyclic` and its constructor returns `Rc<Self>` (docs/porting.md,
//! "Mutual references"). The methods take `&self`, so the maps are behind
//! `RefCell`s; no borrow of them is held across a call out of this class:
//! what is read of a normal form or a flat form before such a call is copied.
//!
//! Left out, for an option value that safe mode never has (docs/porting.md,
//! "Safe mode decides the scope"): `--seq-array` is expert and nothing sets
//! it, so it is always `none`, and its disjunct in the condition under which
//! checkNormalFormsDeq applies extensionality is dropped. The other options
//! read here, `--strings-process-loop-mode`, `--strings-check-entail-len` and
//! `--strings-deq-ext`, are regular (the first is also set by
//! `--strings-fmf`), so every value of theirs is kept.
//!
//! Also left out: debugPrintFlatForms, which only tracing reaches. The block that cvc5 compiles only with CVC5_ASSERTIONS is kept
//! under eikon's `assertions` feature.
//!
//! Where cvc5 iterates over a hash table: processNEqc looks for a conflict
//! between its unique normal forms in the order of an `std::unordered_map`
//! (`nfCache`). eikon's `HashMap` iterates in another order, which can change
//! which of several conflicting pairs is reported, and the order in which the
//! equalities between them are made and rewritten (docs/porting.md, "Hash
//! tables iterate in their own order").

use std::cell::{Cell, Ref, RefCell};
use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::base::configuration::Configuration;
use crate::base::pointer::Pointer;
use crate::context::cdhashmap::CDHashMap;
use crate::context::cdhashset::CDHashSet;
use crate::expr::node::Node;
use crate::expr::type_node::TypeNode;
use crate::options::{ProcessLoopMode, TheoryOfMode};
use crate::proof::proof_generator::ProofGenerator;
use crate::proof::trust_node::TrustNode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::smt::logic_exception::LogicException;
use crate::theory::incomplete_id::IncompleteId;
use crate::theory::inference_id::InferenceId;
use crate::theory::inference_manager_buffered::InferenceManagerBuffered;
use crate::theory::lemma_property::LemmaProperty;
use crate::theory::strings::base_solver::BaseSolver;
use crate::theory::strings::infer_info::{
    InferInfo, InferSideEffectProcess, LENGTH_GEQ_ONE, LENGTH_SPLIT,
};
use crate::theory::strings::inference_manager::InferenceManager;
use crate::theory::strings::normal_form::NormalForm;
use crate::theory::strings::skolem_cache::StringSkolemId::SK_PURIFY;
use crate::theory::strings::solver_state::SolverState;
use crate::theory::strings::strings_entail::StringsEntail;
use crate::theory::strings::term_registry::TermRegistry;
use crate::theory::strings::theory_strings_utils::utils;
use crate::theory::strings::word::Word;
use crate::theory::theory_inference::TheoryInference;
use crate::theory::theory_inference_manager::TheoryInferenceManager;
use crate::theory::theory_state::TheoryState;
use crate::theory::uf::equality_engine_iterator::EqClassIterator;
use crate::util::hash::HashMap;
use crate::util::string::String;
use crate::{Assert, AssertEqual, DebugUnhandled, Kind, ProofRule, Rational, Unreachable, throw};

type NodeIntMap = CDHashMap<Node, i32>;
type NodeSet = CDHashSet<Node>;

/// This data structure encapsulates an inference for the core solver of the
/// theory of strings. This includes the form of the inference to be processed
/// by the inference manager, the side effects it generates for the core
/// solver, and information used for heuristics and debugging.
#[derive(Clone)]
pub struct CoreInferInfo {
    /// The infer info of this class
    pub d_infer: InferInfo,
    /// The index in the normal forms under which this inference is addressing.
    /// For example, if the inference is inferring x = y from |x|=|y| and
    ///   w ++ x ++ ... = w ++ y ++ ...
    /// then d_index is 1, since x and y are at index 1 in these concat terms.
    pub d_index: u32,
    /// for debugging
    ///
    /// The base pair of strings d_i/d_j that led to the inference, and whether
    /// (d_rev) we were processing the normal forms of these strings in reverse
    /// direction.
    pub d_i: Node,
    pub d_j: Node,
    pub d_rev: bool,
}

impl CoreInferInfo {
    pub fn new(id: InferenceId) -> Self {
        Self {
            d_infer: InferInfo::new(id),
            d_index: 0,
            d_i: Node::null(),
            d_j: Node::null(),
            d_rev: false,
        }
    }
}

/// Result of processLoop() below.
#[allow(non_camel_case_types)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ProcessLoopResult {
    /// Loop processing made an inference
    INFERENCE,
    /// Loop processing detected a conflict
    CONFLICT,
    /// Loop not processed or no loop detected
    SKIPPED,
}

/// The core solver for the theory of strings
///
/// This implements techniques for handling (dis)equalities involving
/// string concatenation terms based on the procedure by Liang et al CAV 2014.
pub struct CoreSolver {
    base: EnvObj,
    /// eikon: this object, which it gives to the inferences whose side effects
    /// it processes (see the header).
    d_this: Weak<CoreSolver>,
    /// The solver state object
    d_state: Weak<SolverState>,
    /// The (custom) output channel of the theory of strings
    d_im: Weak<InferenceManager>,
    /// Reference to the term registry of theory of strings
    d_termReg: Weak<TermRegistry>,
    /// reference to the base solver, used for certain queries
    d_bsolver: Weak<BaseSolver>,
    /// Commonly used constants
    d_true: Node,
    d_false: Node,
    d_one: Node,
    /// The list of equivalence classes of type string. These are ordered based
    /// on the ordering described in checkCycles.
    d_strings_eqc: RefCell<Vec<Node>>,
    /// The relevant disequalities
    d_rlvDeq: RefCell<Vec<Node>>,
    /// map from terms to their normal forms
    d_normal_form: RefCell<BTreeMap<Node, NormalForm>>,
    /// In certain cases, we know that two terms are equivalent despite
    /// not having to verify their normal forms are identical. For example,
    /// after applying the R-Loop rule to two terms a and b, we know they
    /// are entailed to be equal in the current context without having
    /// to look at their normal forms. We call (a,b) a normal form pair.
    ///
    /// We map representative terms a to a list of nodes b1,...,bn such that
    /// (a,b1) ... (a, bn) are normal form pairs. This list is SAT-context
    /// dependent. We use a context-dependent integer along with a context
    /// indepedent map from nodes to lists of nodes to model this, given by
    /// the two data members below.
    d_nfPairs: NodeIntMap,
    d_nf_pairs_data: RefCell<BTreeMap<Node, Vec<Node>>>,
    /// list of non-congruent concat terms in each equivalence class
    d_eqc: RefCell<BTreeMap<Node, Vec<Node>>>,
    /// The flat form for each equivalence class. For a term (str.++ t1 ... tn),
    /// this is a list of the form (r_{i1} ... r_{im}) where each empty t1...tn
    /// is dropped and the others are replaced in order with their
    /// representative.
    d_flat_form: RefCell<BTreeMap<Node, Vec<Node>>>,
    /// For each component r_{i1} ... r_{im} in a flat form, this stores
    /// the argument number of the t1 ... tn they were generated from.
    d_flat_form_index: RefCell<BTreeMap<Node, Vec<usize>>>,
    /// Set of equalities for which we have applied extensionality.
    d_extDeq: NodeSet,
    /// If not IncompleteId::NONE, this is reason why the normal form
    /// computation was model unsound. We set model incomplete in the lemma
    /// phase of normal form equality computation if necessary.
    d_modelUnsoundId: Cell<IncompleteId>,
    /// Possible inferences, computed during the propagation phase of
    /// normal form equality computation, and sent during the lemma phase.
    d_pinfers: RefCell<Vec<CoreInferInfo>>,
}

/// eikon: mutable references to two distinct elements of v.
fn getTwoMut<T>(v: &mut [T], a: usize, b: usize) -> (&mut T, &mut T) {
    Assert!(a != b);
    if a < b {
        let (l, r) = v.split_at_mut(b);
        (&mut l[a], &mut r[0])
    } else {
        let (l, r) = v.split_at_mut(a);
        (&mut r[0], &mut l[b])
    }
}

impl CoreSolver {
    pub fn new(
        env: &Rc<Env>,
        s: &Weak<SolverState>,
        im: &Weak<InferenceManager>,
        tr: &Weak<TermRegistry>,
        bs: &Weak<BaseSolver>,
    ) -> Rc<Self> {
        Rc::new_cyclic(|this: &Weak<CoreSolver>| {
            let base = EnvObj::new(env);
            let d_nfPairs = CDHashMap::new(&base.context());
            let d_extDeq = CDHashSet::new(&base.userContext());
            let nm = base.nodeManager();
            let d_one = nm.mkConstInt(&Rational::from(1));
            let d_true = nm.mkConst(&true);
            let d_false = nm.mkConst(&false);
            Self {
                base,
                d_this: this.clone(),
                d_state: s.clone(),
                d_im: im.clone(),
                d_termReg: tr.clone(),
                d_bsolver: bs.clone(),
                d_true,
                d_false,
                d_one,
                d_strings_eqc: RefCell::new(Vec::new()),
                d_rlvDeq: RefCell::new(Vec::new()),
                d_normal_form: RefCell::new(BTreeMap::new()),
                d_nfPairs,
                d_nf_pairs_data: RefCell::new(BTreeMap::new()),
                d_eqc: RefCell::new(BTreeMap::new()),
                d_flat_form: RefCell::new(BTreeMap::new()),
                d_flat_form_index: RefCell::new(BTreeMap::new()),
                d_extDeq,
                d_modelUnsoundId: Cell::new(IncompleteId::NONE),
                d_pinfers: RefCell::new(Vec::new()),
            }
        })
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

    fn bsolver(&self) -> Rc<BaseSolver> {
        self.d_bsolver.get()
    }

    //-----------------------inference steps
    /// check cycles
    ///
    /// This inference schema ensures that a containment ordering < over the
    /// string equivalence classes is acyclic. We define this ordering < such
    /// that for equivalence classes e1 = { t1...tn } and e2 = { s1...sm },
    /// e1 < e2 if there exists a ti whose flat form (see below) is
    /// [w1...sj...wk] for some i,j. If e1 < ... < en < e1 for some chain, we
    /// infer that the flat form components that do not constitute this chain,
    /// e.g. (w1...wk) \ sj in the flat form above, must be empty.
    ///
    /// For more details, see the inference S-Cycle in Liang et al CAV 2014.
    pub fn checkCycles(&self) {
        // first check for cycles, while building ordering of equivalence
        // classes
        self.d_flat_form.borrow_mut().clear();
        self.d_flat_form_index.borrow_mut().clear();
        self.d_eqc.borrow_mut().clear();
        // Rebuild strings eqc based on acyclic ordering, first copy the
        // equivalence classes from the base solver.
        let eqc = self.bsolver().getStringLikeEqc().clone();
        self.d_strings_eqc.borrow_mut().clear();
        let im = self.im();
        for r in &eqc {
            let mut curr: Vec<Node> = Vec::new();
            let mut exp: Vec<Node> = Vec::new();
            self.checkCycles_eqc(r, &mut curr, &mut exp);
            if im.hasProcessed() {
                return;
            }
        }
    }

    /// check flat forms
    ///
    /// This applies an inference schema based on "flat forms". The flat form
    /// of a string term t is a vector of representative terms [r1, ..., rn]
    /// such that t is of the form t1 ++ ... ++ tm and r1 ++ ... ++ rn is
    /// equivalent to rewrite( [t1] ++ ... ++ [tm] ), where [t1] denotes the
    /// representative of the equivalence class containing t1. For example, if
    /// t is y ++ z ++ z, E is { y = "", w = z }, and w is the representative
    /// of the equivalence class { w, z }, then the flat form of t is [w, w].
    /// Say t1 and t2 are terms in the same equivalence classes with flat forms
    /// [r1...rn] and [s1...sm]. We may infer various facts based on this pair
    /// of terms. For example:
    ///   ri = si, if ri != si, rj == sj for each j < i, and len(ri)=len(si),
    ///   rn = sn, if n=m and rj == sj for each j < n,
    ///   ri = empty, if n=m+1 and ri == rj for each i=1,...,m.
    /// We refer to these as "unify", "endpoint-eq" and "endpoint-emp"
    /// inferences respectively.
    ///
    /// Notice that this inference scheme is an optimization and not needed for
    /// model-soundness. The motivation for this schema is that it is simpler
    /// than checkNormalFormsEq, which can be seen as a recursive version of
    /// this schema (see difference of "normal form" vs "flat form" below), and
    /// checkNormalFormsEq is complete, in the sense that if it passes with no
    /// inferences, we are ensured that all string equalities in the current
    /// context are satisfied.
    ///
    /// Must call checkCycles before this function in a strategy.
    pub fn checkFlatForms(&self) {
        let state = self.state();
        let im = self.im();
        let bsolver = self.bsolver();
        let strings_eqc = self.d_strings_eqc.borrow().clone();

        // inferences without recursively expanding flat forms

        //(1) approximate equality by containment, infer conflicts
        for eqc in &strings_eqc {
            let c = bsolver.getConstantEqc(eqc);
            if !c.isNull() {
                // if equivalence class is constant, all component constants in
                // flat forms must be contained in it, in order
                let it = self.d_eqc.borrow().get(eqc).cloned();
                if let Some(it) = it {
                    for n in &it {
                        let ffn = self
                            .d_flat_form
                            .borrow_mut()
                            .entry(n.clone())
                            .or_default()
                            .clone();
                        let mut firstc: i32 = 0;
                        let mut lastc: i32 = 0;
                        if !StringsEntail::canConstantContainList(&c, &ffn, &mut firstc, &mut lastc)
                        {
                            let ffin = self
                                .d_flat_form_index
                                .borrow_mut()
                                .entry(n.clone())
                                .or_default()
                                .clone();
                            // conflict, explanation is n = base ^ base = c ^
                            // relevant portion of ( n = f[n] )
                            let mut exp: Vec<Node> = Vec::new();
                            for e in firstc..=lastc {
                                let e = e as usize;
                                if ffn[e].isConst() {
                                    Assert!(e < ffin.len());
                                    Assert!(ffin[e] < n.getNumChildren());
                                    im.addToExplanation(
                                        &Node::from(&n[ffin[e]]),
                                        &ffn[e],
                                        &mut exp,
                                    );
                                }
                            }
                            bsolver.explainConstantEqc(n, eqc, &mut exp);
                            let conc = self.d_false.clone();
                            im.sendInference(&exp, &conc, InferenceId::STRINGS_F_NCTN, None, None);
                            return;
                        }
                    }
                }
            }
        }

        //(2) scan lists, unification to infer conflicts and equalities
        for eqc in &strings_eqc {
            let it = match self.d_eqc.borrow().get(eqc) {
                Some(it) if it.len() > 1 => it.clone(),
                _ => continue,
            };
            // iterate over start index
            for start in 0..(it.len() - 1) {
                for r in 0..2 {
                    let isRev = r == 1;
                    self.checkFlatForm(&it, start, isRev);
                    if state.isInConflict() {
                        return;
                    }

                    for n in &it {
                        self.d_flat_form
                            .borrow_mut()
                            .entry(n.clone())
                            .or_default()
                            .reverse();
                        self.d_flat_form_index
                            .borrow_mut()
                            .entry(n.clone())
                            .or_default()
                            .reverse();
                    }
                }
            }
        }
    }

    //--------------------------for checkFlatForm
    /// This checks whether there are flat form inferences between eqc[start]
    /// and eqc[j] for some j>start. If the flag isRev is true, we check for
    /// flat form interferences in the reverse direction of the flat forms
    /// (note: `d_flat_form` and `d_flat_form_index` must be in reverse order
    /// if `isRev` is true). For more details, see checkFlatForms below.
    #[allow(clippy::needless_range_loop)]
    fn checkFlatForm(&self, eqc: &[Node], start: usize, isRev: bool) {
        let state = self.state();
        let im = self.im();
        let bsolver = self.bsolver();
        let nm = self.base.nodeManager();
        // eikon: the flat forms of the terms in eqc, which this method only
        // reads, copied so that no borrow is held across the calls below
        let mut ff: BTreeMap<Node, Vec<Node>> = BTreeMap::new();
        let mut ffi: BTreeMap<Node, Vec<usize>> = BTreeMap::new();
        {
            let mut d_flat_form = self.d_flat_form.borrow_mut();
            let mut d_flat_form_index = self.d_flat_form_index.borrow_mut();
            for n in eqc {
                ff.insert(n.clone(), d_flat_form.entry(n.clone()).or_default().clone());
                ffi.insert(
                    n.clone(),
                    d_flat_form_index.entry(n.clone()).or_default().clone(),
                );
            }
        }
        let mut count: usize = 0;
        // We check for flat form inferences involving `eqc[start]` and terms
        // past `start`. If there was a flat form inference involving
        // `eqc[start]` and a term at a smaller index `i`, we would have found
        // it with when `start` was `i`. Thus, we mark the preceeding terms in
        // the equivalence class as ineligible.
        let mut inelig: Vec<Node> = eqc[..start + 1].to_vec();
        let mut a = eqc[start].clone();
        let mut b = Node::null();
        // the length explanation
        let mut lant = Node::null();
        loop {
            let mut exp: Vec<Node> = Vec::new();
            let mut conc = Node::null();
            let mut infType = InferenceId::UNKNOWN;
            let eqc_size = eqc.len();
            let asize = ff[&a].len();
            if count == asize {
                for i in (start + 1)..eqc_size {
                    b = eqc[i].clone();
                    if inelig.contains(&b) {
                        continue;
                    }

                    let bsize = ff[&b].len();
                    if count < bsize {
                        // endpoint
                        let emp = Word::mkEmptyWord(&a.getType(None));
                        let mut conc_c: Vec<Node> = Vec::new();
                        for j in count..bsize {
                            conc_c.push(b[ffi[&b][j]].eqNode(&emp));
                        }
                        Assert!(!conc_c.is_empty());
                        conc = utils::mkAnd(&nm, &conc_c);
                        infType = InferenceId::STRINGS_F_ENDPOINT_EMP;
                        Assert!(count > 0);
                        // swap, will enforce is empty past current
                        a = eqc[i].clone();
                        b = eqc[start].clone();
                        break;
                    }
                    inelig.push(eqc[i].clone());
                }
            } else {
                let curr = ff[&a][count].clone();
                let curr_c = bsolver.getConstantEqc(&curr);
                let ac = Node::from(&a[ffi[&a][count]]);
                let mut lexp: Vec<Node> = Vec::new();
                let lcurr = state.getLength(&ac, &mut lexp, None);
                for i in (start + 1)..eqc_size {
                    b = eqc[i].clone();
                    if inelig.contains(&b) {
                        continue;
                    }

                    if count == ff[&b].len() {
                        inelig.push(b.clone());
                        // endpoint
                        let emp = Word::mkEmptyWord(&a.getType(None));
                        let mut conc_c: Vec<Node> = Vec::new();
                        for j in count..asize {
                            conc_c.push(a[ffi[&a][j]].eqNode(&emp));
                        }
                        Assert!(!conc_c.is_empty());
                        conc = utils::mkAnd(&nm, &conc_c);
                        infType = InferenceId::STRINGS_F_ENDPOINT_EMP;
                        Assert!(count > 0);
                        break;
                    } else {
                        let cc = ff[&b][count].clone();
                        if cc != curr {
                            let bc = Node::from(&b[ffi[&b][count]]);
                            inelig.push(b.clone());
                            Assert!(!state.areEqual(&curr, &cc));
                            let cc_c = bsolver.getConstantEqc(&cc);
                            if !curr_c.isNull() && !cc_c.isNull() {
                                // check for constant conflict
                                let mut index: usize = 0;
                                let s = Word::splitConstant(&cc_c, &curr_c, &mut index, isRev);
                                if s.isNull() {
                                    bsolver.explainConstantEqc(&ac, &curr, &mut exp);
                                    bsolver.explainConstantEqc(&bc, &cc, &mut exp);
                                    conc = self.d_false.clone();
                                    infType = InferenceId::STRINGS_F_CONST;
                                    break;
                                }
                            } else if ff[&a].len().wrapping_sub(1) == count
                                && ff[&b].len().wrapping_sub(1) == count
                            {
                                conc = ac.eqNode(&bc);
                                infType = InferenceId::STRINGS_F_ENDPOINT_EQ;
                                break;
                            } else {
                                // if lengths are the same, apply LengthEq
                                let mut lexp2: Vec<Node> = Vec::new();
                                let lcc = state.getLength(&bc, &mut lexp2, None);
                                if state.areEqual(&lcurr, &lcc) {
                                    let mut lexpc: Vec<Node> = Vec::new();
                                    lexpc.extend(lexp.iter().cloned());
                                    lexpc.extend(lexp2.iter().cloned());
                                    im.addToExplanation(&lcurr, &lcc, &mut lexpc);
                                    lant = utils::mkAnd(&nm, &lexpc);
                                    conc = ac.eqNode(&bc);
                                    infType = InferenceId::STRINGS_F_UNIFY;
                                    break;
                                }
                            }
                        }
                    }
                }
            }
            if !conc.isNull() {
                // explain why prefixes up to now were the same
                for j in 0..count {
                    im.addToExplanation(
                        &Node::from(&a[ffi[&a][j]]),
                        &Node::from(&b[ffi[&b][j]]),
                        &mut exp,
                    );
                }
                // explain why other components up to now are empty
                for t in 0..2 {
                    let c = if t == 0 { &a } else { &b };
                    let jj: i64 = if infType == InferenceId::STRINGS_F_ENDPOINT_EQ
                        || (t == 1 && infType == InferenceId::STRINGS_F_ENDPOINT_EMP)
                    {
                        // explain all the empty components for F_EndpointEq,
                        // all for the short end for F_EndpointEmp
                        if isRev { -1 } else { c.getNumChildren() as i64 }
                    } else if t == 0 {
                        ffi[&a][count] as i64
                    } else {
                        ffi[&b][count] as i64
                    };
                    let startj: i64 = if isRev { jj + 1 } else { 0 };
                    let endj: i64 = if isRev { c.getNumChildren() as i64 } else { jj };
                    let emp = Word::mkEmptyWord(&a.getType(None));
                    for j in startj..endj {
                        let cj = Node::from(&c[j as usize]);
                        if state.areEqual(&cj, &emp) {
                            im.addToExplanation(&cj, &emp, &mut exp);
                        }
                    }
                }
                im.addToExplanation(&a, &b, &mut exp);
                if !lant.isNull() {
                    // add the length explanation
                    exp.push(lant.clone());
                }
                // Notice that F_EndpointEmp is not typically applied, since
                // strict prefix equality ( a.b = a ) where a,b non-empty
                // is conflicting by arithmetic len(a.b)=len(a)+len(b)!=len(a)
                // when len(b)!=0. Although if we do not infer this conflict
                // eagerly, it may be applied (see #3272).
                im.sendInference(&exp, &conc, infType, Some(isRev), None);
                if state.isInConflict() {
                    return;
                }
                break;
            }
            count += 1;
            if inelig.len() >= eqc.len() {
                break;
            }
        }
    }
    //--------------------------end for checkFlatForm

    //--------------------------for checkCycles
    /// Search for a cycle starting at eqc. When returning a cycle
    /// representative, exp contains pairs (= component next-representative),
    /// (= current-representative concatenation) in reverse traversal order.
    /// Reflexive equalities are retained to preserve the pairs for proofs.
    fn checkCycles_eqc(&self, eqc: &Node, curr: &mut Vec<Node>, exp: &mut Vec<Node>) -> Node {
        if curr.contains(eqc) {
            // a loop
            return eqc.clone();
        } else if !self.d_strings_eqc.borrow().contains(eqc) {
            curr.push(eqc.clone());
            let emp = Word::mkEmptyWord(&eqc.getType(None));
            // look at all terms in this equivalence class
            let state = self.state();
            let im = self.im();
            let termReg = self.termReg();
            let bsolver = self.bsolver();
            let ee = state.getEqualityEngine().expect("an equality engine");
            let mut hasRlv = false;
            for n in EqClassIterator::new(eqc, &ee) {
                if !termReg.getRelevantTermSet().contains(&n) {
                    // not relevant, skip
                    continue;
                }
                hasRlv = true;
                if n.getKind() != Kind::STRING_CONCAT || bsolver.isCongruent(&n) {
                    continue;
                }
                if *eqc != emp {
                    self.d_eqc
                        .borrow_mut()
                        .entry(eqc.clone())
                        .or_default()
                        .push(n.clone());
                }
                let nchild = n.getNumChildren();
                for i in 0..nchild {
                    let nc = Node::from(&n[i]);
                    let nr = Node::from(&state.getRepresentative(&nc));
                    if *eqc == emp {
                        // for empty eqc, ensure all components are empty
                        if nr != emp {
                            let exps = [n.eqNode(&emp)];
                            im.sendInference(
                                &exps,
                                &nc.eqNode(&emp),
                                InferenceId::STRINGS_I_CYCLE_E,
                                None,
                                None,
                            );
                            return Node::null();
                        }
                    } else {
                        if nr != emp {
                            self.d_flat_form
                                .borrow_mut()
                                .entry(n.clone())
                                .or_default()
                                .push(nr.clone());
                            self.d_flat_form_index
                                .borrow_mut()
                                .entry(n.clone())
                                .or_default()
                                .push(i);
                        }
                        // for non-empty eqc, recurse and see if we find a loop
                        let ncy = self.checkCycles_eqc(&nr, curr, exp);
                        if !ncy.isNull() {
                            // Record each edge of the cycle as a pair: its
                            // component is equal to the next representative,
                            // and the current representative is equal to its
                            // concatenation. Keep reflexive equalities so proof
                            // reconstruction can identify the pairs, with the
                            // main equality last. The pairs are ordered from
                            // the end of the cycle back to its start.
                            exp.push(nc.eqNode(&nr));
                            exp.push(eqc.eqNode(&n));
                            if ncy == *eqc {
                                // can infer all other components must be empty
                                for j in 0..nchild {
                                    // take first non-empty
                                    if j != i && !state.areEqual(&n[j], &emp) {
                                        im.sendInference(
                                            exp,
                                            &n[j].eqNode(&emp),
                                            InferenceId::STRINGS_I_CYCLE,
                                            None,
                                            None,
                                        );
                                        return Node::null();
                                    }
                                }
                                // should find a non-empty component, otherwise
                                // would have been singular congruent (I_Norm_S)
                                DebugUnhandled!();
                            } else {
                                return ncy;
                            }
                        } else if im.hasProcessed() {
                            return Node::null();
                        }
                    }
                }
            }
            curr.pop();
            // if there was at least one relevant term, we add to the list
            if hasRlv {
                // now we can add it to the list of equivalence classes
                self.d_strings_eqc.borrow_mut().push(eqc.clone());
            }
        } else {
            // already processed
        }
        Node::null()
    }
    //--------------------------end for checkCycles

    /// check normal forms equalities
    ///
    /// This applies an inference schema based on "normal forms". The normal
    /// form of an equivalence class of string terms e = {t1, ..., tn} union
    /// {x1....xn}, where t1...tn are concatenation terms is a vector of
    /// representative terms [r1, ..., rm] such that:
    /// (1) if n=0, then m=1 and r1 is the representative of e,
    /// (2) if n>0, say
    ///   t1 = t^1_1 ++ ... ++ t^1_m_1
    ///   ...
    ///   tn = t^1_n ++ ... ++ t^_m_n
    /// for *each* i=1, ..., n, the result of concenating the normal forms of
    /// t^1_1 ++ ... ++ t^1_m_1 is equal to [r1, ..., rm]. If an equivalence
    /// class can be assigned a normal form, then all equalities between ti
    /// and tj are satisfied by all models that correspond to extensions of the
    /// current assignment. For further detail on this terminology, see Liang
    /// et al CAV 2014.
    ///
    /// Notice that all constant words are implicitly considered concatenation
    /// of their characters, e.g. "abc" is treated as "a" ++ "b" ++ "c".
    ///
    /// At a high level, we build normal forms for equivalence classes
    /// bottom-up, starting with equivalence classes that are minimal with
    /// respect to the containment ordering < computed during checkCycles.
    /// While computing a normal form for an equivalence class, we may infer
    /// equalities between components of strings that must be equal (e.g. x=y
    /// when x++z == y++w when len(x)==len(y) is asserted), derive conflicts if
    /// two strings have disequal prefixes/suffixes (e.g. "a" ++ x == "b" ++ y
    /// is a conflict), or split string terms into smaller components using
    /// fresh skolem variables (see Inference values with names "SPLIT"). We
    /// also may introduce regular expression constraints in this method for
    /// looping word equations (see the Inference INFER_FLOOP).
    ///
    /// If this inference schema returns no facts, lemmas, or conflicts, then
    /// we have successfully assigned normal forms for all equivalence classes,
    /// as stored in d_normal_forms. Otherwise, this method may add a fact,
    /// lemma, or conflict based on inferences in the Inference enumeration
    /// above.
    ///
    /// This check is stratified into two phases. When checkNormalFormsEqProp
    /// is called, this may:
    /// (A) trigger new facts or conflicts,
    /// (B) compute a set of possible lemmas,
    /// (C) determine that there is nothing to do, in which case normal forms
    /// are assigned for all equivalence classes.
    /// In the case of (B), the possible lemmas are buffered in this class, and
    /// are sent to the inference manager only when checkNormalFormsEq is
    /// called. In the case of (C), it is possible that model unsoundness was
    /// introduced, for example, by ignoring cyclic word equations. In this
    /// case, we setModelUnsound on the output channel during
    /// checkNormalFormsEq below.
    pub fn checkNormalFormsEqProp(&self) {
        let im = self.im();
        let termReg = self.termReg();
        let nm = self.base.nodeManager();
        // Reset the possible inferences and model unsoundness id. These are
        // set in this method and processed in checkNormalFormsEq.
        self.d_pinfers.borrow_mut().clear();
        self.d_modelUnsoundId.set(IncompleteId::NONE);
        // calculate normal forms for each equivalence class, possibly adding
        // splitting lemmas
        self.d_normal_form.borrow_mut().clear();
        // map from normal form terms (the concatenation of the terms in the
        // normal form) to the equivalence that had that normal form
        let mut nf_to_eqc: BTreeMap<Node, Node> = BTreeMap::new();
        let strings_eqc = self.d_strings_eqc.borrow().clone();
        for eqc in &strings_eqc {
            Assert!(self.d_pinfers.borrow().is_empty());
            let stype = eqc.getType(None);
            // eikon: d_pinfers, which is empty here, is filled outside its
            // RefCell
            let mut pinfers: Vec<CoreInferInfo> = Vec::new();
            self.normalizeEquivalenceClass(eqc, &stype, &mut pinfers);
            *self.d_pinfers.borrow_mut() = pinfers;
            if im.hasProcessed() {
                return;
            }
            if !self.d_pinfers.borrow().is_empty() {
                // if we had a possible inference, we were unable to assign
                // a normal form to this equivalence class based on the call to
                // normalizeEquivalenceClass, we return. We process the possible
                // inferences later in checkNormalFormsEq if necessary.
                return;
            }
            let (nfe_nf, nfe_exp, nfe_base) = {
                let nfe = self.getNormalForm(eqc);
                (nfe.d_nf.clone(), nfe.d_exp.clone(), nfe.d_base.clone())
            };
            let nf_term = termReg.mkNConcat_vec(&nfe_nf, &stype);
            if let Some(itn) = nf_to_eqc.get(&nf_term).cloned() {
                let (nfe_eq_exp, nfe_eq_base) = {
                    let nfe_eq = self.getNormalForm(&itn);
                    (nfe_eq.d_exp.clone(), nfe_eq.d_base.clone())
                };
                // two equivalence classes have same normal form, merge
                let mut nf_exp: Vec<Node> = nfe_exp;
                if !nfe_eq_exp.is_empty() {
                    nf_exp.push(utils::mkAnd(&nm, &nfe_eq_exp));
                }
                let eq = nfe_base.eqNode(&nfe_eq_base);
                im.sendInference(&nf_exp, &eq, InferenceId::STRINGS_NORMAL_FORM, None, None);
                if im.hasProcessed() {
                    return;
                }
            } else {
                nf_to_eqc.insert(nf_term, eqc.clone());
            }
        }
    }

    //--------------------------for checkNormalFormsEq
    /// normalize equivalence class
    ///
    /// This method attempts to build a "normal form" for the equivalence class
    /// of string term n (for more details on normal forms, see normal_form.h
    /// or see Liang et al CAV 2014). In particular, this method checks whether
    /// the current normal form for each term in this equivalence class is
    /// identical. If it is not, then we add (at least one) inference to pinfer
    /// and abort the call.
    ///
    /// stype is the string-like type of the equivalence class we are
    /// processing.
    fn normalizeEquivalenceClass(
        &self,
        eqc: &Node,
        stype: &TypeNode,
        pinfer: &mut Vec<CoreInferInfo>,
    ) {
        let state = self.state();
        let im = self.im();
        let emp = Word::mkEmptyWord(stype);
        if state.areEqual(eqc, &emp) {
            if cfg!(feature = "assertions") {
                let terms = self
                    .d_eqc
                    .borrow_mut()
                    .entry(eqc.clone())
                    .or_default()
                    .clone();
                for n in &terms {
                    for i in 0..n.getNumChildren() {
                        Assert!(state.areEqual(&n[i], &emp));
                    }
                }
            }
            // do nothing
            self.d_normal_form
                .borrow_mut()
                .entry(eqc.clone())
                .or_default()
                .init(&emp);
        } else {
            // should not have computed the normal form of this equivalence
            // class yet
            Assert!(!self.d_normal_form.borrow().contains_key(eqc));
            // Normal forms for the relevant terms in the equivalence class of
            // eqc
            let mut normal_forms: Vec<NormalForm> = Vec::new();
            // map each term to its index in the above vector
            let mut term_to_nf_index: BTreeMap<Node, usize> = BTreeMap::new();
            // get the normal forms
            self.getNormalForms(eqc, &mut normal_forms, &mut term_to_nf_index, stype);
            if im.hasProcessed() {
                return;
            }
            // process the normal forms
            self.processNEqc(eqc, &mut normal_forms, stype, pinfer);
            // If we sent a lemma, or if pinfer is non-empty (a normal form
            // could not be assigned to this equivalence class), then we
            // return. The possible inferences (if necessary) will be processed
            // in checkNormalFormsEq.
            if im.hasProcessed() || !pinfer.is_empty() {
                return;
            }

            // construct the normal form
            Assert!(!normal_forms.is_empty());
            let mut nf_index: usize = 0;
            // we prefer taking the normal form whose base is the equivalence
            // class representative, since this leads to shorter explanations
            // in some cases.
            if let Some(&it) = term_to_nf_index.get(eqc) {
                nf_index = it;
            }
            self.d_normal_form
                .borrow_mut()
                .insert(eqc.clone(), normal_forms[nf_index].clone());
        }
    }
    //--------------------------end for checkNormalFormsEq

    //--------------------------- query functions
    /// Get relevant disequalities, which is a list of disequalities that are
    /// asserted in the current context between strings whose lengths are not
    /// already disequal. This list is filtered to not contain pairs of
    /// disequalities that are congruent.
    ///
    /// This list is used, e.g., when implementing the injectivity lemma schema
    /// for str.to_code.
    pub fn getRelevantDeq(&self) -> Ref<'_, Vec<Node>> {
        self.d_rlvDeq.borrow()
    }

    /// Has a normal form for n been computed?
    pub fn hasNormalForm(&self, n: &Node) -> bool {
        self.d_normal_form.borrow().contains_key(n)
    }

    /// Get normal form for string term n. For details on this data structure,
    /// see theory/strings/normal_form.h.
    ///
    /// This query is valid after a successful call to checkNormalFormsEq,
    /// e.g. a call where the inference manager was not given any lemmas or
    /// inferences.
    pub fn getNormalForm(&self, n: &Node) -> Ref<'_, NormalForm> {
        if !self.d_normal_form.borrow().contains_key(n) {
            // Shouln't ask for normal forms of strings that weren't computed.
            // This likely means that n is not a representative or not a term
            // in the current context. We simply return a default normal form
            // here in this case.
            DebugUnhandled!();
            self.d_normal_form
                .borrow_mut()
                .insert(n.clone(), NormalForm::default());
        }
        Ref::map(self.d_normal_form.borrow(), |m| &m[n])
    }

    /// get normal string
    ///
    /// This method returns the node that is equivalent to the normal form of
    /// x, and adds the corresponding explanation to nf_exp.
    ///
    /// For example, if x = y ++ z is an assertion in the current context,
    /// then this method returns the term y ++ z and adds x = y ++ z to nf_exp.
    pub fn getNormalString(&self, x: &Node, nf_exp: &mut Vec<Node>) -> Node {
        if !x.isConst() {
            let state = self.state();
            let termReg = self.termReg();
            let xr = Node::from(&state.getRepresentative(x));
            let stype = xr.getType(None);
            let it = self
                .d_normal_form
                .borrow()
                .get(&xr)
                .map(|nf| (nf.d_nf.clone(), nf.d_exp.clone(), nf.d_base.clone()));
            if let Some((nf_nf, nf_d_exp, nf_base)) = it {
                let ret = termReg.mkNConcat_vec(&nf_nf, &stype);
                nf_exp.extend(nf_d_exp);
                self.im().addToExplanation(x, &nf_base, nf_exp);
                return ret;
            }
            // if x does not have a normal form, then it should not occur in
            // the equality engine and hence should be its own representative.
            Assert!(xr == *x);
            if x.getKind() == Kind::STRING_CONCAT {
                let mut vec_nodes: Vec<Node> = Vec::new();
                for i in 0..x.getNumChildren() {
                    let nc = self.getNormalString(&Node::from(&x[i]), nf_exp);
                    vec_nodes.push(nc);
                }
                return termReg.mkNConcat_vec(&vec_nodes, &stype);
            }
        }
        x.clone()
    }
    //-------------------------- end query functions

    /// For each term in the equivalence class of eqc, this adds data
    /// regarding its normal form to normal_forms. The map term_to_nf_index
    /// maps terms to the index in normal_forms where their normal form data
    /// is located.
    ///
    /// stype is the string-like type of the equivalence class we are
    /// processing.
    fn getNormalForms(
        &self,
        eqc: &Node,
        normal_forms: &mut Vec<NormalForm>,
        term_to_nf_index: &mut BTreeMap<Node, usize>,
        stype: &TypeNode,
    ) {
        let state = self.state();
        let termReg = self.termReg();
        let bsolver = self.bsolver();
        let emp = Word::mkEmptyWord(stype);
        // constant for equivalence class
        let mut eqc_non_c = eqc.clone();
        let ee = state.getEqualityEngine().expect("an equality engine");
        for n in EqClassIterator::new(eqc, &ee) {
            // this check should be in sync with the check in checkCycles to
            // ensure we don't compute normal forms for irrelevant terms.
            if n.isConst()
                || (!bsolver.isCongruent(&n) && termReg.getRelevantTermSet().contains(&n))
            {
                let nk = n.getKind();
                let isCLike = utils::isConstantLike(&n);
                if isCLike || nk == Kind::STRING_CONCAT {
                    let mut nf_curr = NormalForm::new();
                    if isCLike {
                        nf_curr.init(&n);
                    } else if nk == Kind::STRING_CONCAT {
                        // set the base to n, we construct the other portions
                        // of nf_curr in the following.
                        nf_curr.d_base = n.clone();
                        for i in 0..n.getNumChildren() {
                            let nr = Node::from(&ee.getRepresentative(&n[i]));
                            // get the normal form for the component
                            let nfr = self.getNormalForm(&nr);
                            let nfrv = &nfr.d_nf;
                            let orig_size = nf_curr.d_nf.len() as u32;
                            let add_size = nfrv.len() as u32;
                            // if not the empty string, add to current normal
                            // form
                            if !nfrv.is_empty() {
                                // if in a build with assertions, we run the
                                // following block, which checks that normal
                                // forms do not have concat terms.
                                if Configuration::isAssertionBuild() {
                                    for nn in nfrv {
                                        Assert!(nn.getKind() != Kind::STRING_CONCAT);
                                    }
                                }
                                nf_curr.d_nf.extend(nfrv.iter().cloned());
                            }
                            // Track explanation for the normal form. This is
                            // in two parts. First, we must carry the
                            // explanation of the normal form computed for the
                            // representative nr.
                            for exp in &nfr.d_exp {
                                let dep = |b: bool| {
                                    nfr.d_expDep
                                        .get(exp)
                                        .and_then(|d| d.get(&b))
                                        .copied()
                                        .unwrap_or(0)
                                };
                                // The explanation is only relevant for the
                                // subsegment it was previously relevant for,
                                // shifted now based on its relative placement
                                // in the normal form of n.
                                nf_curr.addToExplanation(
                                    exp,
                                    orig_size.wrapping_add(dep(false)),
                                    orig_size.wrapping_add(add_size.wrapping_sub(dep(true))),
                                );
                            }
                            // Second, must explain that the component n[i] is
                            // equal to the base of the normal form for nr.
                            let base = nfr.d_base.clone();
                            drop(nfr);
                            if base != n[i] {
                                let eq = n[i].eqNode(&base);
                                // The equality is relevant for the entire
                                // current segment
                                nf_curr.addToExplanation(&eq, orig_size, orig_size + add_size);
                            }
                        }
                        // Now that we are finished with the loop, we convert
                        // forward indices to reverse indices in the
                        // explanation dependency information
                        let total_size = nf_curr.d_nf.len() as u32;
                        for ed in nf_curr.d_expDep.values_mut() {
                            let edt = ed.entry(true).or_default();
                            Assert!(total_size >= *edt);
                            *edt = total_size.wrapping_sub(*edt);
                        }
                    }
                    // if not equal to self
                    let currv = &nf_curr.d_nf;
                    if currv.len() > 1 || (currv.len() == 1 && utils::isConstantLike(&currv[0])) {
                        // if in a build with assertions, check that normal
                        // form is acyclic
                        if Configuration::isAssertionBuild() && currv.len() > 1 {
                            for c in currv {
                                Assert!(!state.areEqual(c, &n));
                            }
                        }
                        term_to_nf_index.insert(n.clone(), normal_forms.len());
                        normal_forms.push(nf_curr);
                    } else {
                        // this was redundant: combination of self + empty
                        // string(s)
                        let nn = if currv.is_empty() {
                            emp.clone()
                        } else {
                            currv[0].clone()
                        };
                        Assert!(state.areEqual(&nn, eqc));
                    }
                } else {
                    eqc_non_c = n.clone();
                }
            }
        }

        if normal_forms.is_empty() {
            // This case happens when there are no non-trivial normal forms for
            // this equivalence class. For example, given assertions:
            //   { x = y ++ z, x = y, z = "" }
            // The equivalence class of { x, y, y ++ z } is such that the
            // normal form of all terms is a variable (either x or y) in the
            // equivalence class itself. Thus, the normal form of this
            // equivalence class can be assigned to one of these variables.
            // We use a non-concatenation term among the terms in this
            // equivalence class, which is stored in eqc_non_c. The reason is
            // this does not require an explanation, whereas e.g. y ++ z would
            // require the explanation z = "" to justify its normal form is y.
            Assert!(eqc_non_c.getKind() != Kind::STRING_CONCAT);
            let mut nf_triv = NormalForm::new();
            nf_triv.init(&eqc_non_c);
            normal_forms.push(nf_triv);
        }
    }

    /// process normalize equivalence class
    ///
    /// This is called when an equivalence class eqc contains a set of terms
    /// that have normal forms given by the argument normal_forms. It either
    /// verifies that all normal forms in this vector are identical, or
    /// otherwise adds a conflict, lemma, or inference via the sendInference
    /// method.
    ///
    /// To prioritize one inference versus another, it builds a set of
    /// possible inferences, at most two for each pair of distinct normal
    /// forms, corresponding to processing the normal form pair in the
    /// (forward, reverse) directions. Once all possible inferences are
    /// recorded, it executes the one with highest priority based on the
    /// enumeration type Inference.
    ///
    /// stype is the string-like type of the equivalence class we are
    /// processing.
    #[allow(clippy::map_entry, clippy::needless_range_loop)]
    fn processNEqc(
        &self,
        eqc: &Node,
        normal_forms: &mut [NormalForm],
        stype: &TypeNode,
        pinfer: &mut Vec<CoreInferInfo>,
    ) {
        if normal_forms.len() <= 1 {
            return;
        }
        let state = self.state();
        let im = self.im();
        let termReg = self.termReg();
        let bsolver = self.bsolver();
        // if equivalence class is constant, approximate as containment, infer
        // conflicts
        let c = bsolver.getConstantEqc(eqc);
        // compute normal forms that are effectively unique
        let mut nfCache: HashMap<Node, usize> = HashMap::default();
        let mut nfIndices: Vec<usize> = Vec::new();
        let mut hasConstIndex = false;
        for i in 0..normal_forms.len() {
            let nfi = &normal_forms[i];
            let ni = termReg.mkNConcat_vec(&nfi.d_nf, stype);
            if !nfCache.contains_key(&ni) {
                // If the equivalence class is entailed to be constant, check
                // if the normal form cannot be contained in that constant.
                if !c.isNull() {
                    let mut firstc: i32 = 0;
                    let mut lastc: i32 = 0;
                    if !StringsEntail::canConstantContainList(
                        &c,
                        &nfi.d_nf,
                        &mut firstc,
                        &mut lastc,
                    ) {
                        let n = nfi.d_base.clone();
                        let mut exp: Vec<Node> = nfi.d_exp.clone();
                        // conflict, explanation is:
                        //  n = base ^ base = c ^ relevant porition of ( n = N[n] )
                        // Notice although not implemented, this can be
                        // minimized based on firstc/lastc,
                        // normal_forms_exp_depend.
                        bsolver.explainConstantEqc(&n, eqc, &mut exp);
                        im.sendInference(
                            &exp,
                            &self.d_false,
                            InferenceId::STRINGS_N_NCTN,
                            None,
                            None,
                        );
                        // conflict, finished
                        return;
                    }
                }

                let isConst = ni.isConst();
                nfCache.insert(ni, i);
                if isConst {
                    hasConstIndex = true;
                    nfIndices.insert(0, i);
                } else {
                    nfIndices.push(i);
                }
            }
        }
        let nnfs = nfIndices.len();

        // loop over all pairs
        for i in 0..(nnfs - 1) {
            // unify each normalform[j] with normal_forms[i]
            for j in (i + 1)..nnfs {
                let (nfi, nfj) = getTwoMut(normal_forms, nfIndices[i], nfIndices[j]);
                // ensure that normal_forms[i] and normal_forms[j] are the same
                // modulo equality, add to pinfer if not
                if self.isNormalFormPair(&nfi.d_base, &nfj.d_base) {
                    continue;
                }
                // process the reverse direction first (check for easy
                // conflicts and inferences)
                let mut rindex: u32 = 0;
                nfi.reverse();
                nfj.reverse();
                let ret = self.processSimpleNEq(nfi, nfj, &mut rindex, true, 0, pinfer, stype);
                nfi.reverse();
                nfj.reverse();
                if ret {
                    break;
                }
                if im.hasProcessed() {
                    break;
                }
                // AJR: for less aggressive endpoint inference
                // rindex = 0;

                let mut index: u32 = 0;
                if self.processSimpleNEq(nfi, nfj, &mut index, false, rindex, pinfer, stype) {
                    break;
                }
                if im.hasProcessed() {
                    break;
                }
            }
            if hasConstIndex || im.hasProcessed() {
                break;
            }
        }
        if state.isInConflict() {
            // conflict, we are done
            return;
        }
        // Go back and check for normal form equality conflicts. These take
        // precedence over any facts and lemmas.
        for (nif, nis) in &nfCache {
            for (njf, njs) in &nfCache {
                if nif >= njf {
                    // avoid duplicate comparisons
                    continue;
                }
                let mut eq = nif.eqNode(njf);
                eq = self.base.rewrite(&eq);
                if eq == self.d_false {
                    let mut exp: Vec<Node> = Vec::new();
                    let nfi = &normal_forms[*nis];
                    let nfj = &normal_forms[*njs];
                    exp.extend(nfi.d_exp.iter().cloned());
                    exp.extend(nfj.d_exp.iter().cloned());
                    exp.push(nfi.d_base.eqNode(&nfj.d_base));
                    im.sendInference(
                        &exp,
                        &self.d_false,
                        InferenceId::STRINGS_N_EQ_CONF,
                        None,
                        None,
                    );
                    return;
                }
            }
            if im.hasProcessed() {
                break;
            }
        }
    }

    /// process simple normal equality
    ///
    /// This method is called when two equal terms have normal forms nfi and
    /// nfj. It adds (typically at most one) possible inference to the vector
    /// pinfer. This inference is in the form of an CoreInferInfo object, which
    /// stores the necessary information regarding how to process the
    /// inference.
    ///
    /// index: The index in the normal form vectors (nfi.d_nf and nfj.d_nf)
    ///   that we are currently checking. This method will increment this
    ///   index until it finds an index where these vectors differ, or until it
    ///   reaches the end of these vectors.
    /// isRev: Whether we are processing the normal forms in reverse
    ///   direction. Notice in this case the normal form vectors have been
    ///   reversed, hence, many operations are identical to the forward case,
    ///   e.g. index is incremented not decremented, while others require
    ///   special care, e.g. constant strings "ABC" in the normal form vectors
    ///   are not reversed to "CBA" and hence all operations should assume a
    ///   flipped semantics for constants when isRev is true,
    /// rproc: the number of string components on the suffix of the normal
    ///   form of nfi and nfj that were already processed. This is used when
    ///   using fowards/backwards traversals of normal forms to ensure that
    ///   duplicate inferences are not processed.
    /// pinfer: the set of possible inferences we add to.
    ///
    /// stype is the string-like type of the equivalence class we are
    /// processing.
    ///
    /// @return true if the normal forms are equal
    #[allow(clippy::needless_range_loop, clippy::too_many_arguments)]
    fn processSimpleNEq(
        &self,
        nfi: &mut NormalForm,
        nfj: &mut NormalForm,
        index: &mut u32,
        isRev: bool,
        rproc: u32,
        pinfer: &mut Vec<CoreInferInfo>,
        stype: &TypeNode,
    ) -> bool {
        let nm = self.base.nodeManager();
        let state = self.state();
        let im = self.im();
        let termReg = self.termReg();
        let emp = Word::mkEmptyWord(stype);

        let rproc_u = rproc as usize;
        Assert!(rproc_u <= nfi.d_nf.len() && rproc_u <= nfj.d_nf.len());
        loop {
            let idx = *index as usize;
            let lhsDone = idx == (nfi.d_nf.len() - rproc_u);
            let rhsDone = idx == (nfj.d_nf.len() - rproc_u);
            if lhsDone && rhsDone {
                // We are done with both normal forms
                return true;
            } else if lhsDone || rhsDone {
                // Only one side is done so the remainder of the other side must
                // be empty
                let nfkv = if idx == (nfi.d_nf.len() - rproc_u) {
                    nfj.d_nf.clone()
                } else {
                    nfi.d_nf.clone()
                };
                let mut index_k = idx;
                let mut curr_exp: Vec<Node> = Vec::new();
                NormalForm::getExplanationForPrefixEq(nfi, nfj, -1, -1, &mut curr_exp);
                while !state.isInConflict() && index_k < (nfkv.len() - rproc_u) {
                    // can infer that this string must be empty
                    let eq = nfkv[index_k].eqNode(&emp);
                    Assert!(!state.areEqual(&emp, &nfkv[index_k]));
                    im.sendInference(
                        &curr_exp,
                        &eq,
                        InferenceId::STRINGS_N_ENDPOINT_EMP,
                        Some(isRev),
                        None,
                    );
                    index_k += 1;
                }
                break;
            }

            // We have inferred that the normal forms up to position `index`
            // are equivalent. Below, we refer to the components at the current
            // position of the normal form as `x` and `y`.
            //
            // E.g. x ++ ... = y ++ ...
            let x = nfi.d_nf[idx].clone();
            let y = nfj.d_nf[idx].clone();

            // require checking equal here, usually x == y, but this also holds
            // the case of (str.unit a) and (str.unit b) for distinct a, b,
            // where we do not want to unify these terms here.
            if state.areEqual(&x, &y) {
                // The normal forms have the same term at the current position.
                // We just continue with the next index. By construction of the
                // normal forms, we end up in this case if the two components
                // are equal according to the equality engine (i.e. we cannot
                // have different x and y terms that are equal in the equality
                // engine).
                //
                // E.g. x ++ x' ++ ... = x ++ y' ++ ... ---> x' ++ ... = y' ++ ...
                *index += 1;
                continue;
            }

            let mut lenExp: Vec<Node> = Vec::new();
            let xLenTerm = state.getLength(&x, &mut lenExp, None);
            let yLenTerm = state.getLength(&y, &mut lenExp, None);

            if state.areEqual(&xLenTerm, &yLenTerm) {
                let mut ant: Vec<Node> = Vec::new();
                NormalForm::getExplanationForPrefixEq(
                    nfi,
                    nfj,
                    *index as i32,
                    *index as i32,
                    &mut ant,
                );
                if x.isConst() && y.isConst() {
                    // if both are constant, it's just a constant conflict
                    im.sendInference(
                        &ant,
                        &self.d_false,
                        InferenceId::STRINGS_N_CONST,
                        Some(isRev),
                        Some(true),
                    );
                    return false;
                }
                // `x` and `y` have the same length. We infer that the two
                // components have to be the same.
                //
                // E.g. x ++ ... = y ++ ... ^ len(x) = len(y) ---> x = y
                let eq = x.eqNode(&y);
                im.addToExplanation(&xLenTerm, &yLenTerm, &mut lenExp);
                // set the explanation for length
                let lant = utils::mkAnd(&nm, &lenExp);
                ant.push(lant);
                im.sendInference(&ant, &eq, InferenceId::STRINGS_N_UNIFY, Some(isRev), None);
                break;
            } else if (!x.isConst() && idx == nfi.d_nf.len() - rproc_u - 1)
                || (!y.isConst() && idx == nfj.d_nf.len() - rproc_u - 1)
            {
                // We have reached the last component in one of the normal
                // forms and it is not a constant. Thus, the last component must
                // be equal to the remainder of the other normal form.
                //
                // E.g. x = y ++ y' ---> x = y ++ y'
                let mut eqn: [Node; 2] = [Node::null(), Node::null()];
                for r in 0..2 {
                    let nfkv = if r == 0 { &nfi.d_nf } else { &nfj.d_nf };
                    let mut eqnc: Vec<Node> = Vec::new();
                    for i in idx..(nfkv.len() - rproc_u) {
                        if isRev {
                            eqnc.insert(0, nfkv[i].clone());
                        } else {
                            eqnc.push(nfkv[i].clone());
                        }
                    }
                    eqn[r] = termReg.mkNConcat_vec(&eqnc, stype);
                }
                if !state.areEqual(&eqn[0], &eqn[1]) {
                    let mut antec: Vec<Node> = Vec::new();
                    NormalForm::getExplanationForPrefixEq(nfi, nfj, -1, -1, &mut antec);
                    im.sendInference(
                        &antec,
                        &eqn[0].eqNode(&eqn[1]),
                        InferenceId::STRINGS_N_ENDPOINT_EQ,
                        Some(isRev),
                        Some(true),
                    );
                } else {
                    // endpoints are equal, we have verified normal forms are
                    // equal
                    return true;
                }
                break;
            } else if x.isConst() && y.isConst() {
                // Constants in both normal forms.
                //
                // E.g. "abc" ++ ... = "ab" ++ ...
                let lenX = Word::getLength(&x);
                let lenY = Word::getLength(&y);
                let minLen = std::cmp::min(lenX, lenY);
                let isSameFix = if isRev {
                    Word::rstrncmp(&x, &y, minLen)
                } else {
                    Word::strncmp(&x, &y, minLen)
                };
                if isSameFix {
                    // The shorter constant is a prefix/suffix of the longer
                    // constant. We split the longer constant into the shared
                    // part and the remainder and continue from there.
                    //
                    // E.g. "abc" ++ x' ++ ... = "ab" ++ y' ++ ... --->
                    //      "c" ++ x' ++ ... = y' ++ ...
                    let xShorter = lenX < lenY;
                    let cl = if xShorter { &y } else { &x };
                    let ns = if xShorter { &x } else { &y };

                    let remainderStr = if isRev {
                        let newlen = std::cmp::max(lenX, lenY) - minLen;
                        Word::substr(cl, 0, Some(newlen))
                    } else {
                        Word::substr(cl, minLen, None)
                    };
                    let nfl = if xShorter { &mut *nfj } else { &mut *nfi };
                    nfl.splitConstant(*index, ns, &remainderStr);
                    *index += 1;
                    continue;
                } else {
                    // Conflict because the shorter constant is not a
                    // prefix/suffix of the other.
                    //
                    // E.g. "abc" ++ ... = "bc" ++ ... ---> conflict
                    let mut antec: Vec<Node> = Vec::new();
                    NormalForm::getExplanationForPrefixEq(
                        nfi,
                        nfj,
                        *index as i32,
                        *index as i32,
                        &mut antec,
                    );
                    im.sendInference(
                        &antec,
                        &self.d_false,
                        InferenceId::STRINGS_N_CONST,
                        Some(isRev),
                        Some(true),
                    );
                    break;
                }
            }

            // The candidate inference "info"
            let mut info = CoreInferInfo::new(InferenceId::UNKNOWN);
            info.d_index = *index;
            // for debugging
            info.d_i = nfi.d_base.clone();
            info.d_j = nfj.d_base.clone();
            info.d_rev = isRev;
            Assert!(idx < nfi.d_nf.len() - rproc_u && idx < nfj.d_nf.len() - rproc_u);
            if !state.areDisequal(&xLenTerm, &yLenTerm)
                && !state.areEqual(&xLenTerm, &yLenTerm)
                && !x.isConst()
                && !y.isConst()
            // AJR: remove the latter 2 conditions?
            {
                // We don't know whether `x` and `y` have the same length or
                // not. We split on whether they are equal or not (note that
                // splitting on equality between strings is worse since it is
                // harder to process).
                //
                // E.g. x ++ ... = y ++ ... ---> (len(x) = len(y)) v (len(x) != len(y))
                let mut lenEq = nm.mkNode(Kind::EQUAL, (&xLenTerm, &yLenTerm));
                lenEq = self.base.rewrite(&lenEq);
                info.d_infer.d_conc = nm.mkNode(Kind::OR, (&lenEq, lenEq.negate()));
                info.d_infer.setId(InferenceId::STRINGS_LEN_SPLIT);
                info.d_infer.d_pendingPhase.insert(lenEq, true);
                pinfer.push(info);
                break;
            }

            let mut lhsLoopIdx: i32 = -1;
            let mut rhsLoopIdx: i32 = -1;
            if self.detectLoop(
                nfi,
                nfj,
                *index as i32,
                &mut lhsLoopIdx,
                &mut rhsLoopIdx,
                rproc,
            ) {
                // We are dealing with a looping word equation.
                // Note we could make this code also run in the reverse
                // direction, but this is not implemented currently.
                if !isRev {
                    // add temporarily to the antecedant of iinfo.
                    NormalForm::getExplanationForPrefixEq(
                        nfi,
                        nfj,
                        -1,
                        -1,
                        &mut info.d_infer.d_premises,
                    );
                    let plr = if lhsLoopIdx != -1 {
                        self.processLoop(nfi, nfj, lhsLoopIdx, *index as i32, &mut info)
                    } else {
                        self.processLoop(nfj, nfi, rhsLoopIdx, *index as i32, &mut info)
                    };
                    if plr == ProcessLoopResult::INFERENCE {
                        pinfer.push(info);
                        break;
                    } else if plr == ProcessLoopResult::CONFLICT {
                        break;
                    }
                    Assert!(plr == ProcessLoopResult::SKIPPED);
                    // not processing an inference here, undo changes to ant
                    info.d_infer.d_premises.clear();
                }
            }

            // AJR: length entailment here?
            if x.isConst() || y.isConst() {
                // Below, we deal with the case where `x` or `y` is a constant
                // string. We refer to the non-constant component as `nc`
                // below.
                //
                // E.g. "abc" ++ ... = nc ++ ...
                Assert!(!x.isConst() || !y.isConst());
                // eikon: nfc is nfi if x is constant, nfj otherwise, and nfnc
                // the other
                let xIsConst = x.isConst();
                let nc = if xIsConst {
                    nfj.d_nf[idx].clone()
                } else {
                    nfi.d_nf[idx].clone()
                };
                Assert!(!nc.isConst(), "Other string is not constant.");
                Assert!(
                    nc.getKind() != Kind::STRING_CONCAT,
                    "Other string is not CONCAT."
                );
                // explanation for why nc is non-empty
                let expNonEmpty = state.explainNonEmpty(&nc);
                if expNonEmpty.isNull() {
                    // The non-constant side may be equal to the empty string.
                    // Split on whether it is.
                    //
                    // E.g. "abc" ++ ... = nc ++ ... ---> (nc = "") v (nc != "")
                    let mut eq = nc.eqNode(&emp);
                    eq = self.base.rewrite(&eq);
                    if eq.isConst() {
                        // If the equality rewrites to a constant, we must use
                        // the purify variable for this string to communicate
                        // that we have inferred whether it is empty.
                        let skc = termReg.getSkolemCache();
                        let p = skc.mkSkolemCached_single(&nc, SK_PURIFY, "lsym");
                        let pEq = p.eqNode(&emp);
                        // should not be constant
                        Assert!(!self.base.rewrite(&pEq).isConst());
                        // infer the purification equality, and the
                        // (dis)equality with the empty string in the direction
                        // that the rewriter inferred
                        let pEqLit = if !*eq.getConst::<bool>() {
                            pEq.negate()
                        } else {
                            pEq
                        };
                        info.d_infer.d_conc = nm.mkNode(Kind::AND, &[p.eqNode(&nc), pEqLit]);
                        info.d_infer.setId(InferenceId::STRINGS_INFER_EMP);
                    } else {
                        info.d_infer.d_conc = nm.mkNode(Kind::OR, (&eq, eq.negate()));
                        info.d_infer.setId(InferenceId::STRINGS_LEN_SPLIT_EMP);
                    }
                    pinfer.push(info);
                    break;
                }

                // At this point, we know that `nc` is non-empty, so we add
                // expNonEmpty to our explanation below. We do this after adding
                // other parts of the explanation for consistency with other
                // inferences.

                let mut ncIndex = idx + 1;
                let nextConstStr = if xIsConst {
                    nfj.collectConstantStringAt(&mut ncIndex)
                } else {
                    nfi.collectConstantStringAt(&mut ncIndex)
                };
                if !nextConstStr.isNull() {
                    // We are in the case where we have a constant after `nc`,
                    // so we split `nc`.
                    //
                    // E.g. "abc" ++ ... = nc ++ "b" ++ ... ---> nc = "a" ++ k
                    let mut cIndex = idx;
                    let mut stra = if xIsConst {
                        nfi.collectConstantStringAt(&mut cIndex)
                    } else {
                        nfj.collectConstantStringAt(&mut cIndex)
                    };
                    Assert!(!stra.isNull());
                    stra = self.base.rewrite(&stra);
                    Assert!(stra.isConst());
                    let strb = self.base.rewrite(&nextConstStr);
                    Assert!(strb.isConst());

                    // Since `nc` is non-empty, we use the non-empty overlap
                    let p = utils::getSufficientNonEmptyOverlap(&stra, &strb, isRev);

                    // If we can't split off more than a single character from
                    // the constant, we might as well do regular
                    // constant/non-constant inference (see below).
                    if p > 1 {
                        if xIsConst {
                            NormalForm::getExplanationForPrefixEq(
                                nfi,
                                nfj,
                                cIndex as i32,
                                ncIndex as i32,
                                &mut info.d_infer.d_premises,
                            );
                        } else {
                            NormalForm::getExplanationForPrefixEq(
                                nfj,
                                nfi,
                                cIndex as i32,
                                ncIndex as i32,
                                &mut info.d_infer.d_premises,
                            );
                        }
                        info.d_infer.d_premises.push(expNonEmpty);
                        // make the conclusion
                        let skc = termReg.getSkolemCache();
                        let xcv = if isRev {
                            nm.mkNode(Kind::STRING_CONCAT, (&strb, &nc))
                        } else {
                            nm.mkNode(Kind::STRING_CONCAT, (&nc, &strb))
                        };
                        let mut newSkolems: Vec<Node> = Vec::new();
                        info.d_infer.d_conc = utils::getConcatConclusion(
                            &nm,
                            &xcv,
                            &stra,
                            ProofRule::CONCAT_CPROP,
                            isRev,
                            skc,
                            &mut newSkolems,
                        );
                        Assert!(newSkolems.len() == 1);
                        info.d_infer
                            .d_skolems
                            .entry(LENGTH_SPLIT)
                            .or_default()
                            .push(newSkolems[0].clone());
                        info.d_infer.setId(InferenceId::STRINGS_SSPLIT_CST_PROP);
                        info.d_infer.d_idRev = isRev;
                        pinfer.push(info);
                        break;
                    }
                }

                // Since none of the other inferences apply, we just infer that
                // `nc` has to start with the first character of the constant.
                //
                // E.g. "abc" ++ ... = nc ++ ... ---> nc = "a" ++ k
                let skc = termReg.getSkolemCache();
                let mut newSkolems: Vec<Node> = Vec::new();
                let nfcvIndex = if xIsConst {
                    nfi.d_nf[idx].clone()
                } else {
                    nfj.d_nf[idx].clone()
                };
                info.d_infer.d_conc = utils::getConcatConclusion(
                    &nm,
                    &nc,
                    &nfcvIndex,
                    ProofRule::CONCAT_CSPLIT,
                    isRev,
                    skc,
                    &mut newSkolems,
                );
                NormalForm::getExplanationForPrefixEq(
                    nfi,
                    nfj,
                    *index as i32,
                    *index as i32,
                    &mut info.d_infer.d_premises,
                );
                info.d_infer.d_premises.push(expNonEmpty);
                Assert!(newSkolems.len() == 1);
                info.d_infer
                    .d_skolems
                    .entry(LENGTH_SPLIT)
                    .or_default()
                    .push(newSkolems[0].clone());
                info.d_infer.setId(InferenceId::STRINGS_SSPLIT_CST);
                info.d_infer.d_idRev = isRev;
                pinfer.push(info);
                break;
            }

            // Below, we deal with the case where `x` and `y` are two
            // non-constant terms of different lengths. In this case, we have
            // to split on which term is a prefix/suffix of the other.
            //
            // E.g. x ++ ... = y ++ ... ---> (x = y ++ k) v (y = x ++ k)
            Assert!(state.areDisequal(&xLenTerm, &yLenTerm));
            Assert!(!x.isConst());
            Assert!(!y.isConst());

            let mut lentTestSuccess: i32 = -1;
            let mut lenConstraint = Node::null();
            if self.base.options().borrow().strings().stringCheckEntailLen {
                // If length entailment checks are enabled, we can save the
                // case split by inferring that `x` has to be longer than `y` or
                // vice-versa.
                for e in 0..2 {
                    let t = if e == 0 { &x } else { &y };
                    // do not infer constants are larger than variables
                    if !t.isConst() {
                        let lt1 = if e == 0 { &xLenTerm } else { &yLenTerm };
                        let lt2 = if e == 0 { &yLenTerm } else { &xLenTerm };
                        let entLit = self.base.rewrite(&nm.mkNode(Kind::GT, (lt1, lt2)));
                        let et = state.entailmentCheck(TheoryOfMode::THEORY_OF_TYPE_BASED, &entLit);
                        if et.0 {
                            lentTestSuccess = e;
                            lenConstraint = entLit;
                            // Its not explained by the equality engine of this
                            // class, so its marked as not being explained. The
                            // length constraint is additionally being saved
                            // and added to the length constraint vector lcVec
                            // below, which is added to iinfo.d_ant below.
                            // Length constraints are being added as the last
                            // antecedant for the sake of proof reconstruction,
                            // which expect length constraints to come last.
                            info.d_infer.d_noExplain.push(lenConstraint.clone());
                            break;
                        }
                    }
                }
            }
            // lcVec stores the length constraint portion of the antecedant.
            let mut lcVec: Vec<Node> = Vec::new();
            if lenConstraint.isNull() {
                // will do split on length
                lenConstraint = nm.mkNode(Kind::EQUAL, (&xLenTerm, &yLenTerm)).negate();
                lcVec.push(lenConstraint.clone());
            } else {
                utils::flattenOp(Kind::AND, &lenConstraint, &mut lcVec);
            }

            NormalForm::getExplanationForPrefixEq(
                nfi,
                nfj,
                *index as i32,
                *index as i32,
                &mut info.d_infer.d_premises,
            );
            // Add premises for x != "" ^ y != ""
            for xory in 0..2 {
                let t = if xory == 0 { &x } else { &y };
                let mut tnz = state.explainNonEmpty(t);
                if !tnz.isNull() {
                    lcVec.push(tnz);
                } else {
                    tnz = x.eqNode(&emp).negate();
                    lcVec.push(tnz.clone());
                    info.d_infer.d_noExplain.push(tnz);
                }
            }
            let skc = termReg.getSkolemCache();
            let mut newSkolems: Vec<Node> = Vec::new();
            // make the conclusion
            if lentTestSuccess == -1 {
                info.d_infer.setId(InferenceId::STRINGS_SSPLIT_VAR);
                info.d_infer.d_conc = utils::getConcatConclusion(
                    &nm,
                    &x,
                    &y,
                    ProofRule::CONCAT_SPLIT,
                    isRev,
                    skc,
                    &mut newSkolems,
                );
            } else if lentTestSuccess == 0 {
                info.d_infer.setId(InferenceId::STRINGS_SSPLIT_VAR_PROP);
                info.d_infer.d_conc = utils::getConcatConclusion(
                    &nm,
                    &x,
                    &y,
                    ProofRule::CONCAT_LPROP,
                    isRev,
                    skc,
                    &mut newSkolems,
                );
            } else {
                Assert!(lentTestSuccess == 1);
                info.d_infer.setId(InferenceId::STRINGS_SSPLIT_VAR_PROP);
                info.d_infer.d_conc = utils::getConcatConclusion(
                    &nm,
                    &y,
                    &x,
                    ProofRule::CONCAT_LPROP,
                    isRev,
                    skc,
                    &mut newSkolems,
                );
            }
            // add the length constraint(s) as the last antecedant
            let lc = utils::mkAnd(&nm, &lcVec);
            info.d_infer.d_premises.push(lc);
            info.d_infer.d_idRev = isRev;
            pinfer.push(info);
            break;
        }
        false
    }

    //--------------------------for checkNormalFormsEq with loops
    #[allow(clippy::needless_range_loop)]
    fn detectLoop(
        &self,
        nfi: &NormalForm,
        nfj: &NormalForm,
        index: i32,
        loop_in_i: &mut i32,
        loop_in_j: &mut i32,
        rproc: u32,
    ) -> bool {
        let mut has_loop: [i32; 2] = [-1, -1];
        for r in 0..2 {
            let nf = if r == 0 { nfi } else { nfj };
            let nfo = if r == 0 { nfj } else { nfi };
            let nfv = &nf.d_nf;
            let nfov = &nfo.d_nf;
            let idx = index as usize;
            if nfov[idx].isConst() {
                continue;
            }
            let lpEnd = nfv.len() - rproc as usize;
            for lp in (idx + 1)..lpEnd {
                if nfv[lp] == nfov[idx] {
                    has_loop[r] = lp as i32;
                    break;
                }
            }
        }
        if has_loop[0] != -1 || has_loop[1] != -1 {
            *loop_in_i = has_loop[0];
            *loop_in_j = has_loop[1];
            true
        } else {
            false
        }
    }

    // xs(zy)=t(yz)xr
    fn processLoop(
        &self,
        nfi: &NormalForm,
        nfj: &NormalForm,
        loop_index: i32,
        index: i32,
        info: &mut CoreInferInfo,
    ) -> ProcessLoopResult {
        let nm = self.base.nodeManager();
        let state = self.state();
        let im = self.im();
        let termReg = self.termReg();
        let mut conc = Node::null();
        let veci = &nfi.d_nf;
        let vecoi = &nfj.d_nf;
        let loop_index = loop_index as usize;
        let index = index as usize;

        let stype = veci[loop_index].getType(None);

        let stringProcessLoopMode = self.base.options().borrow().strings().stringProcessLoopMode;
        if stringProcessLoopMode == ProcessLoopMode::ABORT {
            throw!(LogicException::new("Looping word equation encountered."));
        } else if stringProcessLoopMode == ProcessLoopMode::NONE || stype.isSequence() {
            // note we cannot convert looping word equations into regular
            // expressions if we are handling sequences, since there is no
            // analog for regular expressions over sequences currently
            self.d_modelUnsoundId.set(IncompleteId::STRINGS_LOOP_SKIP);
            return ProcessLoopResult::SKIPPED;
        }

        let vec_t: Vec<Node> = veci[index..loop_index].to_vec();
        let t_yz = termReg.mkNConcat_vec(&vec_t, &stype);
        let vec_s: Vec<Node> = vecoi[index + 1..].to_vec();
        let mut s_zy = termReg.mkNConcat_vec(&vec_s, &stype);
        let mut vec_r: Vec<Node> = veci[loop_index + 1..].to_vec();
        let mut r = termReg.mkNConcat_vec(&vec_r, &stype);

        let emp = Word::mkEmptyWord(&stype);

        if s_zy.isConst() && r.isConst() && r != emp {
            let mut c: i32 = 0;
            let mut flag = true;
            let tailcmp = s_zy
                .getConst::<String>()
                .tailcmp(&r.getConst::<String>(), &mut c);
            if tailcmp && c >= 0 {
                s_zy = Word::substr(&s_zy, 0, Some(c as usize));
                r = emp.clone();
                vec_r.clear();
                flag = false;
            }
            if flag {
                im.sendInference(
                    &info.d_infer.d_premises,
                    &conc,
                    InferenceId::STRINGS_FLOOP_CONFLICT,
                    Some(false),
                    Some(true),
                );
                return ProcessLoopResult::CONFLICT;
            }
        }

        for i in 0..2 {
            let t = if i == 0 {
                veci[loop_index].clone()
            } else {
                t_yz.clone()
            };
            let split_eq = t.eqNode(&emp);
            let split_eqr = self.base.rewrite(&split_eq);
            // the equality could rewrite to false
            if !split_eqr.isConst() {
                let expNonEmpty = state.explainNonEmpty(&t);
                if expNonEmpty.isNull() {
                    // no antecedants necessary
                    info.d_infer.d_premises.clear();
                    // try to make t equal to empty to avoid loop
                    info.d_infer.d_conc = nm.mkNode(Kind::OR, (&split_eq, split_eq.negate()));
                    info.d_infer.setId(InferenceId::STRINGS_LEN_SPLIT_EMP);
                    return ProcessLoopResult::INFERENCE;
                } else {
                    info.d_infer.d_premises.push(expNonEmpty);
                }
            } else {
                Assert!(!*split_eqr.getConst::<bool>());
            }
        }

        let str_in_re;
        if s_zy == t_yz && r == emp && s_zy.isConst() && s_zy.getConst::<String>().isRepeated() {
            let rep_c = Word::substr(&s_zy, 0, Some(1));
            // special case
            str_in_re = nm.mkNode(
                Kind::STRING_IN_REGEXP,
                (
                    &vecoi[index],
                    nm.mkNode(Kind::REGEXP_STAR, nm.mkNode(Kind::STRING_TO_REGEXP, &rep_c)),
                ),
            );
            conc = str_in_re;
        } else if t_yz.isConst() {
            let size = Word::getLength(&t_yz);
            let mut vconc: Vec<Node> = Vec::new();
            for len in 1..=size {
                let y = Word::substr(&t_yz, 0, Some(len));
                let z = Word::substr(&t_yz, len, Some(size - len));
                let mut restr = s_zy.clone();
                let mut cc = if r != emp {
                    let mut v2: Vec<Node> = vec_r.clone();
                    v2.insert(0, y.clone());
                    v2.insert(0, z.clone());
                    restr = termReg.mkNConcat(&z, &y);
                    self.base
                        .rewrite(&s_zy.eqNode(&termReg.mkNConcat_vec(&v2, &stype)))
                } else {
                    self.base.rewrite(&s_zy.eqNode(&termReg.mkNConcat(&z, &y)))
                };
                if cc == self.d_false {
                    continue;
                }
                let conc2 = nm.mkNode(
                    Kind::STRING_IN_REGEXP,
                    (
                        &vecoi[index],
                        nm.mkNode(
                            Kind::REGEXP_CONCAT,
                            &[
                                nm.mkNode(Kind::STRING_TO_REGEXP, &y),
                                nm.mkNode(
                                    Kind::REGEXP_STAR,
                                    nm.mkNode(Kind::STRING_TO_REGEXP, &restr),
                                ),
                            ],
                        ),
                    ),
                );
                cc = if cc == self.d_true {
                    conc2
                } else {
                    nm.mkNode(Kind::AND, (&cc, &conc2))
                };
                vconc.push(cc);
            }
            conc = if vconc.is_empty() {
                Node::null()
            } else if vconc.len() == 1 {
                vconc[0].clone()
            } else {
                nm.mkNode(Kind::OR, &vconc)
            };
        } else {
            if stringProcessLoopMode == ProcessLoopMode::SIMPLE_ABORT {
                throw!(LogicException::new(
                    "Normal looping word equation encountered."
                ));
            } else if stringProcessLoopMode == ProcessLoopMode::SIMPLE {
                self.d_modelUnsoundId.set(IncompleteId::STRINGS_LOOP_SKIP);
                return ProcessLoopResult::SKIPPED;
            }

            // right
            let skc = termReg.getSkolemCache();
            let sk_w = skc.mkSkolem("w_loop");
            let sk_y = skc.mkSkolem("y_loop");
            info.d_infer
                .d_skolems
                .entry(LENGTH_GEQ_ONE)
                .or_default()
                .push(sk_y.clone());
            let sk_z = skc.mkSkolem("z_loop");
            // t1 * ... * tn = y * z
            let conc1 = t_yz.eqNode(&termReg.mkNConcat(&sk_y, &sk_z));
            // s1 * ... * sk = z * y * r
            vec_r.insert(0, sk_y.clone());
            vec_r.insert(0, sk_z.clone());
            let conc2 = s_zy.eqNode(&termReg.mkNConcat_vec(&vec_r, &stype));
            let conc3 = vecoi[index].eqNode(&termReg.mkNConcat(&sk_y, &sk_w));
            let restr = if r == emp {
                s_zy.clone()
            } else {
                termReg.mkNConcat(&sk_z, &sk_y)
            };
            str_in_re = nm.mkNode(
                Kind::STRING_IN_REGEXP,
                (
                    &sk_w,
                    nm.mkNode(Kind::REGEXP_STAR, nm.mkNode(Kind::STRING_TO_REGEXP, &restr)),
                ),
            );

            let vec_conc = [conc1, conc2, conc3, str_in_re];
            conc = nm.mkNode(Kind::AND, &vec_conc);
        } // normal case

        // we will be done
        info.d_infer.d_conc = conc;
        info.d_infer.setId(InferenceId::STRINGS_FLOOP);
        info.d_infer.d_nfPair[0] = nfi.d_base.clone();
        info.d_infer.d_nfPair[1] = nfj.d_base.clone();
        ProcessLoopResult::INFERENCE
    }
    //--------------------------end for checkNormalFormsEq with loops

    //--------------------------for checkNormalFormsDeq

    /// Given a pair of disequal strings with the same length, checks whether
    /// the disequality holds. This may result in inferences or conflicts.
    ///
    /// @param n1 The first string in the disequality
    /// @param n2 The second string in the disequality
    fn processDeq(&self, ni: &Node, nj: &Node) {
        let nm = self.base.nodeManager();
        let state = self.state();
        let im = self.im();
        let termReg = self.termReg();
        let bsolver = self.bsolver();
        // eikon: the normal forms of ni and nj, of which only d_nf is read here
        let nfni_nf = self.getNormalForm(ni).d_nf.clone();
        let nfnj_nf = self.getNormalForm(nj).d_nf.clone();

        if nfni_nf.len() <= 1 && nfnj_nf.len() <= 1 {
            // If normal forms have size <=1, then we are comparing either:
            // (1) variable to variable,
            // (2) variable to constant-like (empty, constant string/seq or
            //     SEQ_UNIT),
            // (3) SEQ_UNIT to constant-like.
            // We only have to process (3) here, since disequalities of the
            // form of (1) and (2) are satisfied by construction.
            for i in 0..2 {
                let nfc = if i == 0 { &nfni_nf } else { &nfnj_nf };
                if nfc.is_empty() {
                    // may need to look at the other side
                    continue;
                }
                let u = nfc[0].clone();
                if u.getKind() != Kind::SEQ_UNIT && u.getKind() != Kind::STRING_UNIT {
                    continue;
                }
                // if the other side is constant like
                let nfo = if i == 0 { &nfnj_nf } else { &nfni_nf };
                if nfo.is_empty() || !utils::isConstantLike(&nfo[0]) {
                    break;
                }
                // v is the other side (a possibly constant seq.unit term)
                let v = nfo[0].clone();
                let vc = if v.isConst() {
                    // get the list of characters (strings of length 1)
                    let vchars = Word::getChars(&v);
                    if vchars.len() != 1 {
                        // constant of size != 1, disequality is satisfied
                        break;
                    }
                    // get the element of the character
                    Word::getNth(&vchars[0], 0)
                } else {
                    Assert!(v.getKind() == Kind::SEQ_UNIT || v.getKind() == Kind::STRING_UNIT);
                    Node::from(&v[0])
                };
                AssertEqual!(u[0].getType(None), vc.getType(None));
                // if already disequal, we are done
                if state.areDisequal(&u[0], &vc) {
                    break;
                }
                // seq.unit(x) != seq.unit(y) => x != y
                // Notice this is a special case, since the code below would
                // justify this disequality by reasoning that a component is
                // disequal. However, the disequality components are the entire
                // disequality.
                let deq = u.eqNode(&v).notNode();
                let premises = [deq];
                AssertEqual!(u[0].getType(None), vc.getType(None));
                let conc = u[0].eqNode(&vc).notNode();
                im.sendInference(
                    &premises,
                    &conc,
                    InferenceId::STRINGS_UNIT_INJ_DEQ,
                    Some(false),
                    Some(true),
                );
                return;
            }
            return;
        }

        let mut nfi = nfni_nf.clone();
        let mut nfj = nfnj_nf.clone();

        // See if one side is constant, if so, the disequality ni != nj is
        // satisfied if it cannot contain the other side.
        //
        // E.g. "abc" != x ++ "d" ++ y
        for i in 0..2 {
            let c = bsolver.getConstantEqc(if i == 0 { ni } else { nj });
            if !c.isNull() {
                let mut findex: i32 = 0;
                let mut lindex: i32 = 0;
                if !StringsEntail::canConstantContainList(
                    &c,
                    if i == 0 { &nfj } else { &nfi },
                    &mut findex,
                    &mut lindex,
                ) {
                    return;
                }
            }
        }

        if self.processReverseDeq(&mut nfi, &mut nfj, ni, nj) {
            return;
        }

        nfi = nfni_nf;
        nfj = nfnj_nf;

        let mut index: usize = 0;
        while index < nfi.len() || index < nfj.len() {
            if self.processSimpleDeq(&mut nfi, &mut nfj, ni, nj, &mut index, false) {
                return;
            }

            // We have inferred that the normal forms up to position `index`
            // are equivalent. Below, we refer to the components at the current
            // position of the normal form as `x` and `y`.
            //
            // E.g. x ++ ... = y ++ ...
            Assert!(index < nfi.len() && index < nfj.len());
            let x = nfi[index].clone();
            let y = nfj[index].clone();
            if state.areEqual(&x, &y) {
                // The normal forms have an equivalent term at `index` in the
                // current context. We move to the next `index`.
                //
                // E.g. x ++ x' ++ ... != z ++ y' ++ ... ^ x = z
                index += 1;
                continue;
            }

            Assert!(!x.isConst() || !y.isConst());
            let mut lenExp: Vec<Node> = Vec::new();
            let xLenTerm = state.getLength(&x, &mut lenExp, None);
            let yLenTerm = state.getLength(&y, &mut lenExp, None);
            if state.areDisequal(&xLenTerm, &yLenTerm) {
                // Below, we deal with the cases where the components at the
                // current index are of different lengths in the current
                // context.
                //
                // E.g. x ++ x' ++ ... != y ++ y' ++ ... ^ len(x) != len(y)
                if x.isConst() || y.isConst() {
                    let ck = if x.isConst() { &x } else { &y };
                    let nck = if x.isConst() { &y } else { &x };
                    let nckLenTerm = if x.isConst() { &yLenTerm } else { &xLenTerm };
                    let expNonEmpty = state.explainNonEmpty(nck);
                    if expNonEmpty.isNull() {
                        // Either `x` or `y` is a constant and the other may be
                        // equal to the empty string in the current context. We
                        // split on whether it actually is empty in that case.
                        //
                        // E.g. x ++ x' ++ ... != "abc" ++ y' ++ ... ^ len(x) != len(y) --->
                        //      x = "" v x != ""
                        let emp = Word::mkEmptyWord(&nck.getType(None));
                        im.sendSplit(nck, &emp, InferenceId::STRINGS_DEQ_DISL_EMP_SPLIT, None);
                        return;
                    }

                    let firstChar = if Word::getLength(ck) == 1 {
                        ck.clone()
                    } else {
                        Word::prefix(ck, 1)
                    };
                    if state.areEqual(nckLenTerm, &self.d_one) {
                        if state.areDisequal(&firstChar, nck) {
                            // Either `x` or `y` is a constant and the other is
                            // a string of length one. If the non-constant is
                            // disequal to the first character of the constant
                            // in the current context, we satisfy the
                            // disequality and there is nothing else to do.
                            //
                            // E.g. "d" ++ x' ++ ... != "abc" ++ y' ++ ... ^ len(x) = 1
                            return;
                        } else if !state.areEqual(&firstChar, nck) {
                            // Either `x` or `y` is a constant and the other is
                            // a string of length one. If we do not know whether
                            // the non-constant is equal or disequal to the
                            // first character in the constant, we split on
                            // whether it is.
                            //
                            // E.g. x ++ x' ++ ... != "abc" ++ y' ++ ... ^ len(x) = 1 --->
                            //      x = "a" v x != "a"
                            if im.sendSplit(
                                &firstChar,
                                nck,
                                InferenceId::STRINGS_DEQ_DISL_FIRST_CHAR_EQ_SPLIT,
                                Some(false),
                            ) {
                                return;
                            }
                        }
                    } else {
                        // Either `x` or `y` is a constant and it is not know
                        // whether the non-empty non-constant is of length one.
                        // We split the non-constant into a string of length
                        // one and the remainder.
                        //
                        // len(x)>=1 => x = k1 ++ k2 ^ len(k1) = 1
                        let skc = termReg.getSkolemCache();
                        let mut newSkolems: Vec<Node> = Vec::new();
                        let conc = utils::getDecomposeConclusion(
                            &nm,
                            nck,
                            &self.d_one,
                            false,
                            skc,
                            &mut newSkolems,
                        );
                        Assert!(newSkolems.len() == 2);
                        let antecLen = [nm.mkNode(Kind::GEQ, (nckLenTerm, &self.d_one))];
                        im.sendInference_noExplain(
                            &antecLen,
                            &antecLen,
                            &conc,
                            InferenceId::STRINGS_DEQ_DISL_FIRST_CHAR_STRING_SPLIT,
                            Some(false),
                            Some(true),
                        );
                        return;
                    }
                } else {
                    // `x` and `y` have different lengths in the current context
                    // and they are both non-constants. We split them into
                    // parts that have the same lengths.
                    //
                    // len(x) > len(y) => x = k1 ++ k2 ^ len(k1) = len(y)
                    // len(y) > len(x) => y = k3 ++ k4 ^ len(k3) = len(x)
                    let skc = termReg.getSkolemCache();

                    for r in 0..2 {
                        let ux = if r == 0 { &x } else { &y };
                        let uy = if r == 0 { &y } else { &x };
                        let uxLen = nm.mkNode(Kind::STRING_LENGTH, ux);
                        let uyLen = nm.mkNode(Kind::STRING_LENGTH, uy);
                        // We always add the length constraint in the
                        // conclusion here because the skolem needs to have
                        // length `uyLen`. If we only assert that the skolem's
                        // length is greater or equal to one, we can end up in
                        // a loop:
                        //
                        // 1. Split: x = k1 ++ k2 ^ len(k1) >= 1
                        // 2. Assume: k2 = ""
                        // 3. Deduce: x = k1
                        //
                        // After step 3, `k1` is marked congruent because `x`
                        // is the older variable. So we get `x` in the normal
                        // form again.
                        let mut newSkolems: Vec<Node> = Vec::new();
                        let conc = utils::getDecomposeConclusion(
                            &nm,
                            ux,
                            &uyLen,
                            false,
                            skc,
                            &mut newSkolems,
                        );
                        Assert!(newSkolems.len() == 2);
                        let lenConstraint = nm.mkNode(Kind::GEQ, (&uxLen, &uyLen));
                        let lenConstraintr = self.base.rewrite(&lenConstraint);
                        // If the length constraint rewrites to false, don't
                        // bother sending the lemma. If it rewrites to true,
                        // then we include it as a (trivial) antecedant for the
                        // sake of consistency (for proofs). It will be removed
                        // when the lemma is rewritten.
                        if lenConstraintr.isConst() && !*lenConstraintr.getConst::<bool>() {
                            continue;
                        }
                        let antecLen = [lenConstraint];
                        im.sendInference_noExplain(
                            &antecLen,
                            &antecLen,
                            &conc,
                            InferenceId::STRINGS_DEQ_DISL_STRINGS_SPLIT,
                            Some(false),
                            Some(true),
                        );
                    }

                    return;
                }
            } else if state.areEqual(&xLenTerm, &yLenTerm) {
                // `x` and `y` have the same length in the current context. We
                // split on whether they are actually equal.
                //
                // E.g. x ++ x' ++ ... != y ++ y' ++ ... ^ len(x) = len(y) --->
                //      x = y v x != y
                Assert!(!state.areDisequal(&x, &y));
                if im.sendSplit(&x, &y, InferenceId::STRINGS_DEQ_STRINGS_EQ, Some(false)) {
                    return;
                }
            } else {
                // It is not known whether `x` and `y` have the same length in
                // the current context. We split on whether they do.
                //
                // E.g. x ++ x' ++ ... != y ++ y' ++ ... --->
                //      len(x) = len(y) v len(x) != len(y)
                if im.sendSplit(&xLenTerm, &yLenTerm, InferenceId::STRINGS_DEQ_LENS_EQ, None) {
                    return;
                }
            }
        }
        Unreachable!();
    }

    /// Given a pair of disequal strings with the same length and their normal
    /// forms, checks whether the disequality holds. This may result in
    /// inferences.
    ///
    /// @param nfi The normal form for the first string in the disequality
    /// @param nfj The normal form for the second string in the disequality
    /// @param ni The first string in the disequality
    /// @param nj The second string in the disequality
    /// @return true if the disequality is satisfied, false otherwise
    fn processReverseDeq(
        &self,
        nfi: &mut Vec<Node>,
        nfj: &mut Vec<Node>,
        ni: &Node,
        nj: &Node,
    ) -> bool {
        // reverse normal form of i, j
        nfi.reverse();
        nfj.reverse();

        let mut index: usize = 0;
        let ret = self.processSimpleDeq(nfi, nfj, ni, nj, &mut index, true);

        // reverse normal form of i, j
        nfi.reverse();
        nfj.reverse();

        ret
    }

    /// Given a pair of disequal strings with the same length and their normal
    /// forms, performs some simple checks whether the disequality holds. The
    /// check is done starting from a given index and can either be performed
    /// on reversed normal forms or the original normal forms. If the function
    /// cannot show that a disequality holds, it updates the index to point to
    /// the first element in the normal forms for which the relationship is
    /// unclear.
    ///
    /// @param nfi The normal form for the first string in the disequality
    /// @param nfj The normal form for the second string in the disequality
    /// @param ni The first string in the disequality
    /// @param nj The second string in the disequality
    /// @param index The index to start at. If this function returns false,
    ///              the index points to the first index in the normal forms
    ///              for which it is not known whether they are equal or
    ///              disequal
    /// @param isRev This should be true if the normal forms are reversed,
    ///              false otherwise
    /// @return true if the disequality is satisfied, false otherwise
    #[allow(clippy::needless_range_loop)]
    fn processSimpleDeq(
        &self,
        nfi: &mut Vec<Node>,
        nfj: &mut Vec<Node>,
        ni: &Node,
        nj: &Node,
        index: &mut usize,
        isRev: bool,
    ) -> bool {
        let state = self.state();
        let im = self.im();
        let stype = ni.getType(None);
        let emp = Word::mkEmptyWord(&stype);

        // eikon: the base and explanation of the normal forms of ni and nj,
        // which is what is read of them here
        let (nfni_base, nfni_exp) = {
            let nfni = self.getNormalForm(ni);
            (nfni.d_base.clone(), nfni.d_exp.clone())
        };
        let (nfnj_base, nfnj_exp) = {
            let nfnj = self.getNormalForm(nj);
            (nfnj.d_base.clone(), nfnj.d_exp.clone())
        };
        while *index < nfi.len() || *index < nfj.len() {
            if *index >= nfi.len() || *index >= nfj.len() {
                // We have reached the end of one of the normal forms. Note that
                // this function only deals with two normal forms that have the
                // same length, so the remainder of the longer normal form needs
                // to be empty. This will lead to a conflict.
                //
                // E.g. px ++ x ++ ... != py ^
                //        len(px ++ x ++ ...) = len(py) --->
                //      x = "" ^ ...
                // the antecedant
                let mut ant: Vec<Node> = Vec::new();
                // Get the length explanation, where we do not minimize the
                // explanation. Minimizing the explanation here may return a
                // pair of length terms that are not equal in the current
                // context, which can lead to duplicate lemmas below.
                let niLenTerm = state.getLengthExp(ni, &mut ant, &nfni_base, Some(false));
                let njLenTerm = state.getLengthExp(nj, &mut ant, &nfnj_base, Some(false));
                // length is not guaranteed to hold
                let leq = niLenTerm.eqNode(&njLenTerm);
                ant.push(leq);
                ant.extend(nfni_exp.iter().cloned());
                ant.extend(nfnj_exp.iter().cloned());
                let mut cc: Vec<Node> = Vec::new();
                let nfk = if *index >= nfi.len() { &*nfj } else { &*nfi };
                for k in *index..nfk.len() {
                    cc.push(nfk[k].eqNode(&emp));
                }
                let conc = self.base.nodeManager().mkAnd(&cc);
                Assert!(
                    state.areEqual(&niLenTerm, &njLenTerm),
                    "Lengths not equal {} {}",
                    niLenTerm.toString(),
                    njLenTerm.toString()
                );
                im.sendInference_noExplain(
                    &ant,
                    &[],
                    &conc,
                    InferenceId::STRINGS_DEQ_NORM_EMP,
                    Some(isRev),
                    Some(true),
                );
                return true;
            }

            // We have inferred that the normal forms up to position `index`
            // are equivalent. Below, we refer to the components at the current
            // position of the normal form as `x` and `y`.
            //
            // E.g. x ++ ... = y ++ ...
            let x = nfi[*index].clone();
            let y = nfj[*index].clone();
            if state.areEqual(&x, &y) {
                // The normal forms have an equivalent term at `index` in the
                // current context. We move to the next `index`.
                //
                // E.g. x ++ x' ++ ... != z ++ y' ++ ... ^ x = z
                *index += 1;
                continue;
            }

            if !x.isConst() || !y.isConst() {
                let mut lenExp: Vec<Node> = Vec::new();
                let xLenTerm = state.getLength(&x, &mut lenExp, None);
                let yLenTerm = state.getLength(&y, &mut lenExp, None);
                if state.areEqual(&xLenTerm, &yLenTerm) && state.areDisequal(&x, &y) {
                    // Either `x` or `y` is non-constant, the lengths are equal,
                    // and `x` and `y` are disequal in the current context. The
                    // disequality is satisfied and there is nothing else to
                    // do.
                    //
                    // E.g. x ++ x' ++ ... != y ++ y' ++ ... ^ len(x) = len(y) ^ x != y
                    return true;
                }
                // Either `x` or `y` is non-constant but it is not known
                // whether they have the same length or are disequal. We bail
                // out.
                //
                // E.g. x ++ x' ++ ... != y ++ y' ++ ...
                return false;
            }

            // Below, we deal with the cases where both `x` and `y` are
            // constant.
            Assert!(x.isConst() && y.isConst());
            let xLen = Word::getLength(&x);
            let yLen = Word::getLength(&y);
            let shortLen = std::cmp::min(xLen, yLen);
            let isSameFix = if isRev {
                Word::rstrncmp(&x, &y, shortLen)
            } else {
                Word::strncmp(&x, &y, shortLen)
            };
            if !isSameFix {
                // `x` and `y` are constants but do not share a prefix/suffix,
                // thus satisfying the disequality. There is nothing else to
                // do.
                //
                // E.g. "abc" ++ x' ++ ... != "d" ++ y' ++ ...
                return true;
            }

            // `x` and `y` are constants and share a prefix/suffix. We move the
            // common prefix/suffix to a separate component in the normal form.
            //
            // E.g. "abc" ++ x' ++ ... != "ab" ++ y' ++ ... --->
            //      "ab" ++ "c" ++ x' ++ ... != "ab" ++ y' ++ ...
            let nl = if xLen < yLen { &y } else { &x };
            let remainderStr = if isRev {
                Word::substr(nl, 0, Some(Word::getLength(nl) - shortLen))
            } else {
                Word::substr(nl, shortLen, None)
            };
            if xLen < yLen {
                nfj.insert(*index + 1, remainderStr);
                nfj[*index] = nfi[*index].clone();
            } else {
                nfi.insert(*index + 1, remainderStr);
                nfi[*index] = nfj[*index].clone();
            }

            *index += 1;
        }
        false
    }

    /// Process disequality by extensionality. If necessary, this may result
    /// in inferences that follow from this disequality of the form:
    ///   (not (= n1 n2)) => (not (= k1 k2))
    /// where k1, k2 are either strings of length one or elements of a
    /// sequence.
    ///
    /// @param n1 The first string in the disequality
    /// @param n2 The second string in the disequality
    fn processDeqExtensionality(&self, n1: &Node, n2: &Node) {
        // hash based on equality
        let eq = if n1 < n2 {
            n1.eqNode(n2)
        } else {
            n2.eqNode(n1)
        };
        if self.d_extDeq.contains(&eq) {
            // already processed
            return;
        }
        self.d_extDeq.insert(&eq);

        let nm = self.base.nodeManager();
        let termReg = self.termReg();
        let sc = termReg.getSkolemCache();
        let conc =
            utils::getExtensionalityConclusion(&nm, &Node::from(&eq[0]), &Node::from(&eq[1]), sc);
        let deq = eq.negate();

        // A != B => ( seq.len(A) != seq.len(B) or
        //             ( seq.nth(A, d) != seq.nth(B, d) ^ 0 <= d < seq.len(A) ) )
        // Note that we take A != B verbatim, and do not explain it.
        self.im().sendInference_noExplain(
            std::slice::from_ref(&deq),
            std::slice::from_ref(&deq),
            &conc,
            InferenceId::STRINGS_DEQ_EXTENSIONALITY,
            Some(false),
            Some(true),
        );
    }
    //--------------------------end for checkNormalFormsDeq

    /// Add that (n1,n2) is a normal form pair in the current context.
    fn addNormalFormPair(&self, n1: &Node, n2: &Node) {
        if n1 > n2 {
            self.addNormalFormPair(n2, n1);
            return;
        }
        if !self.isNormalFormPair(n1, n2) {
            let mut index: i32 = 0;
            if let Some(it) = self.d_nfPairs.find(n1) {
                index = *it.get();
            }
            self.d_nfPairs.index(n1).set(&(index + 1));
            {
                let mut d_nf_pairs_data = self.d_nf_pairs_data.borrow_mut();
                let data = d_nf_pairs_data.entry(n1.clone()).or_default();
                if (index as usize) < data.len() {
                    data[index as usize] = n2.clone();
                } else {
                    data.push(n2.clone());
                }
            }
            Assert!(self.isNormalFormPair(n1, n2));
        }
    }

    /// Is (n1,n2) a normal form pair in the current context?
    fn isNormalFormPair(&self, n1: &Node, n2: &Node) -> bool {
        if n1 > n2 {
            return self.isNormalFormPair(n2, n1);
        }
        if let Some(it) = self.d_nfPairs.find(n1) {
            let d_nf_pairs_data = self.d_nf_pairs_data.borrow();
            Assert!(d_nf_pairs_data.contains_key(n1));
            let count = *it.get();
            if let Some(data) = d_nf_pairs_data.get(n1) {
                for i in 0..count {
                    Assert!((i as usize) < data.len());
                    if data[i as usize] == *n2 {
                        return true;
                    }
                }
            }
        }
        false
    }

    /// check normal forms disequalities
    ///
    /// This inference schema can be seen as the converse of the above schema.
    /// In particular, it ensures that each pair of distinct equivalence classes
    /// e1 and e2 have distinct normal forms.
    ///
    /// This method considers all pairs of distinct equivalence classes (e1,e2)
    /// such that len(x1)==len(x2) is asserted for some x1 in e1 and x2 in e2.
    /// It then traverses the normal forms of x1 and x2, say they are
    /// [r1, ..., rn] and [s1, ..., sm]. For the minimial i such that ri!=si,
    /// if ri and si are disequal and have the same length, then x1 and x2 have
    /// distinct normal forms. Otherwise, we may add splitting lemmas on the
    /// length of ri and si, or split on an equality between ri and si.
    ///
    /// If this inference schema returns no facts, lemmas, or conflicts, then
    /// all disequalities between string terms are satisfied by all models
    /// that are extensions of the current assignment.
    pub fn checkNormalFormsDeq(&self) {
        let state = self.state();
        let im = self.im();
        let ee = state.getEqualityEngine().expect("an equality engine");
        let mut processed: BTreeMap<Node, BTreeMap<Node, bool>> = BTreeMap::new();

        let deqs = state.getDisequalityList();

        self.d_rlvDeq.borrow_mut().clear();
        // for each pair of disequal strings, must determine whether their
        // lengths are equal or disequal
        let mut d = 0;
        while d < deqs.size() {
            let eq = deqs.index(d).clone();
            d += 1;
            let mut n: [Node; 2] = [Node::null(), Node::null()];
            for i in 0..2 {
                n[i] = Node::from(&ee.getRepresentative(&eq[i]));
            }
            let pn = processed.entry(n[0].clone()).or_default();
            if !pn.contains_key(&n[1]) {
                pn.insert(n[1].clone(), true);
                let mut lt: [Node; 2] = [Node::null(), Node::null()];
                for i in 0..2 {
                    let mut exp: Vec<Node> = Vec::new();
                    lt[i] = state.getLength(&n[i], &mut exp, Some(false));
                }
                if state.areEqual(&lt[0], &lt[1]) {
                    // if they have equal lengths, we must process the
                    // disequality below
                    self.d_rlvDeq.borrow_mut().push(eq.clone());
                } else if !state.areDisequal(&lt[0], &lt[1]) {
                    im.sendSplit(&lt[0], &lt[1], InferenceId::STRINGS_DEQ_LENGTH_SP, None);
                } else {
                    // disequal length
                }
            } else {
                // congruent
            }
        }

        if im.hasProcessed() {
            // added splitting lemma above
            return;
        }
        let rlvDeq = self.d_rlvDeq.borrow().clone();
        for eq in &rlvDeq {
            Assert!(!state.isInConflict());
            // If using sequences, we always apply extensionality.
            // This is required for model soundness currently, although we
            // could investigate determining cases where the disequality is
            // already satisfied (for optimization).
            // eikon: --seq-array is always none (see the header)
            if eq[0].getType(None).isSequence()
                || self.base.options().borrow().strings().stringsDeqExt
            {
                self.processDeqExtensionality(&Node::from(&eq[0]), &Node::from(&eq[1]));
                continue;
            }
            // the method below requires representatives
            let mut n: [Node; 2] = [Node::null(), Node::null()];
            for i in 0..2 {
                n[i] = Node::from(&ee.getRepresentative(&eq[i]));
            }
            self.processDeq(&n[0], &n[1]);
            if im.hasProcessed() {
                return;
            }
        }
    }

    /// check lengths for equivalence classes
    ///
    /// This inference schema adds lemmas of the form:
    ///   E => len( x ) = rewrite( len( r1 ++ ... ++ rn ) )
    /// where [r1, ..., rn] is the normal form of the equivalence class
    /// containing x. This schema is not required for correctness but
    /// experimentally has shown to be helpful.
    pub fn checkLengthsEqc(&self) {
        let state = self.state();
        let im = self.im();
        let termReg = self.termReg();
        let nm = self.base.nodeManager();
        let mut i = 0;
        while i < self.d_strings_eqc.borrow().len() {
            let eqci = self.d_strings_eqc.borrow()[i].clone();
            i += 1;
            let stype = eqci.getType(None);
            let (nfi_nf, nfi_exp, nfi_base) = {
                let nfi = self.getNormalForm(&eqci);
                (nfi.d_nf.clone(), nfi.d_exp.clone(), nfi.d_base.clone())
            };
            // check if there is a length term for this equivalence class
            let ei = state.getOrMakeEqcInfo(&eqci, Some(false));
            let llt = match &ei {
                Some(ei) => ei.d_lengthTerm.get().clone(),
                None => Node::null(),
            };
            if llt.isNull() {
                continue;
            }
            let ei = ei.expect("an eqc info");
            // now, check if length normalization has occurred
            let normalized = !ei.d_normalizedLength.get().isNull();
            if !normalized {
                let nf = termReg.mkNConcat_vec(&nfi_nf, &stype);

                // if not, add the lemma
                let mut ant: Vec<Node> = Vec::new();
                ant.extend(nfi_exp);
                ant.push(llt[0].eqNode(&nfi_base));
                let lc = nm.mkNode(Kind::STRING_LENGTH, &nf);
                let lcr = self.base.rewrite(&lc);
                if !state.areEqual(&llt, &lcr) {
                    let eq = llt.eqNode(&lc);
                    ei.d_normalizedLength.set(&eq);
                    im.sendInference(
                        &ant,
                        &eq,
                        InferenceId::STRINGS_LEN_NORM,
                        Some(false),
                        Some(true),
                    );
                }
            }
        }
    }

    /// This returns the index of the inference in pinfer that should be
    /// processed based on our heuristics. In particular, we favor certain
    /// identifiers before others, as well as considering the position in a
    /// concatenation term they reference.
    fn pickInferInfo(&self, pinfer: &[CoreInferInfo]) -> usize {
        // now, determine which of the possible inferences we want to add
        let mut use_index: usize = 0;
        let mut set_use_index = false;
        let mut min_id = InferenceId::UNKNOWN;
        let mut max_index: u32 = 0;
        for (i, ipii) in pinfer.iter().enumerate() {
            let ii = &ipii.d_infer;
            if !set_use_index
                || ii.getId() < min_id
                || (ii.getId() == min_id && ipii.d_index > max_index)
            {
                min_id = ii.getId();
                max_index = ipii.d_index;
                use_index = i;
                set_use_index = true;
            }
        }
        use_index
    }
}

impl InferSideEffectProcess for CoreSolver {
    /// Called when ii is ready to be processed as a fact
    fn processFact(&self, ii: &InferInfo, pg: &mut Option<Rc<dyn ProofGenerator>>) {
        // process it with the inference manager
        InferSideEffectProcess::processFact(&*self.im(), ii, pg);
    }

    /// Called when ii is ready to be processed as a lemma
    fn processLemma(&self, ii: &InferInfo, p: &mut LemmaProperty) -> TrustNode {
        // process the state change to this solver
        if !ii.d_nfPair[0].isNull() {
            Assert!(!ii.d_nfPair[1].isNull());
            self.addNormalFormPair(&ii.d_nfPair[0], &ii.d_nfPair[1]);
        }
        // now, process it with the inference manager
        InferSideEffectProcess::processLemma(&*self.im(), ii, p)
    }
}

impl CoreSolver {
    /// Sends a lemma computed in the above check, if one exists, and processes
    /// model unsoundness if necessary.
    pub fn checkNormalFormsEq(&self) {
        let im = self.im();
        // we've computed the possible inferences above
        if !self.d_pinfers.borrow().is_empty() {
            // add one inference from our list of possible inferences
            let mut ii = {
                let mut d_pinfers = self.d_pinfers.borrow_mut();
                let use_index = self.pickInferInfo(&d_pinfers);
                let ii = &mut d_pinfers[use_index].d_infer;
                // Send the inference, which is a lemma. This class will process
                // the side effects of the inference.
                let sim: Weak<dyn InferSideEffectProcess> = self.d_this.clone();
                ii.d_sim = Some(sim);
                ii.clone()
            };
            im.sendInference_ii(&mut ii, Some(true));
            return;
        }
        //  process incompleteness
        if self.d_modelUnsoundId.get() != IncompleteId::NONE {
            im.setModelUnsound(self.d_modelUnsoundId.get());
            self.d_modelUnsoundId.set(IncompleteId::NONE);
        }
    }
}
