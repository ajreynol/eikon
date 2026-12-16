//! Port of src/theory/quantifiers/sygus/cegis_core_connective.{h,cpp}.
//!
//! Cegis core connective module.
//!
//! eikon: `CegisCoreConnective` derives from `Cegis`, so it holds its
//! members as `base: Cegis_data`, implements `SygusModule` with `Cegis`'s
//! versions of its methods, and overrides `processInitialize` and
//! `processConstructCandidates` (docs/porting.md, "Inheritance and virtual
//! methods"). Its two components are in `RefCell`s, which the methods borrow
//! for each call on them. The component's walk of its refinement points is
//! recursive where cvc5 keeps a stack of trie iterators; it visits the
//! points in the same order, and its depth is the number of variables of the
//! predicate. The `Trace` statements, the code under `TraceIsOn`, and what
//! only they read (the component's counts of points and cores, and
//! `debugPrintSummary`) are not ported.
//!
//! The precondition of the side condition (`scPre`), which only a trace
//! prints, is not computed. Left out, as nothing reads it
//! (docs/cvc5-changes.md, "Code that nothing reaches"): the member
//! `d_false`.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::base::std_random::shuffle;
use crate::expr::node::{Node, TNode};
use crate::expr::node_trie::NodeTrie;
use crate::expr::variadic_trie::VariadicTrie;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::smt::solver_engine::SolverEngine;
use crate::theory::datatypes::theory_datatypes_utils as dt_utils;
use crate::theory::inference_id::InferenceId;
use crate::theory::inference_manager_buffered::InferenceManagerBuffered;
use crate::theory::quantifiers::quantifiers_attributes::{QAttributes, QuantAttributes};
use crate::theory::quantifiers::quantifiers_inference_manager::QuantifiersInferenceManager;
use crate::theory::quantifiers::quantifiers_state::QuantifiersState;
use crate::theory::quantifiers::sygus::cegis::{
    Cegis, Cegis_constructCandidates, Cegis_data, Cegis_getTermList, Cegis_initialize,
    Cegis_processInitialize, Cegis_registerRefinementLemma, Cegis_usingRepairConst,
};
use crate::theory::quantifiers::sygus::sygus_module::{SygusModule, SygusModule_data};
use crate::theory::quantifiers::sygus::synth_conjecture::SynthConjecture;
use crate::theory::quantifiers::sygus::term_database_sygus::TermDbSygus;
use crate::theory::quantifiers::sygus::transition_inference::TransitionInference;
use crate::theory::quantifiers::term_util::TermUtil;
use crate::theory::smt_engine_subsolver::{
    SubsolverSetupInfo, checkWithSubsolver_vars, getModelFromSubsolver, getUnsatCoreFromSubsolver,
    initializeSubsolver_env,
};
use crate::theory::theory_inference_manager::TheoryInferenceManager;
use crate::util::hash::{HashMap, HashSet};
use crate::util::random::Random;
use crate::util::result::{Result, Status};
use crate::{AlwaysAssert, Assert, DebugUnhandled, Kind};

/// Information about the pre and post conditions of the synthesis
/// conjecture. This maintains all information needed for producing solutions
/// relative to one direction of the synthesis conjecture. In other words,
/// this component may be focused on finding a C1 ... Cn such that
/// A => C1 V ... V Cn or alteratively C1 ^ ... ^ Cn such that
/// C1 ^ ... ^ Cn => B.
#[derive(Default)]
struct Component {
    /// The original formula for the pre/post condition A/B.
    d_this: Node,
    /// The sygus constructor for constructing solutions based on the core
    /// connective algorithm. This is a sygus datatype constructor that
    /// encodes applications of AND or OR.
    d_scons: Node,
    /// This is pool(A)/pool(B) in the algorithms above
    d_cpool: Vec<Node>,
    /// A map from the formulas in the above vector to their sygus analog.
    d_cpoolToSol: BTreeMap<Node, Node>,
    /// An index of list of predicates such that each list ( P1, ..., Pn )
    /// indexed by this trie is such that P1 ^ ... ^ Pn ^ S is
    /// unsatisfiable, where S is the side condition of our synthesis
    /// conjecture. We call this a "false core". This set is "cores(B)" in
    /// Variant #2 above.
    d_falseCores: VariadicTrie,
    /// An index of the points that satisfy d_this.
    d_refinementPt: NodeTrie,
}

impl Component {
    /// initialize
    ///
    /// This initializes this component with pre/post condition given by n
    /// and sygus constructor c.
    fn initialize(&mut self, n: &Node, c: &Node) {
        self.d_this = n.clone();
        self.d_scons = c.clone();
    }

    /// get the formula n that we initialized this with
    fn getFormula(&self) -> Node {
        self.d_this.clone()
    }

    /// Is this component active?
    fn isActive(&self) -> bool {
        !self.d_scons.isNull()
    }

    /// Add term n to pool whose sygus analog is s
    fn addToPool(&mut self, n: &Node, s: &Node) {
        self.d_cpool.push(n.clone());
        self.d_cpoolToSol.insert(n.clone(), s.clone());
    }

    /// Add a refinement point to this component
    fn addRefinementPt(&mut self, id: &Node, pt: &[Node]) {
        self.d_refinementPt.addTerm(id, pt);
        // Note that addTerm returns false if pt is a duplicate of a previous
        // point. This may happen if the candidate solutions we are testing
        // involve partial functions.
    }

    /// Add a false case to this component
    fn addFalseCore(&mut self, id: &Node, u: &[Node]) {
        self.d_falseCores.add(id, u);
    }

    /// Selects a node from passerts that evaluates to false on point mv if
    /// one exists, or otherwise returns false.
    /// The argument mvId is an identifier used for indexing the point mv.
    /// The argument asserts stores the current candidate solution (set D in
    /// Variant #2 described above). If the method returns true, it updates
    /// an (the node version of asserts) to be the conjunction of the nodes
    /// in asserts.
    ///
    /// If true is returned, it is removed from passerts.
    fn addToAsserts(
        &self,
        p: &CegisCoreConnective,
        passerts: &mut Vec<Node>,
        mvs: &[Node],
        mvId: &Node,
        asserts: &mut Vec<Node>,
        an: &mut Node,
    ) -> bool {
        // point should be valid
        Assert!(!mvId.isNull());
        let mut n = Node::null();
        let mut currIndex = 0;
        loop {
            // select condition from passerts that evaluates to false on mvs
            for i in currIndex..passerts.len() {
                let cn = passerts[i].clone();
                let cne = p.evaluatePt(&cn, mvId, mvs);
                if cne.isConst() && !*cne.getConst::<bool>() {
                    n = cn;
                    // remove n from the pool
                    passerts.remove(i);
                    currIndex = i;
                    break;
                }
            }
            if n.isNull() {
                // could not find any
                return false;
            }
            asserts.push(n.clone());
            // is it already part of a false core?
            if self.d_falseCores.hasSubset(asserts) {
                asserts.pop();
                n = Node::null();
            }
            if !n.isNull() {
                break;
            }
        }
        // success
        if an.isConst() {
            Assert!(*an.getConst::<bool>());
            *an = n;
        } else {
            *an = p.env().nodeManager().mkNode(Kind::AND, vec![n, an.clone()]);
        }
        true
    }

    /// Get a refinement point that n evalutes to true on, taken from the
    /// d_refinementPt trie, and store it in ss. The set visited is the set
    /// of leaf nodes (reference by their data) that we have already processed
    /// and should be ignored.
    fn getRefinementPt(
        &self,
        p: &CegisCoreConnective,
        n: &Node,
        visited: &mut HashSet<Node>,
        ss: &mut Vec<Node>,
    ) -> Node {
        let depth = p.d_vars.borrow().len();
        let mut ctx: Vec<Node> = Vec::new();
        Self::getRefinementPtRec(&self.d_refinementPt, depth, p, n, visited, &mut ctx, ss)
    }

    /// The walk of getRefinementPt below the trie cur, whose path from the
    /// root is ctx.
    fn getRefinementPtRec(
        cur: &NodeTrie,
        depth: usize,
        p: &CegisCoreConnective,
        n: &Node,
        visited: &mut HashSet<Node>,
        ctx: &mut Vec<Node>,
        ss: &mut Vec<Node>,
    ) -> Node {
        if ctx.len() == depth {
            // at leaf
            let id = cur.getData();
            Assert!(!id.isNull());
            AlwaysAssert!(id.getType(None).isBoolean());
            if visited.insert(id.clone()) {
                // check if it is true
                let en = p.evaluatePt(n, &id, ctx);
                if en.isConst() && *en.getConst::<bool>() {
                    *ss = ctx.clone();
                    return id;
                }
            }
            return Node::null();
        }
        for (k, child) in &cur.d_data {
            // recurse
            ctx.push(k.clone());
            let id = Self::getRefinementPtRec(child, depth, p, n, visited, ctx, ss);
            if !id.isNull() {
                return id;
            }
            ctx.pop();
        }
        Node::null()
    }

    /// Get term pool, i.e. pool(A)/pool(B) in the algorithms above
    fn getTermPool(&self, passerts: &mut Vec<Node>) {
        passerts.extend(self.d_cpool.iter().cloned());
    }

    /// Get the sygus solution corresponding to the Boolean connective for
    /// this component applied to conj. In particular, this returns a
    /// right-associative chain of applications of sygus constructor d_scons
    /// to the sygus analog of formulas in conj.
    fn getSygusSolution(&self, p: &CegisCoreConnective, conjs: &mut [Node]) -> Node {
        conjs.sort();
        let mut sol = Node::null();
        let nm = p.env().nodeManager();
        for u in conjs.iter() {
            let s = self.d_cpoolToSol.get(u);
            Assert!(s.is_some());
            let s = s.cloned().expect("a pool member");
            if sol.isNull() {
                sol = s;
            } else {
                sol = nm.mkNode(Kind::APPLY_CONSTRUCTOR, vec![self.d_scons.clone(), s, sol]);
            }
        }
        sol
    }
}

/// CegisCoreConnective
///
/// A sygus module that is specialized in handling conjectures of the form:
/// exists P. forall x. (A[x] => C(x)) ^ (C(x) => B(x))
/// That is, conjectures with a pre/post condition but no inductive relation
/// or other constraints. Additionally, we may have that the above conjecture
/// has a side condition SC, which requires that exists x. SC[x]^C(x) is
/// satisfiable.
///
/// Two examples of this kind of sygus conjecture are abduction and
/// interpolation.
///
/// This module implements a specific algorithm for constructing solutions
/// to this conjecture based on Boolean connectives and unsat cores, described
/// in following. We give two variants of the algorithm, both implemented as
/// special cases of this class. Below, let:
///
/// pool(A) be a set of literals { c_1, ..., c_n } s.t. c_i => B for
/// i=1,...,n,
/// pts(A) : a set of points { v | A[v] is true },
/// pool(B) : a set of literals { d_1, ..., d_m } s.t. A => d_i for
/// i=1,...,m,
/// pts(B) : a set of points { v | ~B[v] is true },
/// cores(B) : a set of sets of literals { U_1, ..., U_p } s.t. for
/// i=1,...,p:
/// - U_i is a subset of pool(B),
/// - A ^ U_i is unsat.
///
/// We construct pool(A)/pool(B) using enumerative SyGuS, discarding the
/// literals that do not match the criteria.
///
/// Variant #1 (Interpolation)
///
/// Let the synthesis conjecture be of the form
///   exists C. forall x. A[x] => C[x] ^ C[x] => B[x]
///
/// The high level idea is we construct solutions for C of the form
///   c_1 OR ... OR c_n where c_i => B for each i=1,...,n, or
///   d_1 AND ... AND d_m where A => d_i for each i=1,...,m.
///
/// while(true){
///   Let e_i = next_sygus_enum();
///   // check if e_i should be added to pool(B)
///   if e_i[v] is true for all v in pts(A)
///     if A => e_i
///       pool(B) += e_i;
///     else
///       pts(A) += { v } where { x -> v } is a model for A ^ ~e_i;
///   // try to construct a solution based on the pool
///   Let D = {}.
///   while
///     D[v] is true for some v in pts(B), and
///     d'[v] is false for some d' in pool(B)
///   {
///     D += { d' }
///     if D is false for all v in pts(B)
///       if D => B
///         return AND_{d in D}( d )
///       else
///         pts(B) += { v } where { x -> v } is a model for D ^ ~B
///   }
///
///   // analogous for the other direction
/// }
///
///
/// Variant #2 (Abduction)
///
/// Let the synthesis conjecture be of the form
/// exists C. forall x. C[x] => B[x] such that S[x] ^ C[x] is satisfiable.
/// We refer to S as the side condition for this conjecture. Notice that A in
/// this variant is false, hence the algorithm below is modified accordingly.
///
/// The high level idea is we construct solutions for C of the form
///   d_1 AND ... AND d_n
/// where the above conjunction is weakened based on only including conjuncts
/// that are in the unsat core of d_1 AND ... AND d_n => B.
///
/// while(true){
///   Let e_i = next_sygus_enum();
///   // add e_i to the pool
///   pool(B) += e_i;
///   // try to construct a solution based on the pool
///   Let D = {}.
///   while
///     D[v] is true for some v in pts(B), and
///     d'[v] is false for some d' in pool(B) and
///     no element of cores(B) is a subset of D ++ { d' }
///   {
///     D += { d' }
///     if D is false for all v in pts(B)
///       if (S ^ D) => B
///         Let U be a subset of D such that S ^ U ^ ~B is unsat.
///         if S ^ U is unsat
///           Let W be a subset of D such that S ^ W is unsat.
///             cores(B) += W
///             remove some d'' in W from D
///         else
///           return u_1 AND ... AND u_m where U = { u_1, ..., u_m }
///       else
///         pts(B) += { v } where { x -> v } is a model for D ^ ~B
///   }
/// }
pub struct CegisCoreConnective {
    pub base: Cegis_data,
    /// common constants
    d_true: Node,
    /// The first-order datatype variable for the function-to-synthesize
    d_candidate: RefCell<Node>,
    /// Above information for the precondition of the synthesis conjecture
    d_pre: RefCell<Component>,
    /// Above information for the postcondition of the synthesis conjecture
    d_post: RefCell<Component>,
    /// The free variables that may appear in the pre/post condition, and our
    /// pools of predicates.
    d_vars: RefCell<Vec<Node>>,
    /// The evaluation term of the form:
    ///   (DT_SYGUS_EVAL d_candidate d_vars[0]...d_vars[n])
    /// This is used to convert enumerated sygus terms t to their builtin
    /// equivalent via rewriting d_eterm * { d_candidate -> t }.
    d_eterm: RefCell<Node>,
    /// The side condition of the conjecture. If this is non-null, then
    /// this node is a formula such that (builtin) solutions t' are such that
    /// t' ^ d_sc is satisfiable. Notice that the free variables of d_sc are
    /// a subset of d_vars.
    d_sc: RefCell<Node>,
    /// A cache of evaluatePt
    d_eval_cache: RefCell<HashMap<Node, HashMap<Node, Node>>>,
}

impl CegisCoreConnective {
    pub fn new(
        env: &Rc<Env>,
        qs: &Weak<QuantifiersState>,
        qim: &Weak<QuantifiersInferenceManager>,
        tds: &Rc<TermDbSygus>,
        p: &Weak<SynthConjecture>,
    ) -> Self {
        let base = Cegis_data::new(env, qs, qim, tds, p);
        let nm = base.base.base.nodeManager();
        CegisCoreConnective {
            d_true: nm.mkConst(&true),
            base,
            d_candidate: RefCell::new(Node::null()),
            d_pre: RefCell::new(Component::default()),
            d_post: RefCell::new(Component::default()),
            d_vars: RefCell::new(Vec::new()),
            d_eterm: RefCell::new(Node::null()),
            d_sc: RefCell::new(Node::null()),
            d_eval_cache: RefCell::new(HashMap::default()),
        }
    }

    fn env(&self) -> &EnvObj {
        &self.base.base.base
    }

    fn tds(&self) -> &Rc<TermDbSygus> {
        &self.base.base.d_tds
    }

    fn qim(&self) -> Rc<QuantifiersInferenceManager> {
        self.base.base.d_qim.get()
    }

    /// Return whether this module has the possibility to construct
    /// solutions. This is true if this module has been initialized, and the
    /// shape of the conjecture allows us to use the core connective
    /// algorithm.
    pub fn isActive(&self) -> bool {
        self.d_pre.borrow().isActive() || self.d_post.borrow().isActive()
    }

    /// construct solution
    ///
    /// This function is called when candidates -> candidate_values is the
    /// current candidate solution for the synthesis conjecture.
    ///
    /// If this function returns true, then this class adds to solv the
    /// a candidate solution for candidates.
    pub fn constructSolution(
        &self,
        candidates: &[Node],
        candidate_values: &[Node],
        solv: &mut Vec<Node>,
    ) -> bool {
        // if the conjecture is not the right shape, no repair is possible
        if !self.isActive() {
            return false;
        }
        Assert!(candidates.len() == candidate_values.len());
        Assert!(candidates.len() == 1 && candidates[0] == *self.d_candidate.borrow());
        let cval = candidate_values[0].clone();
        let ets = self.d_eterm.borrow().substitute(
            &TNode::from(&*self.d_candidate.borrow()),
            &TNode::from(&cval),
            None,
        );
        let etsr = self.env().rewrite(&ets);
        for d in 0..2 {
            let ccheck = if d == 0 { &self.d_pre } else { &self.d_post };
            if !ccheck.borrow().isActive() {
                // not trying this direction
                continue;
            }
            let cfilter = if d == 0 { &self.d_post } else { &self.d_pre };
            // In terms of the algorithm described in the h file, this gets
            // the formula A (or B, depending on the direction d).
            let fpred = cfilter.borrow().getFormula();
            if !fpred.isNull() && !fpred.isConst() {
                // check refinement points
                let etsrn = if d == 0 { etsr.clone() } else { etsr.negate() };
                let mut visited: HashSet<Node> = HashSet::default();
                let mut pt: Vec<Node> = Vec::new();
                let rid = cfilter
                    .borrow()
                    .getRefinementPt(self, &etsrn, &mut visited, &mut pt);
                if !rid.isNull() {
                    // failed a refinement point
                    continue;
                }
                let fassert = self
                    .env()
                    .nodeManager()
                    .mkNode(Kind::AND, vec![fpred, etsrn]);
                let mut mvs: Vec<Node> = Vec::new();
                let r = self.checkSat(&fassert, &mut mvs);
                if r.getStatus() != Status::UNSAT {
                    // failed the filter, remember the refinement point
                    if r.getStatus() == Status::SAT {
                        cfilter.borrow_mut().addRefinementPt(&fassert, &mvs);
                    }
                    continue;
                }
            }
            // implements e.g. pool(B) += e_i.
            ccheck.borrow_mut().addToPool(&etsr, &cval);

            // ----- get the pool of assertions and randomize it
            let mut passerts: Vec<Node> = Vec::new();
            ccheck.borrow().getTermPool(&mut passerts);
            shuffle(&mut passerts, &*Random::getRandom());

            // ----- check for entailment, adding based on models of failed
            // points
            let mut asserts: Vec<Node> = Vec::new();
            let sol = self.constructSolutionFromPool(ccheck, &mut asserts, &mut passerts);
            if !sol.isNull() {
                solv.push(sol);
                return true;
            }
        }
        false
    }

    //-----------------------------------for SMT engine calls
    /// Return the result of checking satisfiability of formula n.
    /// If n was satisfiable, then we store the model for d_vars in mvs.
    fn checkSat(&self, n: &Node, mvs: &mut Vec<Node>) -> Result {
        let n = self.env().rewrite(n);
        let ssi = SubsolverSetupInfo::new_env(&self.env().env());
        checkWithSubsolver_vars(&n, &self.d_vars.borrow(), mvs, &ssi, None, None)
    }
    //-----------------------------------end for SMT engine calls

    //-----------------------------------for evaluation
    /// Return the evaluation of n under the substitution { d_vars -> mvs }.
    /// If id is non-null, then id is a unique identifier for mvs, and we
    /// cache the result of n for this point.
    fn evaluatePt(&self, n: &Node, id: &Node, mvs: &[Node]) -> Node {
        let nk = n.getKind();
        if nk == Kind::AND || nk == Kind::OR {
            let nm = self.env().nodeManager();
            let expRes = nk == Kind::OR;
            let mut success = true;
            // split AND/OR
            for nc in n.begin() {
                let enc = self.evaluatePt(&Node::from(nc), id, mvs);
                if !enc.isConst() {
                    success = false;
                    break;
                }
                if *enc.getConst::<bool>() == expRes {
                    return nm.mkConst(&expRes);
                }
            }
            if success {
                return nm.mkConst(&!expRes);
            }
        }
        if !id.isNull() {
            let cache = self.d_eval_cache.borrow();
            if let Some(v) = cache.get(n).and_then(|ec| ec.get(id)) {
                return v.clone();
            }
        }
        // use evaluator
        let cn = self
            .env()
            .evaluate(&TNode::from(n), &self.d_vars.borrow(), mvs, true);
        Assert!(!cn.isNull());
        let mut cache = self.d_eval_cache.borrow_mut();
        let ec = cache.entry(n.clone()).or_default();
        if !id.isNull() {
            ec.insert(id.clone(), cn.clone());
        }
        cn
    }
    //-----------------------------------end for evaluation

    /// Construct solution from pool
    ///
    /// This is the main body of the core connective algorithm, which
    /// attempts to build a solution based on one direction (pre/post) of the
    /// synthesis conjecture.
    ///
    /// It takes as input:
    /// - a component ccheck that maintains information regarding the
    ///   direction we are trying to build a solution for,
    /// - the current set of assertions asserts that comprise the current
    ///   solution we are building,
    /// - the current pool passerts of available assertions that we may add to
    ///   asserts.
    ///
    /// This implements the while loop in the algorithms above. If this method
    /// returns a non-null node, then this is a solution for the given
    /// synthesis conjecture.
    fn constructSolutionFromPool(
        &self,
        ccheck: &RefCell<Component>,
        asserts: &mut Vec<Node>,
        passerts: &mut Vec<Node>,
    ) -> Node {
        // In terms of Variant #2 from the header file, the set D is
        // represented by asserts. The available set of prediates pool(B) is
        // represented by passerts.
        let nm = self.env().nodeManager();
        let mut an = if asserts.is_empty() {
            self.d_true.clone()
        } else if asserts.len() == 1 {
            asserts[0].clone()
        } else {
            nm.mkNode(Kind::AND, &asserts[..])
        };
        let mut mvs: Vec<Node> = Vec::new();
        let mut visited: HashSet<Node> = HashSet::default();
        let mut addSuccess = true;
        // Ensure that the current conjunction evaluates to false on all
        // refinement points. We get refinement points until we have
        // exhausted.
        // In terms of Variant #2, this is inner while loop that adds points to
        // D while there exists a point in pts(B) such that D is true.
        loop {
            mvs.clear();
            // In terms of Variant #2, this implements the line:
            //   "D[v] is true for some v in pts(B)",
            // where v is stored in mvs.
            let mvId = ccheck
                .borrow()
                .getRefinementPt(self, &an, &mut visited, &mut mvs);
            if !mvId.isNull() {
                // In terms of Variant #2, this checks the conditions:
                //   "d'[v] is false for some d' in pool(B)" and
                //   "no element of cores(B) is a subset of D ++ { d' }"
                // and adds d' to D (asserts) if possible.
                addSuccess = ccheck
                    .borrow()
                    .addToAsserts(self, passerts, &mvs, &mvId, asserts, &mut an);
            }
            if mvId.isNull() || !addSuccess {
                break;
            }
        }
        if !addSuccess {
            return Node::null();
        }

        // We now have constructed an initial candidate for D. In terms of
        // Variant #2, we now enter the block code within "if D is false for
        // all v in pts(B)". Further refinements to D are made as the
        // following do-while loop proceeds.
        let sc = self.d_sc.borrow().clone();
        loop {
            addSuccess = false;
            // try a new core
            let mut checkSol: Option<Rc<SolverEngine>> = None;
            initializeSubsolver_env(&mut checkSol, &self.env().env(), None, None);
            let checkSol = checkSol.expect("a subsolver");
            checkSol.setOption("sygus", "false", None);
            checkSol.setOption("produce-unsat-cores", "true", None);
            let mut rasserts: Vec<Node> = asserts.clone();
            if !sc.isNull() {
                rasserts.push(sc.clone());
            }
            rasserts.push(ccheck.borrow().getFormula());
            shuffle(&mut rasserts, &*Random::getRandom());
            let query = if rasserts.len() == 1 {
                rasserts[0].clone()
            } else {
                nm.mkNode(Kind::AND, &rasserts)
            };
            for a in &rasserts {
                checkSol.assertFormula(a);
            }
            let r = checkSol.checkSat();
            // In terms of Variant #2, this is the check "if (S ^ D) => B"
            if r.getStatus() == Status::UNSAT {
                // it entails the postcondition, now get the unsat core
                // In terms of Variant #2, this is the line
                //   "Let U be a subset of D such that S ^ U ^ ~B is unsat."
                // and uasserts is set to U.
                let mut uasserts: Vec<Node> = Vec::new();
                let mut queryAsserts: HashSet<Node> = HashSet::default();
                queryAsserts.insert(ccheck.borrow().getFormula());
                if !sc.isNull() {
                    queryAsserts.insert(sc.clone());
                }
                let hasQuery = getUnsatCoreFromSubsolver(&checkSol, &queryAsserts, &mut uasserts);
                // now, check the side condition
                let mut falseCore = false;
                if !sc.isNull() {
                    if !hasQuery {
                        // Already know it trivially rewrites to false, don't
                        // need to use unsat cores.
                        falseCore = true;
                    } else {
                        // In terms of Variant #2, this is the check
                        // "if S ^ U is unsat"
                        let mut checkSc: Option<Rc<SolverEngine>> = None;
                        initializeSubsolver_env(&mut checkSc, &self.env().env(), None, None);
                        let checkSc = checkSc.expect("a subsolver");
                        checkSc.setOption("sygus", "false", None);
                        checkSc.setOption("produce-unsat-cores", "true", None);
                        let mut scasserts: Vec<Node> = uasserts.clone();
                        scasserts.push(sc.clone());
                        shuffle(&mut scasserts, &*Random::getRandom());
                        for sca in &scasserts {
                            checkSc.assertFormula(sca);
                        }
                        let rsc = checkSc.checkSat();
                        if rsc.getStatus() == Status::UNSAT {
                            // In terms of Variant #2, this is the line
                            //   "Let W be a subset of D such that S ^ W is
                            //   unsat."
                            // and uasserts is set to W.
                            uasserts.clear();
                            let mut queryAsserts2: HashSet<Node> = HashSet::default();
                            queryAsserts2.insert(sc.clone());
                            getUnsatCoreFromSubsolver(&checkSc, &queryAsserts2, &mut uasserts);
                            falseCore = true;
                        }
                    }
                }

                if !falseCore {
                    // In terms of Variant #2, this is the line:
                    //   "return u_1 AND ... AND u_m where
                    //   U = { u_1, ..., u_m }".
                    // We convert the builtin solution to a sygus datatype to
                    // communicate with the sygus solver.
                    if uasserts.is_empty() {
                        // In the rare case in which the side condition
                        // implies the goal already, then uasserts may be
                        // empty and any solution suffices. Take the last
                        // enumerated term from the pool.
                        Assert!(!passerts.is_empty());
                        uasserts.push(passerts.last().cloned().expect("a pool member"));
                    }
                    return ccheck.borrow().getSygusSolution(self, &mut uasserts);
                } else if uasserts.is_empty() {
                    // should never happen, since we check that side condition
                    // is satisfiable when initializing the sygus conjecture
                    DebugUnhandled!();
                    return Node::null();
                } else {
                    let xu = uasserts[0].clone();
                    // notice that a singleton false core could be removed
                    // from pool in the case that (uasserts.size() == 1).
                    uasserts.sort();
                    // In terms of Variant #2, this is "cores(B) += W".
                    ccheck.borrow_mut().addFalseCore(&query, &uasserts);
                    // remove and continue
                    // In terms of Variant #2, this is "remove some d'' in W
                    // from D".
                    let ita = asserts.iter().position(|a| *a == xu);
                    Assert!(ita.is_some());
                    asserts.remove(ita.expect("a member of the core"));
                    // Start over, since now we don't know which points are
                    // required to falsify.
                    return self.constructSolutionFromPool(ccheck, asserts, passerts);
                }
            } else if r.getStatus() == Status::SAT {
                // it does not entail the postcondition, add an assertion that
                // blocks the current point
                mvs.clear();
                getModelFromSubsolver(&checkSol, &self.d_vars.borrow(), &mut mvs);
                // should typically evaluate to true, although this may not be
                // the case for partial functions
                let ean = self.evaluatePt(&an, &Node::null(), &mvs);
                // should not evaluate to false
                Assert!(!ean.isConst() || *ean.getConst::<bool>());
                // In terms of Variant #2, this is the line:
                //   "pts(B) += { v } where { x -> v } is a model for D ^ ~B".
                ccheck.borrow_mut().addRefinementPt(&query, &mvs);
                // In terms of Variant #2, this rechecks the condition of the
                // inner while loop and attempts to add a new assertion to D.
                addSuccess = ccheck
                    .borrow()
                    .addToAsserts(self, passerts, &mvs, &query, asserts, &mut an);
            }
            if !addSuccess {
                break;
            }
        }
        Node::null()
    }
}

impl SygusModule for CegisCoreConnective {
    fn SygusModule_data(&self) -> &SygusModule_data {
        &self.base.base
    }
    fn initialize(&self, conj: &Node, n: &Node, candidates: &[Node]) -> bool {
        Cegis_initialize(self, conj, n, candidates)
    }
    fn getTermList(&self, candidates: &[Node], enums: &mut Vec<Node>) {
        Cegis_getTermList(self, candidates, enums)
    }
    fn constructCandidates(
        &self,
        enums: &[Node],
        enum_values: &[Node],
        candidates: &[Node],
        candidate_values: &mut Vec<Node>,
    ) -> bool {
        Cegis_constructCandidates(self, enums, enum_values, candidates, candidate_values)
    }
    fn registerRefinementLemma(&self, vars: &[Node], lem: &Node) {
        Cegis_registerRefinementLemma(self, vars, lem)
    }
    fn usingRepairConst(&self) -> bool {
        Cegis_usingRepairConst(self)
    }
}

impl Cegis for CegisCoreConnective {
    fn Cegis_data(&self) -> &Cegis_data {
        &self.base
    }

    /// do cegis-implementation-specific initialization for this class
    fn processInitialize(&self, conj: &Node, n: &Node, candidates: &[Node]) -> bool {
        if candidates.len() != 1 {
            return false;
        }
        *self.d_candidate.borrow_mut() = candidates[0].clone();
        let candidate = candidates[0].clone();
        Assert!(conj.getKind() == Kind::FORALL);
        Assert!(conj[0].getNumChildren() == 1);
        let body = if conj[1].getKind() == Kind::NOT && conj[1][0].getKind() == Kind::FORALL {
            Node::from(&conj[1][0][1])
        } else {
            TermUtil::simpleNegate(&conj[1])
        };

        let env = self.env().env();
        let mut ti = TransitionInference::new(&env);
        ti.process(&body, Some(&Node::from(&conj[0][0])));

        if !ti.isComplete() {
            return false;
        }
        if ti.isTrivial() {
            // not necessary to use this class if the conjecture is trivial
            // (does not contain the function-to-synthesize).
            return false;
        }
        let trans = ti.getTransitionRelation();
        if !trans.isConst() || *trans.getConst::<bool>() {
            return false;
        }

        // the grammar must allow AND / OR when applicable
        let gt = candidate.getType(None);

        let f = ti.getFunction();
        Assert!(!f.isNull());
        ti.getVariables(&mut self.d_vars.borrow_mut());
        let nm = self.env().nodeManager();
        // make the evaluation function
        let mut echildren: Vec<Node> = vec![candidate.clone()];
        echildren.extend(self.d_vars.borrow().iter().cloned());
        *self.d_eterm.borrow_mut() = nm.mkNode(Kind::DT_SYGUS_EVAL, &echildren);

        let prePost: [Node; 2] = [
            ti.getPreCondition(),
            // negate the post condition
            TermUtil::simpleNegate(&ti.getPostCondition()),
        ];

        // side condition?
        let mut qa = QAttributes::default();
        QuantAttributes::computeQuantAttributes(conj, &mut qa);
        let mut sc = qa.d_sygusSideCondition.clone();
        if !sc.isNull() {
            if sc.getKind() == Kind::EXISTS {
                sc = Node::from(&sc[1]);
            }
            let scb = TermUtil::simpleNegate(&sc);
            let mut tisc = TransitionInference::new(&env);
            tisc.process(&scb, Some(&Node::from(&conj[0][0])));
            // eikon: cvc5 reads the transition relation of the conjecture
            // (ti) here, not that of the side condition (tisc). The former is
            // false here, as checked above; so is the latter whenever tisc is
            // complete, for the only side conditions cvc5 builds (those of
            // abduction, which do not apply the function twice), so the two
            // agree.
            let scTrans = ti.getTransitionRelation();
            if tisc.isComplete() && scTrans.isConst() && !*scTrans.getConst::<bool>() {
                let mut scVars: Vec<Node> = Vec::new();
                tisc.getVariables(&mut scVars);
                let vars = self.d_vars.borrow();
                let mut scPost = TermUtil::simpleNegate(&tisc.getPostCondition());
                scPost = scPost.substitute_iter(&scVars, &vars, None);
                // We are extracting the side condition to be used by this
                // algorithm from the side condition ascribed to the synthesis
                // conjecture.
                // A sygus conjecture of the form, for predicate-to-synthesize
                // I:
                //   exists I. forall x. P[I,x]
                // whose ascribed side condition is C[I], has the semantics:
                //   exists I. C[I] ^ forall x. P[I,x].
                // Notice that this side condition C may be an arbitrary
                // formula over the function to synthesize. However, the
                // algorithm implemented by this class is restricted to side
                // conditions of the form:
                //   exists k. A[k] ^ I(k)
                // The above condition guards for this case, and runs this
                // block of code, where we use the TransitionInference utility
                // to extract A[k] from A[k] ^ I(k). In the end, we set d_sc to
                // A[d_vars]; notice the variables d_vars are those introduced
                // by the TransitionInference utility for normalization.
                *self.d_sc.borrow_mut() = scPost;
            }
        }

        // We use the postcondition if it non-trivial and the grammar gt for
        // our candidate has the production rule gt -> AND( gt, gt ).
        // Similarly for precondition and OR.
        Assert!(gt.isDatatype());
        let gdt = gt.getDType();
        let gti = self.tds().getTypeInfo(&gt);
        for (r, node) in prePost.iter().enumerate() {
            if node.isConst() {
                // this direction is trivial, ignore
                continue;
            }
            let c = if r == 0 { &self.d_pre } else { &self.d_post };
            let rk = if r == 0 { Kind::OR } else { Kind::AND };
            let i = gti.getKindConsNum(rk);
            if i != -1
                && gdt.index(i as usize).getNumArgs() == 2
                && gdt.index(i as usize).getArgType(0) == gt
                && gdt.index(i as usize).getArgType(1) == gt
            {
                let cons = gdt.index(i as usize).getConstructor();
                c.borrow_mut().initialize(node, &cons);
                // Register the symmetry breaking lemma: do not do top-level
                // solutions with this constructor (e.g. we want to enumerate
                // literals, not conjunctions).
                let tst = dt_utils::mkTester(&candidate, i, &gdt);
                self.qim().lemma(
                    &tst.negate(),
                    InferenceId::QUANTIFIERS_SYGUS_CEGIS_UCL_SYM_BREAK,
                    None,
                );
            } else {
                // just use as a filtering
                c.borrow_mut().initialize(node, &Node::null());
            }
        }
        if !self.isActive() {
            return false;
        }
        // initialize the enumerator
        Cegis_processInitialize(self, conj, n, candidates)
    }

    /// do cegis-implementation-specific post-processing for construct
    /// candidate
    ///
    /// satisfiedRl is whether all refinement lemmas are satisfied under the
    /// substitution { enums -> enum_values }.
    fn processConstructCandidates(
        &self,
        enums: &[Node],
        enum_values: &[Node],
        _candidates: &[Node],
        candidate_values: &mut Vec<Node>,
        _satisfiedRl: bool,
    ) -> bool {
        Assert!(self.isActive());
        let ret = self.constructSolution(enums, enum_values, candidate_values);

        // exclude in the basic way if passive
        Assert!(enums.len() == 1);
        let nm = self.env().nodeManager();
        for (e, v) in enums.iter().zip(enum_values) {
            if !self.tds().isPassiveEnumerator(e) {
                continue;
            }
            let mut lem = self
                .tds()
                .getExplain()
                .getExplanationForEquality_node(e, v, None)
                .negate();
            let g = self.tds().getActiveGuardForEnumerator(e);
            if !g.isNull() {
                lem = nm.mkNode(Kind::OR, vec![g.negate(), lem]);
            }
            self.qim().addPendingLemma(
                &lem,
                InferenceId::QUANTIFIERS_SYGUS_CEGIS_UCL_EXCLUDE,
                None,
                None,
                None,
            );
        }
        ret
    }
}
