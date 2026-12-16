//! Port of src/theory/strings/extf_solver.{h,cpp}.
//!
//! Solver for extended functions of theory of strings.
//!
//! It derives from InferSideEffectProcess, which it implements; it is made in
//! an `Rc` that knows itself (`d_this`), which the reduction lemmas it sends
//! point to. The solvers, state, inference manager, term registry and
//! extended theory, which cvc5 holds by reference, are `Weak`s; the
//! rewriter and statistics are shared. The extended function information is
//! behind a `RefCell`; `checkExtfEval` takes the information of the term it
//! processes out of the map while it works on it, as no other term's
//! processing reads it then.
//!
//! `--seq-array` is expert and nothing sets it, so it is always `none`
//! (docs/porting.md, "Safe mode decides the scope"): the branch of
//! `shouldDoReduction` for the array solver is left out. `--strings-infer-sym`
//! is always on, so `checkExtfEval` always tries the symbolic definition.
//! `debugPrintModel` is left out, as only a `Trace` statement prints it, and
//! so is the rest of the tracing.

use std::cell::{Ref, RefCell};
use std::collections::{BTreeMap, HashSet};
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::context::cdhashset::CDHashSet;
use crate::context::cdo::CDO;
use crate::expr::metakind::metakind;
use crate::expr::node::Node;
use crate::proof::proof_generator::ProofGenerator;
use crate::proof::trust_node::TrustNode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::ext_theory::{ExtReducedId, ExtTheory, ExtTheoryCallback};
use crate::theory::inference_id::InferenceId;
use crate::theory::inference_manager_buffered::InferenceManagerBuffered;
use crate::theory::lemma_property::LemmaProperty;
use crate::theory::strings::base_solver::BaseSolver;
use crate::theory::strings::core_solver::CoreSolver;
use crate::theory::strings::infer_info::{InferInfo, InferSideEffectProcess};
use crate::theory::strings::inference_manager::InferenceManager;
use crate::theory::strings::sequences_stats::SequencesStatistics;
use crate::theory::strings::solver_state::SolverState;
use crate::theory::strings::strings_rewriter::StringsRewriter;
use crate::theory::strings::term_registry::TermRegistry;
use crate::theory::strings::theory_strings_preprocess::StringsPreprocess;
use crate::theory::strings::theory_strings_utils::utils;
use crate::theory::theory::Effort;
use crate::theory::theory_rewriter::TheoryRewriter;
use crate::theory::theory_state::TheoryState;
use crate::{Assert, DebugUnhandled, Kind};

type NodeSet = CDHashSet<Node>;

/// Non-static information about an extended function t. This information is
/// constructed and used during the check extended function evaluation
/// inference schema.
///
/// In the following, we refer to the "context-dependent simplified form"
/// of a term t to be the result of rewriting t * sigma, where sigma is a
/// derivable substitution in the current context. For example, the
/// context-depdendent simplified form of contains( x++y, "a" ) given
/// sigma = { x -> "" } is contains(y,"a").
#[derive(Clone)]
pub struct ExtfInfoTmp {
    /// If t is (not) str.contains(s, r), then d_ctn[(false)true] contains
    /// the list of terms r, and d_ctnFrom contains the list of terms t that
    /// they come from.
    pub d_ctn: BTreeMap<bool, Vec<Node>>,
    pub d_ctnFrom: BTreeMap<bool, Vec<Node>>,
    /// The constant that t is entailed to be equal to, or null if none
    /// exist.
    pub d_const: Node,
    /// The explanation for why t is equal to its context-dependent
    /// simplified form.
    pub d_initExp: Vec<Node>,
    pub d_exp: Vec<Node>,
    /// This flag is false if t is reduced in the model.
    pub d_modelActive: bool,
}

impl Default for ExtfInfoTmp {
    fn default() -> Self {
        Self {
            d_ctn: BTreeMap::new(),
            d_ctnFrom: BTreeMap::new(),
            d_const: Node::null(),
            d_initExp: Vec::new(),
            d_exp: Vec::new(),
            d_modelActive: true,
        }
    }
}

/// Extended function solver
///
/// This class implements extended function reductions and inference schemas
/// that are based on extended function evaluation.
pub struct ExtfSolver {
    base: EnvObj,
    d_this: Weak<ExtfSolver>,
    /// The solver state object
    d_state: Weak<SolverState>,
    /// The (custom) output channel of the theory of strings
    d_im: Weak<InferenceManager>,
    /// Reference to the term registry of theory of strings
    d_termReg: Weak<TermRegistry>,
    /// The theory rewriter for this theory.
    d_rewriter: Rc<StringsRewriter>,
    /// reference to the base solver, used for certain queries
    d_bsolver: Weak<BaseSolver>,
    /// reference to the core solver, used for certain queries
    d_csolver: Weak<CoreSolver>,
    /// the extended theory object for the theory of strings
    d_extt: Weak<ExtTheory>,
    /// Reference to the statistics for the theory of strings/sequences.
    d_statistics: Rc<SequencesStatistics>,
    /// preprocessing utility, for performing strings reductions
    d_preproc: StringsPreprocess,
    /// Common constants
    d_true: Node,
    d_false: Node,
    /// map extended functions to the above information
    d_extfInfoTmp: RefCell<BTreeMap<Node, ExtfInfoTmp>>,
    /// map from reduced extended functions to their original
    d_extfToOrig: RefCell<BTreeMap<Node, Node>>,
    /// any non-reduced extended functions exist?
    d_hasExtf: CDO<bool>,
    /// extended functions inferences cache
    d_extfInferCache: NodeSet,
    /// The set of extended functions we have sent reduction lemmas for
    d_reduced: NodeSet,
    /// Map from lemmas to the terms they justify the reduction of
    d_reductionWaitingMap: RefCell<BTreeMap<Node, Node>>,
}

impl ExtfSolver {
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        env: &Rc<Env>,
        s: &Weak<SolverState>,
        im: &Weak<InferenceManager>,
        tr: &Rc<TermRegistry>,
        rewriter: &Rc<StringsRewriter>,
        bs: &Weak<BaseSolver>,
        cs: &Weak<CoreSolver>,
        et: &Rc<ExtTheory>,
        statistics: &Rc<SequencesStatistics>,
    ) -> Rc<Self> {
        let base = EnvObj::new(env);
        let d_preproc = StringsPreprocess::new(
            env,
            tr.getSkolemCache(),
            Some(statistics.d_reductions.clone()),
        );
        let d_hasExtf = CDO::new(&base.context(), Some(&false));
        let d_extfInferCache = CDHashSet::new(&base.context());
        let d_reduced = CDHashSet::new(&base.userContext());
        for k in [
            Kind::STRING_SUBSTR,
            Kind::STRING_UPDATE,
            Kind::STRING_INDEXOF,
            Kind::STRING_INDEXOF_RE,
            Kind::STRING_ITOS,
            Kind::STRING_STOI,
            Kind::STRING_REPLACE,
            Kind::STRING_REPLACE_ALL,
            Kind::STRING_REPLACE_RE,
            Kind::STRING_REPLACE_RE_ALL,
            Kind::STRING_CONTAINS,
            Kind::STRING_IN_REGEXP,
            Kind::STRING_LEQ,
            Kind::STRING_TO_CODE,
            Kind::STRING_TO_LOWER,
            Kind::STRING_TO_UPPER,
            Kind::STRING_REV,
            Kind::STRING_UNIT,
            Kind::SEQ_UNIT,
            Kind::SEQ_NTH,
        ] {
            et.addFunctionKind(k);
        }
        let nm = base.nodeManager();
        let d_true = nm.mkConst(&true);
        let d_false = nm.mkConst(&false);
        Rc::new_cyclic(|this: &Weak<ExtfSolver>| Self {
            base,
            d_this: this.clone(),
            d_state: s.clone(),
            d_im: im.clone(),
            d_termReg: Rc::downgrade(tr),
            d_rewriter: rewriter.clone(),
            d_bsolver: bs.clone(),
            d_csolver: cs.clone(),
            d_extt: Rc::downgrade(et),
            d_statistics: statistics.clone(),
            d_preproc,
            d_true,
            d_false,
            d_extfInfoTmp: RefCell::new(BTreeMap::new()),
            d_extfToOrig: RefCell::new(BTreeMap::new()),
            d_hasExtf,
            d_extfInferCache,
            d_reduced,
            d_reductionWaitingMap: RefCell::new(BTreeMap::new()),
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

    fn csolver(&self) -> Rc<CoreSolver> {
        self.d_csolver.get()
    }

    fn extt(&self) -> Rc<ExtTheory> {
        self.d_extt.get()
    }

    /// Determines if n should be reduced based on the effort level.
    fn shouldDoReduction(&self, effort: i32, n: &Node, pol: i32) -> bool {
        if !self.isActiveInModel(n) {
            // n is not active in the model, no need to reduce
            return false;
        }
        // check with negation if requested (only applied to Boolean terms)
        Assert!(n.getType(None).isBoolean() || pol != -1);
        let nn = if pol == -1 { n.notNode() } else { n.clone() };
        if self.d_reduced.contains(&nn) {
            // already sent a reduction lemma
            return false;
        }
        let k = n.getKind();
        // determine if it is the right effort
        if k == Kind::STRING_SUBSTR || (k == Kind::STRING_CONTAINS && pol == 1) {
            // we reduce these semi-eagerly, at effort 1
            return effort == 1;
        } else if k == Kind::STRING_CONTAINS && pol == -1 {
            // negative contains reduces at level 2, or 3 if guessing model
            let reffort = if self
                .base
                .options()
                .borrow()
                .strings()
                .stringModelBasedReduction
            {
                3
            } else {
                2
            };
            return effort == reffort;
        } else if k == Kind::SEQ_UNIT
            || k == Kind::STRING_UNIT
            || k == Kind::STRING_IN_REGEXP
            || k == Kind::STRING_TO_CODE
            || (n.getType(None).isBoolean() && pol == 0)
        {
            // never necessary to reduce seq.unit. str.to_code or str.in_re
            // here. also, we do not reduce str.contains that are
            // preregistered but not asserted (pol=0).
            return false;
        }
        // all other operators reduce at level 2
        effort == 2
    }

    /// do reduction
    ///
    /// This is called when an extended function application n is not able to
    /// be simplified by context-depdendent simplification, and we are
    /// resorting to expanding n to its full semantics via a reduction. This
    /// method sends the reduction lemma for n to the inference manager.
    ///
    /// @param n The term to reduce
    /// @param pol The polarity of n, 1: positive, -1: negative, 0: neither
    fn doReduction(&self, n: &Node, pol: i32) {
        let state = self.state();
        let im = self.im();
        // polarity : 1 true, -1 false, 0 neither
        let k = n.getKind();
        if k == Kind::STRING_CONTAINS && pol == -1 {
            let x = Node::from(&n[0]);
            let s = Node::from(&n[1]);
            let mut lexp: Vec<Node> = Vec::new();
            let lenx = state.getLength(&x, &mut lexp, None);
            let lens = state.getLength(&s, &mut lexp, None);
            // we use an optimized reduction for negative string contains if
            // the lengths are equal
            if state.areEqual(&lenx, &lens) {
                // We can reduce negative contains to a disequality when
                // lengths are equal. In other words, len( x ) = len( s )
                // implies
                //   ~contains( x, s ) reduces to x != s.
                // len( x ) = len( s ) ^ ~contains( x, s ) => x != s
                lexp.push(lenx.eqNode(&lens));
                lexp.push(n.negate());
                let xneqs = x.eqNode(&s).negate();
                im.sendInference(
                    &lexp,
                    &xneqs,
                    InferenceId::STRINGS_CTN_NEG_EQUAL,
                    Some(false),
                    Some(true),
                );
                // this depends on the current assertions, so this
                // inference is context-dependent
                self.extt()
                    .markInactive(n, ExtReducedId::STRINGS_NEG_CTN_DEQ, Some(true));
                return;
            }
        }
        let nn = if pol == -1 { n.notNode() } else { n.clone() };
        if k == Kind::STRING_CONTAINS && pol == 1 {
            // positive contains reduces to a equality
            let termReg = self.termReg();
            let skc = termReg.getSkolemCache();
            let mut eq = utils::eagerReduce(n, skc, termReg.getAlphabetCardinality());
            Assert!(!eq.isNull());
            Assert!(eq.getKind() == Kind::ITE && eq[0] == **n);
            eq = Node::from(&eq[1]);
            let expn: Vec<Node> = vec![n.clone()];
            im.sendInference_noExplain(
                &expn,
                &expn,
                &eq,
                InferenceId::STRINGS_CTN_POS,
                Some(false),
                Some(true),
            );
            // reduced positively
            Assert!(nn == *n);
            self.d_reduced.insert(&nn);
        } else {
            let nm = self.base.nodeManager();
            Assert!(
                k == Kind::STRING_SUBSTR
                    || k == Kind::STRING_UPDATE
                    || k == Kind::STRING_CONTAINS
                    || k == Kind::STRING_INDEXOF
                    || k == Kind::STRING_INDEXOF_RE
                    || k == Kind::STRING_ITOS
                    || k == Kind::STRING_STOI
                    || k == Kind::STRING_REPLACE
                    || k == Kind::STRING_REPLACE_ALL
                    || k == Kind::SEQ_NTH
                    || k == Kind::STRING_REPLACE_RE
                    || k == Kind::STRING_REPLACE_RE_ALL
                    || k == Kind::STRING_LEQ
                    || k == Kind::STRING_TO_LOWER
                    || k == Kind::STRING_TO_UPPER
                    || k == Kind::STRING_REV,
                "Unknown reduction: {:?}",
                k
            );
            let mut new_nodes: Vec<Node> = Vec::new();
            let res = self.d_preproc.simplify(n, &mut new_nodes);
            Assert!(res != *n);
            // If we reduced a Boolean extended function (e.g. str.<=), then n
            // is replaced by a fresh purification skolem standing for a
            // Boolean term. Register it as a Boolean term skolem, so that it
            // is consistently treated as a theory atom (and not as a plain
            // Boolean variable). This matters in incremental mode, where the
            // skolem may be reused as a Boolean term in a term position (e.g.
            // an array element) in a subsequent check-sat: its CNF
            // classification is fixed when its literal is first created here,
            // so it must be registered before that point.
            if res.isVar() && res.getType(None).isBoolean() {
                self.base.env().registerBooleanTermSkolem(&res);
            }
            new_nodes.push(n.eqNode(&res));
            let nnlem = if new_nodes.len() == 1 {
                new_nodes[0].clone()
            } else {
                nm.mkNode(Kind::AND, &new_nodes)
            };
            // in rare case where it rewrites to true, just record it is
            // reduced
            if self.base.rewrite(&nnlem) == self.d_true {
                self.d_reduced.insert(&nn);
            } else {
                let mut ii = InferInfo::new(InferenceId::STRINGS_REDUCTION);
                // ensure that we are called to process the side effects
                let sim: Weak<dyn InferSideEffectProcess> = self.d_this.clone();
                ii.d_sim = Some(sim);
                ii.d_conc = nnlem.clone();
                im.sendInference_ii(&mut ii, Some(true));
                self.d_reductionWaitingMap.borrow_mut().insert(nnlem, nn);
            }
        }
    }

    /// check extended functions evaluation
    ///
    /// This applies "context-dependent simplification" for all active
    /// extended function terms in this SAT context. This infers facts of the
    /// form:
    ///   x = c => f( t1 ... tn ) = c'
    /// where the rewritten form of f( t1...tn ) { x |-> c } is c', and x = c
    /// is a (tuple of) equalities that are asserted in this SAT context, and
    /// f( t1 ... tn ) is a term from this SAT context.
    ///
    /// For more details, this is steps 4 when effort=0 and step 6 when
    /// effort=1 from Strategy 1 in Reynolds et al, "Scaling up DPLL(T) String
    /// Solvers using Context-Dependent Simplification", CAV 2017. When
    /// called with effort=3, we apply context-dependent simplification based
    /// on model values.
    pub fn checkExtfEval(&self, effort: i32) {
        let state = self.state();
        let im = self.im();
        let extt = self.extt();
        let termReg = self.termReg();
        self.d_extfInfoTmp.borrow_mut().clear();
        self.d_extfToOrig.borrow_mut().clear();
        let nm = self.base.nodeManager();
        let mut has_nreduce = false;
        let terms = extt.getActive();
        // the set of terms we have done extf inferences for
        let mut inferProcessed: HashSet<Node> = HashSet::new();
        for n in &terms {
            // Setup information about n, including if it is equal to a
            // constant.
            let mut einfo = self
                .d_extfInfoTmp
                .borrow_mut()
                .remove(n)
                .unwrap_or_default();
            Assert!(einfo.d_exp.is_empty());
            let r = Node::from(&state.getRepresentative(n));
            einfo.d_const = self.bsolver().getConstantEqc(&r);
            // Get the current values of the children of n.
            // Notice that we look up the value of the direct children of n,
            // and not their free variables. In other words, given a term:
            //   t = (str.replace "B" (str.replace x "A" "B") "C")
            // we may build the explanation that:
            //   ((str.replace x "A" "B") = "B") => t = (str.replace "B" "B" "C")
            // instead of basing this on the free variable x:
            //   (x = "A") => t = (str.replace "B" (str.replace "A" "A" "B") "C")
            // Although both allow us to infer t = "C", it is important to use
            // the first kind of inference since it ensures that its subterms
            // have the expected values. Otherwise, we may in rare cases fail to
            // realize that the subterm (str.replace x "A" "B") does not
            // currently have the correct value, say in this example that
            // (str.replace x "A" "B") != "B".
            let mut exp: Vec<Node> = Vec::new();
            let mut schildren: Vec<Node> = Vec::new();
            // seq.unit is parameterized
            if n.getMetaKind() == metakind::PARAMETERIZED {
                schildren.push(n.getOperator());
            }
            let mut schanged = false;
            for nc in n {
                let nc = Node::from(nc);
                let sc = self.getCurrentSubstitutionFor(effort, &nc, &mut exp);
                schanged = schanged || sc != nc;
                schildren.push(sc);
            }
            // If there is information involving the children, attempt to do an
            // inference and/or mark n as reduced.
            let mut reduced = false;
            let mut to_reduce = n.clone();
            if schanged {
                let sn = nm.mkNode(n.getKind(), &schildren);
                einfo.d_initExp.extend_from_slice(&exp);
                einfo.d_exp.extend_from_slice(&exp);
                // inference is rewriting the substituted node
                let nrc = self.base.rewrite(&sn);
                // if rewrites to a constant, then do the inference and mark as
                // reduced
                if nrc.isConst() {
                    // at effort=3, our substitution is from the model, and we
                    // don't do inferences based on the model, instead we check
                    // whether the cosntraint is already equal to its expected
                    // value below.
                    if effort < 3 {
                        extt.markInactive(n, ExtReducedId::STRINGS_SR_CONST, None);
                        let mut exps: Vec<Node> = Vec::new();
                        // The following optimization gets the "symbolic
                        // definition" of an extended term. The symbolic
                        // definition of a term t is a term t' where constants
                        // are replaced by their corresponding proxy variables.
                        // For example, if lsym is a proxy variable for "", then
                        // str.replace( lsym, lsym, lsym ) is the symbolic
                        // definition for str.replace( "", "", "" ). It is
                        // generally better to use symbolic definitions when
                        // doing cd-rewriting for the purpose of minimizing
                        // clauses, e.g. we infer the unit equality:
                        //    str.replace( lsym, lsym, lsym ) == ""
                        // instead of making this inference multiple times:
                        //    x = "" => str.replace( x, x, x ) == ""
                        //    y = "" => str.replace( y, y, y ) == ""
                        // (--strings-infer-sym is always on.)
                        let mut nrs = termReg.getSymbolicDefinition(&sn, &mut exps);
                        if !nrs.isNull() {
                            let nrsr = self.base.rewrite(&nrs);
                            // ensure the symbolic form is not rewritable
                            if nrsr != nrs {
                                // we cannot use the symbolic definition if it
                                // rewrites
                                nrs = Node::null();
                            }
                        }
                        let mut conc = Node::null();
                        if !nrs.isNull() {
                            if !state.areEqual(&nrs, &nrc) {
                                // infer symbolic unit
                                if n.getType(None).isBoolean() {
                                    conc = if nrc == self.d_true {
                                        nrs.clone()
                                    } else {
                                        nrs.negate()
                                    };
                                } else {
                                    conc = nrs.eqNode(&nrc);
                                }
                                einfo.d_exp.clear();
                            }
                        } else if !state.areEqual(n, &nrc) {
                            if n.getType(None).isBoolean() {
                                conc = if nrc == self.d_true {
                                    n.clone()
                                } else {
                                    n.negate()
                                };
                            } else {
                                conc = n.eqNode(&nrc);
                            }
                        }
                        if !conc.isNull() {
                            let inf = if effort == 0 {
                                InferenceId::STRINGS_EXTF
                            } else {
                                InferenceId::STRINGS_EXTF_N
                            };
                            im.sendInference(&einfo.d_exp, &conc, inf, Some(false), Some(true));
                            self.d_statistics.d_cdSimplifications.add(n.getKind());
                        }
                    } else {
                        // check if it is already equal, if so, mark as reduced.
                        // Otherwise, do nothing.
                        if state.areEqual(n, &nrc) {
                            einfo.d_modelActive = false;
                        }
                    }
                    reduced = true;
                } else if effort < 3 {
                    // if this was a predicate which changed after substitution +
                    // rewriting We only do this before models are constructed
                    // (effort<3)
                    if !einfo.d_const.isNull() && nrc.getType(None).isBoolean() && nrc != *n {
                        let pol = einfo.d_const == self.d_true;
                        let nrcAssert = if pol { nrc.clone() } else { nrc.negate() };
                        let nAssert = if pol { n.clone() } else { n.negate() };
                        einfo.d_exp.push(nAssert);
                        // We send inferences internal here, which may help show
                        // unsat. However, we do not make a determination
                        // whether n can be marked reduced since this argument
                        // may be circular: we may infer than n can be reduced
                        // to something else, but that thing may argue that it
                        // can be reduced to n, in theory.
                        let infer = if effort == 0 {
                            InferenceId::STRINGS_EXTF_D
                        } else {
                            InferenceId::STRINGS_EXTF_D_N
                        };
                        im.sendInternalInference(&mut einfo.d_exp, &nrcAssert, infer);
                    }
                    to_reduce = nrc;
                }
            }
            // We must use the original n here to avoid circular justifications
            // for why extended functions are reduced. In particular, n should
            // never be a duplicate of another term considered in the block of
            // code for checkExtfInference below.
            // if not reduced and not processed
            if !reduced && !n.isNull() && !inferProcessed.contains(n) {
                inferProcessed.insert(n.clone());
                // we take to_reduce to be the (partially) reduced version of n,
                // which is justified by the explanation in einfo. We only do
                // this if we are not based on the model (effort<3).
                if effort < 3 {
                    self.checkExtfInference(n, &to_reduce, &mut einfo);
                }
                if extt.isActive(n) && einfo.d_modelActive {
                    has_nreduce = true;
                }
            }
            self.d_extfInfoTmp.borrow_mut().insert(n.clone(), einfo);
            if state.isInConflict() {
                return;
            }
        }
        self.d_hasExtf.set(&has_nreduce);
    }

    /// check extended function inferences
    ///
    /// This function makes additional inferences for n that do not
    /// contribute to its reduction, but may help show a refutation.
    ///
    /// This function is called when the context-depdendent simplified form
    /// of n is nr. The argument "in" is the information object for n. The
    /// argument "effort" has the same meaning as the effort argument of
    /// checkExtfEval.
    fn checkExtfInference(&self, n: &Node, nr: &Node, in_: &mut ExtfInfoTmp) {
        let state = self.state();
        let im = self.im();
        // see if any previous term rewrote to nr, if so, we can conclude that
        // term is equal to n.
        let ito = self.d_extfToOrig.borrow().get(nr).cloned();
        if let Some(no) = ito {
            if !state.areEqual(n, &no) {
                let eitoInitExp = {
                    let info = self.d_extfInfoTmp.borrow();
                    Assert!(info.contains_key(&no));
                    info.get(&no)
                        .map(|e| e.d_initExp.clone())
                        .unwrap_or_default()
                };
                let conc = n.eqNode(&no);
                let mut exp: Vec<Node> = Vec::new();
                exp.extend_from_slice(&in_.d_initExp);
                exp.extend_from_slice(&eitoInitExp);
                im.sendInference(&exp, &conc, InferenceId::STRINGS_EXTF_REW_SAME, None, None);
            }
            return;
        }
        // store that n rewrites to nr
        self.d_extfToOrig.borrow_mut().insert(nr.clone(), n.clone());

        if in_.d_const.isNull() {
            return;
        }
        let nm = self.base.nodeManager();

        // add original to explanation
        if n.getType(None).isBoolean() {
            // if Boolean, it's easy
            in_.d_exp.push(if *in_.d_const.getConst::<bool>() {
                n.clone()
            } else {
                n.negate()
            });
        } else {
            // otherwise, must explain via base node
            let r = Node::from(&state.getRepresentative(n));
            // explain using the base solver
            self.bsolver().explainConstantEqc(n, &r, &mut in_.d_exp);
        }

        // d_extfInferCache stores whether we have made the inferences
        // associated with a node n,
        // this may need to be generalized if multiple inferences apply

        if nr.getKind() == Kind::STRING_CONTAINS {
            Assert!(in_.d_const.isConst());
            let pol = *in_.d_const.getConst::<bool>();
            if (pol && nr[1].getKind() == Kind::STRING_CONCAT)
                || (!pol && nr[0].getKind() == Kind::STRING_CONCAT)
            {
                // If str.contains( x, str.++( y1, ..., yn ) ),
                //   we may infer str.contains( x, y1 ), ..., str.contains( x, yn )
                // The following recognizes two situations related to the
                // above reasoning:
                // (1) If ~str.contains( x, yi ) holds for some i, we are in
                // conflict,
                // (2) If str.contains( x, yj ) already holds for some j, then
                // the term str.contains( x, yj ) is irrelevant since it is
                // satisfied by all models for str.contains( x, str.++( y1, ...,
                // yn ) ).

                // Notice that the dual of the above reasoning also holds, i.e.
                // If ~str.contains( str.++( x1, ..., xn ), y ),
                //   we may infer ~str.contains( x1, y ), ..., ~str.contains( xn, y )
                // This is also handled here.
                if !self.d_extfInferCache.contains(nr) {
                    self.d_extfInferCache.insert(nr);

                    let index = if pol { 1 } else { 0 };
                    let mut children: Vec<Node> = vec![Node::from(&nr[0]), Node::from(&nr[1])];
                    for nrc in &nr[index] {
                        children[index] = Node::from(nrc);
                        let mut conc = nm.mkNode(Kind::STRING_CONTAINS, &children);
                        let pconc = if pol { conc } else { conc.negate() };
                        conc = self.base.rewrite(&pconc);
                        // check if it already (does not) hold
                        if state.hasTerm(&conc) {
                            if state.areEqual(&conc, &self.d_false) {
                                // we are in conflict
                                im.addToExplanation(&conc, &self.d_false, &mut in_.d_exp);
                                im.sendInference(
                                    &in_.d_exp,
                                    &self.d_false,
                                    InferenceId::STRINGS_CTN_DECOMPOSE,
                                    None,
                                    None,
                                );
                                Assert!(state.isInConflict());
                                return;
                            } else if self.extt().hasFunctionKind(conc.getKind()) {
                                // can mark as reduced, since model for n implies
                                // model for conc
                                self.extt().markInactive(
                                    &conc,
                                    ExtReducedId::STRINGS_CTN_DECOMPOSE,
                                    None,
                                );
                            }
                        }
                    }
                }
            } else {
                let nr0 = Node::from(&nr[0]);
                let nr1 = Node::from(&nr[1]);
                let known = self
                    .d_extfInfoTmp
                    .borrow_mut()
                    .entry(nr0.clone())
                    .or_default()
                    .d_ctn
                    .entry(pol)
                    .or_default()
                    .contains(&nr1);
                if !known {
                    // Store s (does not) contains t, since nr = (~)contains( s, t )
                    // holds.
                    let (octn, octnFrom) = {
                        let mut info = self.d_extfInfoTmp.borrow_mut();
                        let e = info.entry(nr0.clone()).or_default();
                        e.d_ctn.entry(pol).or_default().push(nr1.clone());
                        e.d_ctnFrom.entry(pol).or_default().push(n.clone());
                        let opol = !pol;
                        (
                            e.d_ctn.entry(opol).or_default().clone(),
                            e.d_ctnFrom.entry(opol).or_default().clone(),
                        )
                    };
                    // Do transistive closure on contains, e.g.
                    // if contains( s, t ) and ~contains( s, r ), then
                    // ~contains( t, r ).

                    // The following infers new (negative) contains based on the
                    // above reasoning, provided that ~contains( t, r ) does not
                    // already hold in the current context. We test this by
                    // checking that contains( t, r ) is not already asserted
                    // false in the current context. We also handle the case
                    // where contains( t, r ) is equivalent to t = r, in which
                    // case we check that t != r does not already hold in the
                    // current context.

                    // Notice that form of the above inference is enough to find
                    // conflicts purely due to contains predicates. For example,
                    // if we have only positive occurrences of contains, then no
                    // conflicts due to contains predicates are possible and this
                    // schema does nothing. For example, note that
                    // contains( s, t ) and contains( t, r ) implies
                    // contains( s, r ), which we could but choose not to infer.
                    // Instead, we prefer being lazy: only if ~contains( s, r )
                    // appears later do we infer ~contains( t, r ), which
                    // suffices to show a conflict.
                    for i in 0..octn.len() {
                        let onr = &octn[i];
                        let concOrig = if pol {
                            nm.mkNode(Kind::STRING_CONTAINS, (&nr1, onr))
                        } else {
                            nm.mkNode(Kind::STRING_CONTAINS, (onr, &nr1))
                        };
                        let mut conc = self.base.rewrite(&concOrig);
                        // For termination concerns, we only do the inference if
                        // the contains does not rewrite (and thus does not
                        // introduce new terms).
                        if conc == concOrig {
                            let do_infer;
                            conc = conc.negate();
                            let pol2 = conc.getKind() != Kind::NOT;
                            let lit = if pol2 {
                                conc.clone()
                            } else {
                                Node::from(&conc[0])
                            };
                            if lit.getKind() == Kind::EQUAL {
                                do_infer = if pol2 {
                                    !state.areEqual(&lit[0], &lit[1])
                                } else {
                                    !state.areDisequal(&lit[0], &lit[1])
                                };
                            } else {
                                do_infer = !state.areEqual(
                                    &lit,
                                    if pol2 { &self.d_true } else { &self.d_false },
                                );
                            }
                            if do_infer {
                                let mut exp_c: Vec<Node> = Vec::new();
                                exp_c.extend_from_slice(&in_.d_exp);
                                let ofrom = &octnFrom[i];
                                let ofromExp = {
                                    let mut info = self.d_extfInfoTmp.borrow_mut();
                                    Assert!(info.contains_key(ofrom));
                                    info.entry(ofrom.clone()).or_default().d_exp.clone()
                                };
                                exp_c.extend_from_slice(&ofromExp);
                                im.sendInference(
                                    &exp_c,
                                    &conc,
                                    InferenceId::STRINGS_CTN_TRANS,
                                    None,
                                    None,
                                );
                            }
                        }
                    }
                } else {
                    // If we already know that s (does not) contain t, then n
                    // may be redundant. However, we do not mark n as reduced
                    // here, since strings reductions may require dependencies
                    // between extended functions. Marking reduced here could
                    // lead to incorrect models if an extended function is
                    // marked reduced based on an assignment to something that
                    // depends on n.
                }
            }
            return;
        }

        // If it's not a predicate, see if we can solve the equality n = c,
        // where c is the constant that extended term n is equal to.
        let inferEq = nr.eqNode(&in_.d_const);
        let inferEqr = self.base.rewrite(&inferEq);
        let mut inferEqrr = inferEqr.clone();
        if inferEqr.getKind() == Kind::EQUAL {
            // try to use the extended rewriter for equalities
            inferEqrr = self.d_rewriter.rewriteEqualityExt(&inferEqr);
        }
        if inferEqrr != inferEqr {
            inferEqrr = self.base.rewrite(&inferEqrr);
            im.sendInternalInference(&mut in_.d_exp, &inferEqrr, InferenceId::STRINGS_EXTF_EQ_REW);
        }
    }

    /// check extended function reductions
    ///
    /// This adds "reduction" lemmas for each active extended function in
    /// this SAT context. These are generally lemmas of the form:
    ///   F[t1...tn,k] ^ f( t1 ... tn ) = k
    /// where f( t1 ... tn ) is an active extended function, k is a fresh
    /// string variable and F is a formula that constrains k based on the
    /// definition of f.
    ///
    /// For more details, this is step 7 from Strategy 1 in Reynolds et al,
    /// CAV 2017. We stratify this in practice, where calling this with
    /// effort=1 reduces some of the "easier" extended functions, and
    /// effort=2 reduces the rest.
    pub fn checkExtfReductions(&self, e: Effort) {
        let effort = if e == Effort::EFFORT_LAST_CALL { 3 } else { 2 };
        // return value is ignored
        self.checkExtfReductionsInternal(effort);
    }

    /// Check extended function reductions eagerly, which is called at
    /// effort 1.
    pub fn checkExtfReductionsEager(&self) {
        // return value is ignored
        self.checkExtfReductionsInternal(1);
    }

    /// Helper method for checkExtfReductions / maybeHasCandidateModel, returns
    /// true if a reduction lemma was sent.
    fn checkExtfReductionsInternal(&self, effort: i32) -> bool {
        let state = self.state();
        let im = self.im();
        // Notice we don't make a standard call to ExtTheory::doReductions
        // here, since certain optimizations like context-dependent reductions
        // and stratifying effort levels are done in doReduction below.
        // We only have to reduce extended functions that are both relevant
        // and active (see getRelevantActive).
        let extf = self.getRelevantActive();
        for n in &extf {
            Assert!(!state.isInConflict());
            // polarity, 1: positive, -1: negative, 0: neither
            let mut pol = 0;
            if n.getType(None).isBoolean() {
                let rep = state.getRepresentative(n);
                if rep.isConst() {
                    pol = if *rep.getConst::<bool>() { 1 } else { -1 };
                }
            }
            if self.shouldDoReduction(effort, n, pol) {
                self.doReduction(n, pol);
                // we do not mark as inactive, since we may want to evaluate
                if im.hasProcessed() {
                    return true;
                }
            }
        }
        false
    }

    /// get preprocess module
    pub fn getPreprocess(&self) -> &StringsPreprocess {
        &self.d_preproc
    }

    /// Get the current substitution for term n.
    ///
    /// This method returns a term that n is currently equal to in the
    /// current context. It updates exp to contain an explanation of why it
    /// is currently equal to that term.
    ///
    /// The argument effort determines what kind of term to return, either
    /// a constant in the equivalence class of n (effort=0), the normal form
    /// of n (effort=1,2) or the model value of n (effort>=3). The latter is
    /// only valid at LAST_CALL effort. If a term of the above form cannot be
    /// returned, then n itself is returned.
    pub fn getCurrentSubstitutionFor(&self, effort: i32, n: &Node, exp: &mut Vec<Node>) -> Node {
        let state = self.state();
        if effort >= 3 {
            // model values
            let mv = state.getModel().expect("a model").getRepresentative(n);
            return mv;
        }
        let nr = Node::from(&state.getRepresentative(n));
        // if the normal form is available, use it
        if effort >= 1 && n.getType(None).isStringLike() {
            Assert!(effort < 3);
            let csolver = self.csolver();
            let im = self.im();
            // Return self if the normal form has not been computed. This may
            // happen for terms that are not relevant in the current context.
            if !csolver.hasNormalForm(&nr) {
                return n.clone();
            }
            let nfnrBase = csolver.getNormalForm(&nr).d_base.clone();
            let ns;
            if n.getKind() == Kind::STRING_CONCAT && *n != nfnrBase {
                // if the normal base is a term (str.++ t1 t2), and we are a
                // term (str.++ s1 s2), then we explain the normal form
                // concatentation of s1 and s2, instead of explaining
                // (= (str.++ s1 s2) (str.++ t1 t2)) and concatentating the
                // normal form explanation of t1 and t2. This ensures the
                // explanation when taking as a substitution does not have
                // concatentation terms on the LHS of equalities, which can
                // lead to cyclic proof dependencies.
                let mut vec: Vec<Node> = Vec::new();
                for nc in n {
                    let nc = Node::from(nc);
                    let ncr = Node::from(&state.getRepresentative(&nc));
                    Assert!(csolver.hasNormalForm(&ncr));
                    let nfnrcBase = csolver.getNormalForm(&ncr).d_base.clone();
                    let nsc = csolver.getNormalString(&nfnrcBase, exp);
                    im.addToExplanation(&nc, &nfnrcBase, exp);
                    vec.push(nsc);
                }
                let stype = n.getType(None);
                ns = self.termReg().mkNConcat_vec(&vec, &stype);
            } else {
                ns = csolver.getNormalString(&nfnrBase, exp);
                if !nfnrBase.isNull() {
                    im.addToExplanation(n, &nfnrBase, exp);
                }
            }
            return ns;
        }
        // otherwise, we use the best content heuristic
        let bsolver = self.bsolver();
        let mut cexp: Vec<Node> = Vec::new();
        let mut c = bsolver.explainBestContentEqc(n, &nr, &mut cexp);
        if !c.isNull() && n.getKind() == Kind::STRING_CONCAT {
            cexp.clear();
            // Similar to above, if we are a string concatentation, we ask for
            // the best content of each of our children and concatenate them
            // together. We consider the substitution only if at least one
            // child had a best content. This prevents substitutions with
            // concatenation terms on the left hand side, which can lead to
            // cycles in the algorithm that elaborates proofs in very rare
            // cases.
            let mut vec: Vec<Node> = Vec::new();
            for nc in n {
                let nc = Node::from(nc);
                let ncr = Node::from(&state.getRepresentative(&nc));
                let cc = bsolver.explainBestContentEqc(&nc, &ncr, &mut cexp);
                if !cc.isNull() {
                    vec.push(cc);
                } else {
                    // otherwise keep the same
                    vec.push(nc);
                }
            }
            let stype = n.getType(None);
            c = self.termReg().mkNConcat_vec(&vec, &stype);
        }
        if !c.isNull() {
            exp.extend_from_slice(&cexp);
            return c;
        }
        n.clone()
    }

    /// get mapping from extended functions to their information
    ///
    /// This information is valid during a full effort check after a call to
    /// checkExtfEval.
    pub fn getInfo(&self) -> Ref<'_, BTreeMap<Node, ExtfInfoTmp>> {
        self.d_extfInfoTmp.borrow()
    }

    /// Are there any active extended functions?
    pub fn hasExtendedFunctions(&self) -> bool {
        *self.d_hasExtf.get()
    }

    /// Get the function applications of kind k that are active in the
    /// current context (see ExtTheory::getActive).
    pub fn getActive(&self, k: Kind) -> Vec<Node> {
        self.extt().getActive_kind(k)
    }

    /// Return true if n is not marked as reduced in the model. A term is
    /// marked as reduced in the model if it is already satisfied by the
    /// current candidate model.
    pub fn isActiveInModel(&self, n: &Node) -> bool {
        match self.d_extfInfoTmp.borrow().get(n) {
            None => {
                DebugUnhandled!("isActiveInModel: Expected extf info for {:?}", n);
                true
            }
            Some(it) => it.d_modelActive,
        }
    }

    /// Get the relevant active extended function terms, those that are both
    /// relevant in the current context (TermRegistry::getRelevantTermSet)
    /// and active (ExtTheory::getActive).
    pub fn getRelevantActive(&self) -> Vec<Node> {
        // get the relevant term set
        let extf = self.extt().getActive();
        let termReg = self.termReg();
        let relevantTerms = termReg.getRelevantTermSet();

        let mut res: Vec<Node> = Vec::new();
        for n in extf {
            if !relevantTerms.contains(&n) {
                // not relevant
                continue;
            }
            res.push(n);
        }
        res
    }

    /// Return true if the extended function n has been reduced (via a
    /// reduction lemma) in this user context.
    pub fn isReduced(&self, n: &Node) -> bool {
        self.d_reduced.contains(n)
    }

    /// Mark that the extended function n has been reduced.
    pub fn markReduced(&self, n: &Node) {
        self.d_reduced.insert(n);
    }
}

impl InferSideEffectProcess for ExtfSolver {
    /// Called when ii is ready to be processed as a fact
    fn processFact(&self, ii: &InferInfo, pg: &mut Option<Rc<dyn ProofGenerator>>) {
        // process it with the inference manager
        self.im().processFact(ii, pg);
    }

    /// Called when ii is ready to be processed as a lemma
    fn processLemma(&self, ii: &InferInfo, p: &mut LemmaProperty) -> TrustNode {
        // if this was the reduction lemma for a term, mark it reduced now
        let it = self.d_reductionWaitingMap.borrow_mut().remove(&ii.d_conc);
        if let Some(it) = it {
            self.d_reduced.insert(&it);
        }
        // now process it with the inference manager
        self.im().processLemma(ii, p)
    }
}

/// Callback for the extended theory of strings
#[derive(Default)]
pub struct StringsExtfCallback {
    /// The extended function solver
    pub d_esolver: RefCell<Option<Weak<ExtfSolver>>>,
}

impl ExtTheoryCallback for StringsExtfCallback {
    /// Get current substitution based on the solver state
    fn getCurrentSubstitution(
        &self,
        effort: i32,
        vars: &[Node],
        subs: &mut Vec<Node>,
        exp: &mut BTreeMap<Node, Vec<Node>>,
    ) -> bool {
        let esolver = self
            .d_esolver
            .borrow()
            .as_ref()
            .map(Pointer::get)
            .expect("an extended function solver");
        for v in vars {
            let s = esolver.getCurrentSubstitutionFor(effort, v, exp.entry(v.clone()).or_default());
            subs.push(s);
        }
        true
    }
}
