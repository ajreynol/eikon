//! Port of src/theory/strings/theory_strings.{h,cpp}.
//!
//! Theory of strings.
//!
//! TheoryStrings owns its statistics, state, term registry, entailment
//! utilities, rewriter, solvers, extended theory, inference manager, proof
//! checker and notification class, as in cvc5; those that others point to
//! are in `Rc`s, and they point to each other with `Weak`s (docs/porting.md,
//! "Mutual references"). The inference manager is made with a `Weak` to the
//! extended theory, which is made after it (`ExtTheory::new_with`).
//!
//! What safe mode cannot reach is left out (docs/porting.md, "Safe mode
//! decides the scope"):
//! - The array solver (`d_asolver`) and what reads it: `--seq-array` is
//!   expert and nothing sets it, so it is `none`. Gone with it are the steps
//!   of the array solver in `runInferStep`, the branch of
//!   `collectModelInfoType` that builds a value from the write model, and
//!   what only that branch uses: `SortSeqIndex`, `mkSkeletonFromBase` and
//!   `d_strGapModelCounter`.
//! - Regular expression elimination (`d_regexp_elim`, and its branch of
//!   `ppRewrite`): the safe build refuses `--re-elim`, which does not support
//!   proofs, and nothing sets it.
//! - The registration of subterms in `notifyFact` and `notifySharedTerm`,
//!   which is done only when `--strings-eager-reg` is off; it is expert and
//!   nothing sets it.
//! - The steps that the strategy never adds: `CHECK_REGISTER_TERMS_NF`
//!   (docs/cvc5-changes.md, "Code that nothing reaches") and
//!   `CHECK_MEMBERSHIP_EAGER` (strategy.rs).
//! - `--strings-rec-arith-approx` is expert and off, so the arithmetic
//!   entailment is made without a rewriter.
//!
//! `d_zero`, `d_neg_one`, `d_true` and `d_false`, which nothing reads, are
//! left out. `debugPrintStringsEqc` and the rest of the tracing are left
//! out, as the safe build does not trace.

use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::expr::bound_var_id::BoundVarId;
use crate::expr::kind::kindToTheoryId;
use crate::expr::node::{Node, TNode};
use crate::expr::node_trie::TNodeTrie;
use crate::expr::node_trie_algorithm::nodeTriePathPairProcess;
use crate::expr::sequence::Sequence;
use crate::expr::skolem_manager::SkolemManager;
use crate::expr::type_node::TypeNode;
use crate::printer::smt2::smt2_printer::Smt2Printer;
use crate::proof::proof_generator::ProofGenerator;
use crate::proof::proof_rule_checker::ProofRuleChecker;
use crate::proof::trust_id::TrustId;
use crate::proof::trust_node::TrustNode;
use crate::proof::trust_proof_generator::TrustProofGenerator;
use crate::smt::env::Env;
use crate::smt::logic_exception::LogicException;
use crate::theory::care_pair_argument_callback::CarePairArgumentCallback;
use crate::theory::decision_manager::{StrategyId, StrategyScope};
use crate::theory::ee_setup_info::EeSetupInfo;
use crate::theory::ext_theory::{ExtTheory, ExtTheoryCallback};
use crate::theory::inference_id::InferenceId;
use crate::theory::inference_manager_buffered::InferenceManagerBuffered;
use crate::theory::output_channel::OutputChannel;
use crate::theory::skolem_lemma::SkolemLemma;
use crate::theory::strings::arith_entail::ArithEntail;
use crate::theory::strings::base_solver::BaseSolver;
use crate::theory::strings::code_point_solver::CodePointSolver;
use crate::theory::strings::core_solver::CoreSolver;
use crate::theory::strings::eager_solver::EagerSolver;
use crate::theory::strings::extf_solver::{ExtfSolver, StringsExtfCallback};
use crate::theory::strings::infer_info::InferInfo;
use crate::theory::strings::inference_manager::InferenceManager;
use crate::theory::strings::model_cons::ModelCons;
use crate::theory::strings::model_cons_default::ModelConsDefault;
use crate::theory::strings::proof_checker::StringProofRuleChecker;
use crate::theory::strings::regexp_solver::RegExpSolver;
use crate::theory::strings::sequences_stats::SequencesStatistics;
use crate::theory::strings::solver_state::SolverState;
use crate::theory::strings::strategy::{InferStep, Strategy};
use crate::theory::strings::strings_entail::StringsEntail;
use crate::theory::strings::strings_fmf::StringsFmf;
use crate::theory::strings::strings_rewriter::StringsRewriter;
use crate::theory::strings::term_registry::TermRegistry;
use crate::theory::strings::theory_strings_utils::utils;
use crate::theory::strings::type_enumerator::SEnumLenSet;
use crate::theory::theory::{Effort, Theory, Theory_data};
use crate::theory::theory_engine::TheoryClass;
use crate::theory::theory_id::{THEORY_STRINGS, TheoryId};
use crate::theory::theory_inference_manager::TheoryInferenceManager;
use crate::theory::theory_model::TheoryModel;
use crate::theory::theory_rewriter::TheoryRewriter;
use crate::theory::theory_state::TheoryState;
use crate::theory::type_enumerator::TypeEnumeratorProperties;
use crate::theory::uf::equality_engine_notify::EqualityEngineNotify;
use crate::theory::valuation::Valuation;
use crate::util::hash::HashSet;
use crate::util::string::String;
use crate::{AlwaysAssert, Assert, Kind, ProofRewriteRule, Rational, Unreachable, stream, throw};

/// NotifyClass for equality engine
pub struct NotifyClass {
    /// The theory of strings object to notify
    d_str: Weak<TheoryStrings>,
}

impl NotifyClass {
    pub fn new(ts: &Weak<TheoryStrings>) -> Self {
        Self { d_str: ts.clone() }
    }
}

/// A theory solver for strings. At a high level, the solver implements
/// techniques described in:
/// - Liang et al, CAV 2014,
/// - Reynolds et al, CAV 2017,
/// - Reynolds et al, IJCAR 2020.
///
/// Its rewriter is described in:
/// - Reynolds et al, CAV 2019.
pub struct TheoryStrings {
    base: Theory_data,
    /// Commonly used constants
    d_one: Node,
    /// The notify class
    d_notify: Rc<NotifyClass>,
    /// Statistics for the theory of strings/sequences. All statistics for
    /// these theories is collected in this object.
    d_statistics: Rc<SequencesStatistics>,
    /// The solver state object
    d_state: Rc<SolverState>,
    /// The term registry for this theory
    d_termReg: Rc<TermRegistry>,
    /// An arithmetic entailment utility
    // eikon: owned here, and read through the rewriter's `Rc`s.
    #[allow(dead_code)]
    d_arithEntail: Rc<ArithEntail>,
    /// A string entailment utility
    #[allow(dead_code)]
    d_strEntail: Rc<StringsEntail>,
    /// The theory rewriter for this theory.
    d_rewriter: Rc<StringsRewriter>,
    /// The eager solver
    d_eagerSolver: Option<EagerSolver>,
    /// The extended theory callback
    // eikon: owned here, and read through the extended theory's `Weak`.
    #[allow(dead_code)]
    d_extTheoryCb: Rc<StringsExtfCallback>,
    /// The (custom) output channel of the theory of strings
    d_im: Rc<InferenceManager>,
    /// Extended theory, responsible for context-dependent simplification.
    d_extTheory: Rc<ExtTheory>,
    /// The proof rule checker
    d_checker: Rc<StringProofRuleChecker>,
    /// The base solver, responsible for reasoning about congruent terms and
    /// inferring constants for equivalence classes.
    d_bsolver: Rc<BaseSolver>,
    /// The core solver, responsible for reasoning about string concatenation
    /// with length constraints.
    d_csolver: Rc<CoreSolver>,
    /// Extended function solver, responsible for reductions and
    /// simplifications involving extended string functions.
    d_esolver: Rc<ExtfSolver>,
    /// Code point solver
    d_psolver: CodePointSolver,
    /// regular expression solver module
    d_rsolver: RegExpSolver,
    /// Strings finite model finding decision strategy
    d_stringsFmf: StringsFmf,
    /// Model constructor (default)
    d_mcd: Rc<ModelConsDefault>,
    /// The representation of the strategy
    d_strat: Strategy,
    /// For model building, a counter on the number of abstract witness terms
    /// we have built, so that unique debug names can be assigned.
    d_absModelCounter: Cell<usize>,
    /// The care pair argument callback, used for theory combination
    d_cpacb: CarePairArgumentCallback,
    /// For proof of ppStaticRewrite
    d_psrewPg: Option<Rc<dyn ProofGenerator>>,
}

impl TheoryStrings {
    pub fn new(env: &Rc<Env>, out: &Rc<dyn OutputChannel>, valuation: Valuation) -> Rc<Self> {
        Rc::new_cyclic(|this: &Weak<TheoryStrings>| {
            let base = Theory_data::new(THEORY_STRINGS, env, out, &valuation, None);
            let eo = &base.base;
            let nm = env.getNodeManager();
            let rr = env.getRewriter();
            let theory: Weak<dyn Theory> = this.clone();
            let d_notify = Rc::new(NotifyClass::new(this));
            let d_statistics = Rc::new(SequencesStatistics::new(&eo.statisticsRegistry()));
            let d_state = Rc::new(SolverState::new(env, &valuation));
            let state = Rc::downgrade(&d_state);
            let d_termReg = Rc::new(TermRegistry::new(env, &theory, &state));
            let termReg = Rc::downgrade(&d_termReg);
            // eikon: --strings-rec-arith-approx is expert and off, so the
            // arithmetic entailment has no rewriter (see the header).
            let d_arithEntail = Rc::new(ArithEntail::new(&nm, None, Some(false)));
            let d_strEntail = Rc::new(StringsEntail::new(Some(&rr), &d_arithEntail));
            let d_rewriter = Rc::new(StringsRewriter::new(
                &nm,
                &d_arithEntail,
                &d_strEntail,
                Some(d_statistics.d_rewrites.clone()),
                Some(d_termReg.getAlphabetCardinality()),
            ));
            let d_eagerSolver = if eo.options().borrow().strings().stringEagerSolver {
                Some(EagerSolver::new(env, &state))
            } else {
                None
            };
            let d_extTheoryCb = Rc::new(StringsExtfCallback::default());
            let extTheoryCb: Weak<dyn ExtTheoryCallback> =
                Rc::downgrade(&d_extTheoryCb) as Weak<dyn ExtTheoryCallback>;
            // the inference manager, made before the extended theory, with a
            // `Weak` to it
            let mut d_im: Option<Rc<InferenceManager>> = None;
            let d_extTheory = ExtTheory::new_with(env, &extTheoryCb, |extTheory| {
                let im =
                    InferenceManager::new(env, &theory, &state, &termReg, extTheory, &d_statistics);
                let imw: Weak<dyn TheoryInferenceManager> =
                    Rc::downgrade(&im) as Weak<dyn TheoryInferenceManager>;
                d_im = Some(im);
                imw
            });
            let d_im = d_im.expect("the inference manager is made with the extended theory");
            let im = Rc::downgrade(&d_im);
            // the checker depends on the cardinality of the alphabet
            let d_checker = Rc::new(StringProofRuleChecker::new(
                &nm,
                d_termReg.getAlphabetCardinality(),
            ));
            let d_bsolver = Rc::new(BaseSolver::new(env, &state, &im, &termReg));
            let bsolver = Rc::downgrade(&d_bsolver);
            let d_csolver = CoreSolver::new(env, &state, &im, &termReg, &bsolver);
            let csolver = Rc::downgrade(&d_csolver);
            let d_esolver = ExtfSolver::new(
                env,
                &state,
                &im,
                &d_termReg,
                &d_rewriter,
                &bsolver,
                &csolver,
                &d_extTheory,
                &d_statistics,
            );
            let esolver = Rc::downgrade(&d_esolver);
            let d_psolver = CodePointSolver::new(env, &state, &im, &termReg, &bsolver, &csolver);
            let d_rsolver = RegExpSolver::new(
                env,
                &state,
                &im,
                &d_termReg,
                &csolver,
                &esolver,
                &d_statistics,
            );
            let d_stringsFmf = StringsFmf::new(env, &valuation, &termReg);
            let d_mcd = Rc::new(ModelConsDefault::new(env, &state, &csolver));
            let d_strat = Strategy::new(env);
            let d_cpacb = CarePairArgumentCallback::new(&theory);
            let d_psrewPg: Option<Rc<dyn ProofGenerator>> = if env.isTheoryProofProducing() {
                let pnm = env.getProofNodeManager().expect("a proof node manager");
                Some(Rc::new(TrustProofGenerator::new(
                    &pnm,
                    TrustId::STRINGS_PP_STATIC_REWRITE,
                    &[],
                )))
            } else {
                None
            };

            d_termReg.finishInit(&im);

            let d_one = nm.mkConstInt(&Rational::from(1));

            // set up the extended function callback
            *d_extTheoryCb.d_esolver.borrow_mut() = Some(esolver);

            // use the state object as the official theory state
            base.setTheoryState(state as Weak<dyn TheoryState>);
            // use the inference manager as the official inference manager
            base.setInferenceManager(im as Weak<dyn TheoryInferenceManager>);
            Self {
                base,
                d_one,
                d_notify,
                d_statistics,
                d_state,
                d_termReg,
                d_arithEntail,
                d_strEntail,
                d_rewriter,
                d_eagerSolver,
                d_extTheoryCb,
                d_im,
                d_extTheory,
                d_checker,
                d_bsolver,
                d_csolver,
                d_esolver,
                d_psolver,
                d_rsolver,
                d_stringsFmf,
                d_mcd,
                d_strat,
                d_absModelCounter: Cell::new(0),
                d_cpacb,
                d_psrewPg,
            }
        })
    }

    /// propagate method
    pub fn propagateLit(&self, literal: &TNode) -> bool {
        if self.d_state.hasPendingConflict() {
            // pending conflict also implies we are done
            return false;
        }
        self.d_im.propagateLit(literal)
    }

    /// Conflict when merging two constants
    pub fn conflict(&self, a: &TNode, b: &TNode) {
        if self.d_state.isInConflict() {
            // already in conflict
            return;
        }
        self.d_im.conflictEqConstantMerge(a, b);
        self.d_statistics.d_conflictsEqEngine.inc();
    }

    /// called when a new equivalence class is created
    pub fn eqNotifyNewClass(&self, t: &TNode) {
        let k = t.getKind();
        if k == Kind::STRING_LENGTH || k == Kind::STRING_TO_CODE {
            let ee = self
                .d_state
                .getEqualityEngine()
                .expect("an equality engine");
            let r = Node::from(&ee.getRepresentative(&t[0]));
            let ei = self
                .d_state
                .getOrMakeEqcInfo(&r, None)
                .expect("the information of an equivalence class it makes");
            if k == Kind::STRING_LENGTH {
                ei.d_lengthTerm.set(&Node::from(t));
            } else {
                ei.d_codeTerm.set(&Node::from(&t[0]));
            }
        }
        if let Some(eagerSolver) = &self.d_eagerSolver {
            eagerSolver.eqNotifyNewClass(t);
        }
    }

    /// Called just after the merge of two equivalence classes
    pub fn eqNotifyMerge(&self, t1: &TNode, t2: &TNode) {
        let Some(e2) = self.d_state.getOrMakeEqcInfo(&Node::from(t2), Some(false)) else {
            return;
        };
        // always create it if e2 was non-null
        let e1 = self
            .d_state
            .getOrMakeEqcInfo(&Node::from(t1), None)
            .expect("the information of an equivalence class it makes");

        if let Some(eagerSolver) = &self.d_eagerSolver {
            eagerSolver.eqNotifyMerge(&e1, t1, &e2, t2);
        }

        // add information from e2 to e1
        let lengthTerm = e2.d_lengthTerm.get().clone();
        if !lengthTerm.isNull() {
            e1.d_lengthTerm.set(&lengthTerm);
        }
        let codeTerm = e2.d_codeTerm.get().clone();
        if !codeTerm.isNull() {
            e1.d_codeTerm.set(&codeTerm);
        }
        let cardinalityLemK = *e2.d_cardinalityLemK.get();
        if cardinalityLemK > *e1.d_cardinalityLemK.get() {
            e1.d_cardinalityLemK.set(&cardinalityLemK);
        }
        let normalizedLength = e2.d_normalizedLength.get().clone();
        if !normalizedLength.isNull() {
            e1.d_normalizedLength.set(&normalizedLength);
        }
    }

    /// Collect model info for type tn
    ///
    /// Assigns model values (in m) to all relevant terms of the string-like
    /// type tn in the current context, which are stored in repSet[tn].
    ///
    /// @param tn The type to compute model values for
    /// @param toProcess Remaining types to compute model values for
    /// @param repSet A map of types to representatives of
    /// the equivalence classes of the given type
    /// @return false if a conflict is discovered while doing this assignment.
    #[allow(clippy::cmp_owned)]
    fn collectModelInfoType(
        &self,
        tn: &TypeNode,
        toProcess: &mut HashSet<TypeNode>,
        repSet: &BTreeMap<TypeNode, HashSet<Node>>,
        m: &dyn TheoryModel,
    ) -> bool {
        // Make sure that the model values for the element type of sequences
        // are computed first
        if tn.isSequence() && tn.getSequenceElementType().isSequence() {
            let tnElem = tn.getSequenceElementType();
            if toProcess.contains(&tnElem)
                && !self.collectModelInfoType(&tnElem, toProcess, repSet, m)
            {
                return false;
            }
        }
        toProcess.remove(tn);

        // the enumerators for model values must respect the alphabet
        let tep = Rc::new(TypeEnumeratorProperties::new(
            false,
            self.d_termReg.getAlphabetCardinality(),
        ));
        let mut sels = SEnumLenSet::new(Some(&tep));
        let mc = self
            .d_state
            .getModelConstructor()
            .expect("a model constructor");
        // get partition of strings of equal lengths for the representatives
        // of the current type
        let mut col: Vec<Vec<Node>> = Vec::new();
        let mut lts: Vec<Node> = Vec::new();
        let repVec: Vec<Node> = repSet[tn].iter().cloned().collect();
        mc.separateByLength(m, &repVec, &mut col, &mut lts);
        Assert!(col.len() == lts.len());
        // indices in col that have lengths that are too big to represent
        let mut oobIndices: std::collections::HashSet<usize> = std::collections::HashSet::new();

        let nm = self.base.base.nodeManager();
        let mee = m.getEqualityEngine().expect("the model's equality engine");
        let maxLength = self
            .base
            .base
            .options()
            .borrow()
            .strings()
            .stringsModelMaxLength;
        let mut processed: BTreeMap<Node, Node> = BTreeMap::new();
        // step 1 : get all values for known lengths
        let mut lts_values: Vec<Node> = Vec::new();
        // mapping from lengths used to the index in col that used that length
        let mut values_used: BTreeMap<usize, usize> = BTreeMap::new();
        // A list of pairs of indices in col that used the same length term. We
        // use this as candidates to add length splitting on below
        // (STRINGS_CMI_SPLIT), which is used as a safeguard when model
        // construction fails unexpectedly by running out of values.
        let mut len_splits: Vec<(usize, usize)> = Vec::new();
        for (i, len_value) in lts.iter().enumerate() {
            if len_value.isNull() {
                lts_values.push(Node::null());
            } else if *len_value.getConst::<Rational>() > maxLength {
                // note that we give a warning instead of throwing logic
                // exception if we cannot construct the string, these are then
                // assigned witness terms below
                // eikon: cvc5's warning also names the option
                // --strings-model-max-len, which the safe build refuses
                // (docs/cvc5-changes.md, "A warning names an option that safe
                // mode refuses").
                let warning = self.base.base.warning();
                stream!(
                    &mut *warning.borrow_mut(),
                    format!(
                        "The model was computed to have strings of length {}. We only allow \
                         strings up to length {}\n",
                        len_value.toString(),
                        maxLength
                    )
                    .as_str()
                );
                oobIndices.insert(i);
                lts_values.push(len_value.clone());
            } else {
                let lvalue = len_value
                    .getConst::<Rational>()
                    .getNumerator()
                    .toUnsignedInt() as usize;
                match values_used.get(&lvalue) {
                    None => {
                        values_used.insert(lvalue, i);
                    }
                    Some(&j) => {
                        len_splits.push((i, j));
                    }
                }
                lts_values.push(len_value.clone());
            }
        }
        ////step 2 : assign arbitrary values for unknown lengths?
        // confirmed by calculus invariant, see paper
        let mut pure_eq_assign: BTreeMap<Node, Node> = BTreeMap::new();
        // eikon: no connected sequences, as there is no array solver (see the
        // header).
        // step 3 : assign values to equivalence classes that are pure
        // variables
        for i in 0..col.len() {
            let wasOob = oobIndices.contains(&i);
            let mut pure_eq: Vec<Node> = Vec::new();
            let mut lenValue = lts_values[i].clone();
            for eqc in &col[i] {
                // check if col[i][j] has only variables
                if eqc.isConst() {
                    processed.insert(eqc.clone(), eqc.clone());
                    // Make sure that constants are asserted to the theory
                    // model that we are building. It is possible that new
                    // constants were introduced by the eager evaluation in
                    // the equality engine. These terms are missing in the
                    // term set and, as a result, are skipped when the
                    // equality engine is asserted to the theory model.
                    mee.addTerm(eqc);

                    // For sequences constants, also add the elements
                    // (expanding elements as necessary)
                    if eqc.getType(None).isSequence() {
                        let mut visit: Vec<Node> = eqc.getConst::<Sequence>().getVec().clone();
                        let mut j = 0;
                        while j < visit.len() {
                            let se = visit[j].clone();
                            Assert!(se.isConst());
                            if se.getType(None).isSequence() {
                                let selems = se.getConst::<Sequence>().getVec().clone();
                                visit.extend(selems);
                            }
                            mee.addTerm(&se);
                            j += 1;
                        }
                    }
                    continue;
                }
                let nfe = mc.getNormalForm(eqc);
                if nfe.len() != 1 {
                    // will be assigned via a concatenation of normal form eqc
                    continue;
                }
                // check if the length is too big to represent
                if wasOob {
                    processed.insert(eqc.clone(), eqc.clone());
                    Assert!(!lenValue.isNull() && lenValue.isConst());
                    // make the abstract value (witness ((x String)) (=
                    // (str.len x) lenValue))
                    let w = utils::mkAbstractStringValueForLength(
                        eqc,
                        &lenValue,
                        self.d_absModelCounter.get(),
                    );
                    self.d_absModelCounter.set(self.d_absModelCounter.get() + 1);
                    if !m.assertEquality(eqc, &w, true) {
                        Unreachable!(
                            "TheoryStrings::collectModelInfoType: Inconsistent abstract equality"
                        );
                    }
                    continue;
                }
                // ensure we have decided on length value at this point
                if lenValue.isNull() {
                    // start with length two (other lengths have special
                    // precendence)
                    let mut lvalue: usize = 2;
                    while values_used.contains_key(&lvalue) {
                        lvalue += 1;
                    }
                    lenValue = nm.mkConstInt(&Rational::from(lvalue as u64));
                    values_used.insert(lvalue, i);
                }
                // is it an equivalence class with a seq.unit term?
                let mut assignedValue = Node::null();
                if nfe[0].getKind() == Kind::STRING_UNIT {
                    // str.unit is applied to integers, where we are guaranteed
                    // the model exists. We preempitively get the model value
                    // here, so that we avoid repeated model values for
                    // strings.
                    let val = self.getValuation().getCandidateModelValue(&nfe[0][0]);
                    assignedValue = utils::mkUnit(&eqc.getType(None), &val);
                    assignedValue = self.base.base.rewrite(&assignedValue);
                } else if nfe[0].getKind() == Kind::SEQ_UNIT {
                    if nfe[0][0].getType(None).isStringLike() {
                        // By this point, we should have assigned model values
                        // for the elements of this sequence type because of
                        // the check in the beginning of this method
                        let argVal = m.getRepresentative(&nfe[0][0]);
                        Assert!(nfe[0].getKind() == Kind::SEQ_UNIT);
                        assignedValue = utils::mkUnit(&eqc.getType(None), &argVal);
                    } else {
                        // Otherwise, we use the term itself. We cannot get the
                        // model value of this term, since it might not be
                        // available yet, as it may belong to a theory that has
                        // not built its model yet. Hence, we assign a
                        // (non-constant) skeleton (seq.unit argVal).
                        assignedValue = nfe[0].clone();
                    }
                    assignedValue = self.base.base.rewrite(&assignedValue);
                } else if self.d_termReg.hasStringCode() && lenValue == self.d_one {
                    // It has a code and the length of these equivalence
                    // classes are one. Note this code is solely for strings,
                    // not sequences.
                    if let Some(eip) = self.d_state.getOrMakeEqcInfo(eqc, Some(false)) {
                        let codeTerm = eip.d_codeTerm.get().clone();
                        if !codeTerm.isNull() {
                            // its value must be equal to its code
                            let ct = nm.mkNode(Kind::STRING_TO_CODE, &codeTerm);
                            let ctv = self.getValuation().getCandidateModelValue(&ct);
                            let cvalue = ctv.getConst::<Rational>().getNumerator().toUnsignedInt();
                            assignedValue = nm.mkConst(&String::new(vec![cvalue]));
                        }
                    }
                }
                // eikon: no write model, as there is no array solver (see the
                // header).
                if !assignedValue.isNull() {
                    pure_eq_assign.insert(eqc.clone(), assignedValue.clone());
                    mee.addTerm(&assignedValue);
                }
                pure_eq.push(eqc.clone());
            }

            // assign a new length if necessary
            if !pure_eq.is_empty() {
                // use type enumerator
                Assert!(
                    *lenValue.getConst::<Rational>() <= Rational::from(String::maxSize() as u64),
                    "Exceeded UINT32_MAX in string model"
                );
                let currLen = lenValue
                    .getConst::<Rational>()
                    .getNumerator()
                    .toUnsignedInt();
                let sel = sels.getEnumerator(currLen as usize, tn);
                for eqc in &pure_eq {
                    let c = match pure_eq_assign.get(eqc) {
                        Some(c) => c.clone(),
                        None => loop {
                            if sel.isFinished() {
                                // We are in a case where model construction is
                                // impossible due to an insufficient number of
                                // constants of a given length.

                                // Consider an integer equivalence class E whose
                                // value is assigned n in the model. Let
                                // { S_1, ..., S_m } be the set of string
                                // equivalence classes such that len( x ) is a
                                // member of E for some member x of each class
                                // S1, ...,Sm. Since our calculus is saturated
                                // with respect to cardinality inference (see
                                // Liang et al, Figure 6, CAV 2014), we have that
                                // m <= A^n, where A is the cardinality of our
                                // alphabet.

                                // Now, consider the case where there exists two
                                // integer equivalence classes E1 and E2 that are
                                // assigned n, and moreover we did not received
                                // notification from arithmetic that E1 = E2.
                                // This typically should never happen, but assume
                                // in the following that it does.

                                // Now, it may be the case that there are string
                                // equivalence classes { S_1, ..., S_m1 } whose
                                // lengths are in E1, and classes
                                // { S'_1, ..., S'_m2 } whose lengths are in E2,
                                // where m1 + m2 > A^n. In this case, we have
                                // insufficient strings to assign to
                                // { S_1, ..., S_m1, S'_1, ..., S'_m2 }. If this
                                // happens, we add a split on
                                // len( u1 ) = len( u2 ) for some len( u1 ) in
                                // E1, len( u2 ) in E2. We do this for each pair
                                // of integer equivalence classes that are
                                // assigned to the same value in the model.
                                AlwaysAssert!(!len_splits.is_empty());
                                for sl in &len_splits {
                                    // ensure we use proxy variables or else the
                                    // split may be rewritten away
                                    let k1 = col[sl.0][0].clone();
                                    let kp1 = self.d_termReg.getProxyVariableFor(&k1);
                                    let k2 = col[sl.1][0].clone();
                                    let kp2 = self.d_termReg.getProxyVariableFor(&k2);
                                    let s1 = nm.mkNode(
                                        Kind::STRING_LENGTH,
                                        if kp1.isNull() { &k1 } else { &kp1 },
                                    );
                                    let s2 = nm.mkNode(
                                        Kind::STRING_LENGTH,
                                        if kp2.isNull() { &k2 } else { &kp2 },
                                    );
                                    let eq = s1.eqNode(&s2);
                                    let spl = nm.mkNode(Kind::OR, (&eq, &eq.negate()));
                                    self.d_im.lemma(&spl, InferenceId::STRINGS_CMI_SPLIT, None);
                                }
                                // we added a lemma, so can return here
                                return false;
                            }
                            let mut c = sel.getCurrent();
                            // if we are a sequence with infinite element type
                            if tn.isSequence()
                                && !self
                                    .base
                                    .base
                                    .env()
                                    .isFiniteType(&tn.getSequenceElementType())
                            {
                                // Make a skeleton instead.
                                c = self.mkSkeletonFor(&c);
                            }
                            // increment
                            sel.increment();
                            if !m.hasTerm(&c) {
                                break c;
                            }
                        },
                    };
                    processed.insert(eqc.clone(), c.clone());
                    if !m.assertEquality(eqc, &c, true) {
                        // this should never happen due to the model soundness
                        // argument for strings
                        Unreachable!("TheoryStrings::collectModelInfoType: Inconsistent equality");
                    }
                }
            }
        }
        // step 4 : assign constants to all other equivalence classes
        for rn in &repVec {
            if processed.contains_key(rn) {
                continue;
            }

            let nf = mc.getNormalForm(rn);
            let mut nc: Vec<Node> = Vec::new();
            for n in &nf {
                let r = Node::from(&self.d_state.getRepresentative(n));
                Assert!(r.isConst() || processed.contains_key(&r));
                nc.push(if r.isConst() {
                    r
                } else {
                    processed.entry(r).or_insert_with(Node::null).clone()
                });
            }
            let cc = self.d_termReg.mkNConcat_vec(&nc, tn);
            processed.insert(rn.clone(), cc.clone());
            if !m.assertEquality(rn, &cc, true) {
                // this should never happen due to the model soundness argument
                // for strings
                Unreachable!(
                    "TheoryStrings::collectModelInfoType: Inconsistent equality (unprocessed eqc)"
                );
            } else if !cc.isConst() {
                // the value may be specified by seq.unit components, ensure
                // this is marked as the skeleton for constructing values in
                // this class.
                m.assertSkeleton(&cc);
            }
        }
        true
    }

    /// Turn a sequence constant into a skeleton specifying how to construct
    /// its value.
    /// In particular, this means that value:
    ///   (seq.++ (seq.unit 0) (seq.unit 1) (seq.unit 2))
    /// becomes:
    ///   (seq.++ (seq.unit k_0) (seq.unit k_1) (seq.unit k_2))
    /// where k_0, k_1, k_2 are fresh integer variables. These
    /// variables will be assigned values in the standard way by the
    /// model. This construction is necessary during model construction since
    /// the strings solver must constrain the length of the model of an
    /// equivalence class (e.g. in this case to length 3); moreover we cannot
    /// assign a concrete value since it may conflict with other skeletons we
    /// have assigned.
    fn mkSkeletonFor(&self, c: &Node) -> Node {
        let nm = self.base.base.nodeManager();
        let bvm = nm.getBoundVarManager();
        let tn = c.getType(None);
        Assert!(tn.isSequence());
        Assert!(c.getKind() == Kind::CONST_SEQUENCE);
        let snvec: Vec<Node> = c.getConst::<Sequence>().getVec().clone();
        let mut skChildren: Vec<Node> = Vec::new();
        let etn = tn.getSequenceElementType();
        for snv in &snvec {
            Assert!(snv.getType(None) == etn);
            let v = bvm.mkBoundVar(BoundVarId::STRINGS_SEQ_MODEL, snv, &etn);
            // use a skolem, not a bound variable
            let kv = SkolemManager::mkPurifySkolem(&v);
            skChildren.push(utils::mkUnit(&tn, &kv));
        }
        utils::mkConcat(&skChildren, &c.getType(None))
    }

    /// run the given inference step
    fn runInferStep(&self, s: InferStep, e: Effort, effort: i32) {
        match s {
            InferStep::CHECK_INIT => self.d_bsolver.checkInit(),
            InferStep::CHECK_CONST_EQC => self.d_bsolver.checkConstantEquivalenceClasses(),
            InferStep::CHECK_EXTF_EVAL => self.d_esolver.checkExtfEval(effort),
            InferStep::CHECK_CYCLES => self.d_csolver.checkCycles(),
            InferStep::CHECK_FLAT_FORMS => self.d_csolver.checkFlatForms(),
            InferStep::CHECK_NORMAL_FORMS_EQ_PROP => self.d_csolver.checkNormalFormsEqProp(),
            InferStep::CHECK_NORMAL_FORMS_EQ => self.d_csolver.checkNormalFormsEq(),
            InferStep::CHECK_NORMAL_FORMS_DEQ => self.d_csolver.checkNormalFormsDeq(),
            InferStep::CHECK_CODES => self.d_psolver.checkCodes(),
            InferStep::CHECK_LENGTH_EQC => self.d_csolver.checkLengthsEqc(),
            // eikon: no steps of the array solver, CHECK_REGISTER_TERMS_NF or
            // CHECK_MEMBERSHIP_EAGER (see the header).
            InferStep::CHECK_EXTF_REDUCTION_EAGER => self.d_esolver.checkExtfReductionsEager(),
            InferStep::CHECK_EXTF_REDUCTION => self.d_esolver.checkExtfReductions(e),
            InferStep::CHECK_MEMBERSHIP => self.d_rsolver.checkMemberships(e),
            InferStep::CHECK_CARDINALITY => self.d_bsolver.checkCardinality(),
            _ => Unreachable!(),
        }
    }

    /// run strategy for effort e
    fn runStrategy(&self, e: Effort) {
        let mut it = self.d_strat.stepBegin(e);
        let stepEnd = self.d_strat.stepEnd(e);

        while it != stepEnd {
            let (curr, effort) = self.d_strat.getStep(it);
            if curr == InferStep::BREAK {
                // if we have a pending inference or lemma, we will process it
                if self.d_im.hasProcessed() {
                    break;
                }
            } else {
                self.runInferStep(curr, e, effort);
                if self.d_state.isInConflict() {
                    break;
                }
            }
            it += 1;
        }
    }
}

/// eikon: the constructor that `TheoryEngine::addTheory` calls.
impl TheoryClass for TheoryStrings {
    fn new(env: &Rc<Env>, out: &Rc<dyn OutputChannel>, valuation: Valuation) -> Rc<Self> {
        TheoryStrings::new(env, out, valuation)
    }
}

impl Theory for TheoryStrings {
    fn Theory_data(&self) -> &Theory_data {
        &self.base
    }

    //--------------------------------- initialization
    /// get the official theory rewriter of this theory
    fn getTheoryRewriter(&self) -> Option<Rc<dyn TheoryRewriter>> {
        Some(self.d_rewriter.clone())
    }

    /// get the proof checker of this theory
    fn getProofChecker(&self) -> Option<Rc<dyn ProofRuleChecker>> {
        Some(self.d_checker.clone())
    }

    /// Returns true if we need an equality engine. If so, we initialize the
    /// information regarding how it should be setup. For details, see the
    /// documentation in Theory::needsEqualityEngine.
    fn needsEqualityEngine(&self, esi: &mut EeSetupInfo) -> bool {
        esi.d_notify = Some(self.d_notify.clone());
        esi.d_name = "theory::strings::ee".to_owned();
        esi.d_notifyNewClass = true;
        esi.d_notifyMerge = true;
        esi.d_notifyDisequal = true;
        true
    }

    /// finish initialization
    fn finishInit(&self) {
        Assert!(self.getEqualityEngine().is_some());
        let ee = self.base.ee();
        let valuation = self.getValuation();

        // witness is used to eliminate str.from_code
        valuation.setUnevaluatedKind(Kind::WITNESS);

        let eagerEval = self.base.base.options().borrow().strings().stringEagerEval;
        // The kinds we are treating as function application in congruence
        ee.addFunctionKind(Kind::STRING_LENGTH, eagerEval, false);
        ee.addFunctionKind(Kind::STRING_CONCAT, eagerEval, false);
        ee.addFunctionKind(Kind::STRING_IN_REGEXP, eagerEval, false);
        ee.addFunctionKind(Kind::STRING_TO_CODE, eagerEval, false);
        ee.addFunctionKind(Kind::SEQ_UNIT, eagerEval, false);
        ee.addFunctionKind(Kind::STRING_UNIT, false, false);
        // `seq.nth` is not always defined, and so we do not evaluate it
        // eagerly.
        ee.addFunctionKind(Kind::SEQ_NTH, false, false);
        // extended functions
        ee.addFunctionKind(Kind::STRING_CONTAINS, eagerEval, false);
        ee.addFunctionKind(Kind::STRING_LEQ, eagerEval, false);
        ee.addFunctionKind(Kind::STRING_SUBSTR, eagerEval, false);
        ee.addFunctionKind(Kind::STRING_UPDATE, eagerEval, false);
        ee.addFunctionKind(Kind::STRING_ITOS, eagerEval, false);
        ee.addFunctionKind(Kind::STRING_STOI, eagerEval, false);
        ee.addFunctionKind(Kind::STRING_INDEXOF, eagerEval, false);
        ee.addFunctionKind(Kind::STRING_INDEXOF_RE, eagerEval, false);
        ee.addFunctionKind(Kind::STRING_REPLACE, eagerEval, false);
        ee.addFunctionKind(Kind::STRING_REPLACE_ALL, eagerEval, false);
        ee.addFunctionKind(Kind::STRING_REPLACE_RE, eagerEval, false);
        ee.addFunctionKind(Kind::STRING_REPLACE_RE_ALL, eagerEval, false);
        ee.addFunctionKind(Kind::STRING_REPLACE_ALL, eagerEval, false);
        ee.addFunctionKind(Kind::STRING_TO_LOWER, eagerEval, false);
        ee.addFunctionKind(Kind::STRING_TO_UPPER, eagerEval, false);
        ee.addFunctionKind(Kind::STRING_REV, eagerEval, false);

        // memberships are not relevant for model building
        valuation.setIrrelevantKind(Kind::STRING_IN_REGEXP);
        valuation.setIrrelevantKind(Kind::STRING_LEQ);
        // seq nth doesn't always evaluate
        valuation.setSemiEvaluatedKind(Kind::SEQ_NTH);
    }
    //--------------------------------- end initialization

    /// Identify this theory
    fn identify(&self) -> std::string::String {
        "TheoryStrings".to_owned()
    }

    /// Explain
    fn explain(&self, literal: &TNode) -> TrustNode {
        self.d_im.explainLit(literal)
    }

    /// presolve
    fn presolve(&self) {
        self.d_strat.initializeStrategy();

        // if strings fmf is enabled, register the strategy
        if self.base.base.options().borrow().strings().stringFMF {
            self.d_stringsFmf.presolve();
            // This strategy is local to a check-sat call, since we refresh the
            // strategy on every call to presolve.
            self.d_im
                .getDecisionManager()
                .expect("a decision manager")
                .registerStrategy(
                    StrategyId::STRAT_STRINGS_SUM_LENGTHS,
                    &self
                        .d_stringsFmf
                        .getDecisionStrategy()
                        .expect("the strategy that presolve makes"),
                    Some(StrategyScope::STRAT_SCOPE_LOCAL_SOLVE),
                );
        }
    }

    /// preregister term
    fn preRegisterTerm(&self, n: &TNode) {
        self.d_termReg.preRegisterTerm(n);
        // Register the term with the extended theory. Notice we do not recurse
        // on this term here since preRegisterTerm is already called
        // recursively on all subterms in preregistered literals.
        self.d_extTheory.registerTerm(&Node::from(n));
    }

    //--------------------------------- standard check
    /// Do we need a check call at last call effort?
    fn needsCheckLastEffort(&self) -> bool {
        if self
            .base
            .base
            .options()
            .borrow()
            .strings()
            .stringModelBasedReduction
        {
            return self.d_esolver.hasExtendedFunctions();
        }
        false
    }

    fn preNotifyFact(
        &self,
        atom: &TNode,
        pol: bool,
        _fact: &TNode,
        _isPrereg: bool,
        isInternal: bool,
    ) -> bool {
        if atom.getKind() == Kind::EQUAL {
            // this is only required for internal facts, others are already
            // registered
            if isInternal {
                // We must ensure these terms are registered. We register
                // eagerly here for performance reasons. Alternatively, terms
                // could be registered at full effort in e.g. BaseSolver::init.
                for t in atom.begin() {
                    self.d_termReg.registerTerm(&Node::from(t));
                }
            }
            // store disequalities between strings that occur as literals
            if !pol && atom[0].getType(None).isStringLike() {
                self.d_state.addDisequality(&atom[0], &atom[1]);
            }
        }
        false
    }

    fn notifyFact(&self, atom: &TNode, polarity: bool, fact: &TNode, isInternal: bool) {
        if let Some(eagerSolver) = &self.d_eagerSolver {
            eagerSolver.notifyFact(atom, polarity, fact, isInternal);
        }
        // process pending conflicts due to reasoning about endpoints
        if !self.d_state.isInConflict() && self.d_state.hasPendingConflict() {
            let mut iiPendingConf = InferInfo::new(InferenceId::UNKNOWN);
            self.d_state.getPendingConflict(&mut iiPendingConf);
            self.d_statistics.d_conflictsEager.inc();
            // call the inference manager to send the conflict
            self.d_im.processConflict(&iiPendingConf);
        }
        // eikon: subterms are registered eagerly, as --strings-eager-reg is
        // on (see the header).
    }

    /// Post-check, called after the fact queue of the theory is processed.
    fn postCheck(&self, e: Effort) {
        self.d_im.doPendingFacts();

        Assert!(self.d_strat.isStrategyInit());
        if !self.d_state.isInConflict()
            && !self.getValuation().needCheck()
            && self.d_strat.hasStrategyEffort(e)
        {
            // Start the full effort check. This will compute the relevant term
            // set, which is independent of the loop below, which adds
            // internal facts.
            self.d_termReg.notifyStartFullEffortCheck();
            self.d_statistics.d_checkRuns.inc();
            let mcd: Rc<dyn ModelCons> = self.d_mcd.clone();
            loop {
                self.d_im.reset();
                // assume the default model constructor in case we answer sat
                // after this check
                self.d_state.setModelConstructor(&mcd);
                self.d_statistics.d_strategyRuns.inc();
                self.runStrategy(e);
                // remember if we had pending facts or lemmas
                let hadPending = self.d_im.hasPending();
                // Send the facts *and* the lemmas. We send lemmas regardless
                // of whether we send facts since some lemmas cannot be
                // dropped. Other lemmas are otherwise avoided by aborting the
                // strategy when a fact is ready.
                self.d_im.doPending();
                // Did we successfully send a lemma? Notice that if hasPending
                // = true and sentLemma = false, then the above call may have:
                // (1) had no pending lemmas, but successfully processed
                // pending facts,
                // (2) unsuccessfully processed pending lemmas.
                // In either case, we repeat the strategy if we are not in
                // conflict.
                let sentLemma = self.d_im.hasSentLemma();
                // repeat if we did not add a lemma or conflict, and we had
                // pending facts or lemmas.
                if !(!self.d_state.isInConflict() && !sentLemma && hadPending) {
                    break;
                }
            }
            // End the full effort check.
            self.d_termReg.notifyEndFullEffortCheck();
        }
        Assert!(!self.d_im.hasPendingFact());
        Assert!(!self.d_im.hasPendingLemma());
    }
    //--------------------------------- end standard check

    /// preprocess rewrite
    fn ppRewrite(&self, atom: &TNode, lems: &mut Vec<SkolemLemma>) -> TrustNode {
        let ak = atom.getKind();
        let atomn = Node::from(atom);
        if ak == Kind::STRING_FROM_CODE {
            // for the sake of proofs, we use the eager reduction utility
            let k = SkolemManager::mkPurifySkolem(&atomn);
            let lemma = self.d_termReg.eagerReduceTrusted(&atomn);
            lems.push(SkolemLemma::new(lemma, k.clone()));
            // We rewrite the term to its purify variable, which can be
            // justified trivially.
            return TrustNode::mkTrustRewrite(&atomn, &k, None);
        }
        if ak == Kind::REGEXP_RANGE {
            for nc in atom.begin() {
                if !nc.isConst() {
                    throw!(LogicException::new(
                        "expecting a constant string term in regexp range"
                    ));
                }
                Assert!(nc.getConst::<String>().size() == 1);
            }
        }

        let ret = TrustNode::null();
        // eikon: no regular expression elimination (see the header).
        if self.base.base.options().borrow().strings().stringFMF {
            // Our decision strategy will minimize the length of this term if
            // it is a variable but not an internally generated Skolem, or a
            // term that does not belong to this theory.
            let isInput = if atom.isVar() {
                !self.d_termReg.getSkolemCache().isSkolem(&atomn)
            } else {
                kindToTheoryId(ak) != THEORY_STRINGS && atom.getType(None).isStringLike()
            };
            if isInput {
                self.d_termReg.preRegisterInputVar(atom);
            }
        }

        // all characters of constants should fall in the alphabet
        if atom.isConst() && atom.getType(None).isString() {
            let alphaCard = self.d_termReg.getAlphabetCardinality();
            let vec: Vec<u32> = atom.getConst::<String>().getVec().clone();
            for u in vec {
                if u >= alphaCard {
                    throw!(LogicException::new(format!(
                        "Characters in string \"{}\" are outside of the given alphabet.",
                        atomn.toString()
                    )));
                }
            }
        }
        if !self.base.base.options().borrow().strings().stringExp
            && matches!(
                ak,
                Kind::STRING_INDEXOF
                    | Kind::STRING_INDEXOF_RE
                    | Kind::STRING_ITOS
                    | Kind::STRING_STOI
                    | Kind::STRING_REPLACE
                    | Kind::STRING_SUBSTR
                    | Kind::STRING_REPLACE_ALL
                    | Kind::SEQ_NTH
                    | Kind::STRING_REPLACE_RE
                    | Kind::STRING_REPLACE_RE_ALL
                    | Kind::STRING_CONTAINS
                    | Kind::STRING_LEQ
                    | Kind::STRING_TO_LOWER
                    | Kind::STRING_TO_UPPER
                    | Kind::STRING_REV
                    | Kind::STRING_UPDATE
            )
        {
            throw!(LogicException::new(format!(
                "Term of kind {} not supported in default mode, try --strings-exp",
                Smt2Printer::smtKindStringOf(atom)
            )));
        }
        ret
    }

    fn ppStaticRewrite(&self, atom: &TNode) -> TrustNode {
        let ak = atom.getKind();
        if ak == Kind::EQUAL {
            let atomn = Node::from(atom);
            if atom[0].getType(None).isRegExp() {
                let res = self
                    .d_rewriter
                    .rewriteViaRule(ProofRewriteRule::RE_EQ_ELIM, &atomn);
                Assert!(!res.isNull());
                return TrustNode::mkTrustRewrite(&atomn, &res, self.d_psrewPg.as_ref());
            }
            // always apply aggressive equality rewrites here
            let ret = self.d_rewriter.rewriteEqualityExt(&atomn);
            if ret != atomn {
                return TrustNode::mkTrustRewrite(&atomn, &ret, self.d_psrewPg.as_ref());
            }
        }
        TrustNode::null()
    }

    /// Collect model values in m based on the relevant terms given by termSet
    fn collectModelValues(&self, m: &dyn TheoryModel, termSet: &BTreeSet<Node>) -> bool {
        self.d_absModelCounter.set(0);
        // Collects representatives by types and orders sequence types by how
        // nested they are
        let mut repSet: BTreeMap<TypeNode, HashSet<Node>> = BTreeMap::new();
        let mut toProcess: HashSet<TypeNode> = HashSet::default();
        // Generate model
        let mc = self.d_state.getModelConstructor();
        Assert!(mc.is_some());
        let mc = mc.expect("a model constructor");
        // get the relevant string equivalence classes
        let mut auxEq: Vec<Node> = Vec::new();
        mc.getStringRepresentativesFrom(termSet, &mut toProcess, &mut repSet, &mut auxEq);
        // assert the auxiliary equalities
        for aeq in &auxEq {
            Assert!(aeq.getKind() == Kind::EQUAL);
            if !m.assertEquality(&aeq[0], &aeq[1], true) {
                Unreachable!("TheoryStrings::collectModelValues: Inconsistent auxiliary equality");
            }
        }

        // Pick one of the remaining types to collect model values for
        while let Some(tn) = toProcess.iter().next().cloned() {
            if !self.collectModelInfoType(&tn, &mut toProcess, &repSet, m) {
                return false;
            }
        }

        true
    }

    /// compute care graph
    fn computeCareGraph(&self) {
        // computing the care graph here is probably still necessary, due to
        // operators that take non-string arguments  TODO: verify
        let ee = self.base.ee();
        // Term index for each (type, operator) pair. We require the operator
        // here since operators are polymorphic, taking strings/sequences.
        let mut index: BTreeMap<(TypeNode, Node), TNodeTrie> = BTreeMap::new();
        let mut arity: BTreeMap<Node, usize> = BTreeMap::new();
        let fterms: Vec<TNode> = {
            let fterms = self.d_termReg.getFunctionTerms();
            (0..fterms.size())
                .map(|i| fterms.index(i).clone())
                .collect()
        };
        for f1 in &fterms {
            let op = f1.getOperator();
            let mut reps: Vec<TNode> = Vec::new();
            let mut has_trigger_arg = false;
            for j in 0..f1.getNumChildren() {
                reps.push(ee.getRepresentative(&f1[j]));
                if ee.isTriggerTerm(&f1[j], THEORY_STRINGS) {
                    has_trigger_arg = true;
                }
            }
            if has_trigger_arg {
                let ft = utils::getOwnerStringType(f1);
                AlwaysAssert!(
                    ft.isStringLike(),
                    "Unexpected term in getOwnerStringType : {:?}, type {:?}",
                    f1,
                    ft
                );
                let ikey = (ft, op.clone());
                index.entry(ikey).or_default().addTerm(f1, &reps);
                arity.insert(op, reps.len());
            }
        }
        // for each index
        for (ikey, t) in &index {
            let op = &ikey.1;
            nodeTriePathPairProcess(t, arity[op], &self.d_cpacb);
        }
    }

    /// notify shared term
    fn notifySharedTerm(&self, n: &TNode) {
        // eikon: subterms are registered eagerly, as --strings-eager-reg is
        // on (see the header).
        let tn = n.getType(None);
        if !self.base.base.env().isFirstClassType(&tn) {
            Assert!(tn.isRegExp());
            throw!(LogicException::new(
                "Regular expression terms are not supported in theory combination"
            ));
        }
    }
}

/**************************** eq::NotifyClass *****************************/

impl EqualityEngineNotify for NotifyClass {
    fn eqNotifyTriggerPredicate(&self, predicate: &TNode, value: bool) -> bool {
        if value {
            return self.d_str.get().propagateLit(predicate);
        }
        self.d_str.get().propagateLit(&predicate.notNode())
    }

    fn eqNotifyTriggerTermEquality(
        &self,
        _tag: TheoryId,
        t1: &TNode,
        t2: &TNode,
        value: bool,
    ) -> bool {
        if value {
            return self.d_str.get().propagateLit(&t1.eqNode(t2));
        }
        self.d_str.get().propagateLit(&t1.eqNode(t2).notNode())
    }

    fn eqNotifyConstantTermMerge(&self, t1: &TNode, t2: &TNode) {
        self.d_str.get().conflict(t1, t2);
    }

    fn eqNotifyNewClass(&self, t: &TNode) {
        self.d_str.get().eqNotifyNewClass(t);
    }

    fn eqNotifyMerge(&self, t1: &TNode, t2: &TNode) {
        self.d_str.get().eqNotifyMerge(t1, t2);
    }

    fn eqNotifyDisequal(&self, _t1: &TNode, _t2: &TNode, _reason: &TNode) {}
}
