//! Port of src/theory/inference_id.{h,cpp}.
//!
//! Inference enumeration.
//!
//! Left out with what makes them (docs/porting.md, "Safe mode decides the
//! scope"): the inferences of bags and tables (`BAGS_*`, `TABLES_*`),
//! separation logic (`SEP_*`), finite fields (`FF_*`) and floating point
//! (`FP_*`); of nonlinear arithmetic's coverings and interval propagation,
//! which need libpoly (`ARITH_NL_COVERING_*`, `ARITH_NL_ICP_*`), of `iand`,
//! `piand` and the transcendental functions (`ARITH_NL_IAND_*`,
//! `ARITH_NL_PIAND_*`, `ARITH_NL_T_*`, `ARITH_NL_CONGRUENCE`) and of
//! `int.star-contains` (`ARITH_LIA_STAR_*`); of relations and the set operators
//! that safe mode excludes (`SETS_RELS_*`, `SETS_FILTER_*`, `SETS_MAP_*`,
//! `SETS_FOLD`, `SETS_COMPREHENSION`, `SETS_UP_UNIV`); and of oracles
//! (`QUANTIFIERS_ORACLE_*`). The rest stay until the files that make them are
//! ported, which will show whether safe mode reaches them.

use std::fmt;

use crate::expr::kind::Kind;
use crate::expr::node::{Node, TNode};
use crate::expr::node_manager::NodeManager;
use crate::util::rational::Rational;

/// Types of inferences used in the procedure
///
/// Note: The order in this enum matters in certain cases (e.g. inferences
/// related to normal forms in strings), where inferences that come first are
/// generally preferred.
///
/// Notice that an inference is intentionally distinct from ProofRule. An
/// inference captures *why* we performed a reasoning step, and a ProofRule
/// rule captures *what* reasoning step was used. For instance, the inference
/// LEN_SPLIT translates to ProofRule::SPLIT. The use of stats on inferences
/// allows us to know that we performed N splits (ProofRule::SPLIT) because we
/// wanted to split on lengths for string equalities (Inference::LEN_SPLIT).
#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u32)]
pub enum InferenceId {
    NONE,
    // ---------------------------------- core
    // formulas coming from input
    INPUT,
    // a conflict when two constants merge in the equality engine (of any theory)
    EQ_CONSTANT_MERGE,
    // a split from theory combination
    COMBINATION_SPLIT,
    // a conflict due to rewriting an asserted literal
    CONFLICT_REWRITE_LIT,
    // an explained theory propagation
    EXPLAINED_PROPAGATION,
    // a skolem lemma introduced by the theory preprocessor
    THEORY_PP_SKOLEM_LEM,
    // ---------------------------------- ext theory
    // a simplification from the extended theory utility
    EXTT_SIMPLIFY,
    // ---------------------------------- arith theory
    //-------------------- linear core
    // black box conflicts. It's magic.
    ARITH_BLACK_BOX,
    // conflicting equality
    ARITH_CONF_EQ,
    // conflicting lower bound
    ARITH_CONF_LOWER,
    // conflict due to trichotomy
    ARITH_CONF_TRICHOTOMY,
    // conflicting upper bound
    ARITH_CONF_UPPER,
    // conflict from simplex
    ARITH_CONF_SIMPLEX,
    // conflict from sum-of-infeasibility simplex
    ARITH_CONF_SOI_SIMPLEX,
    // conflict when getting constraint from fact queue
    ARITH_CONF_FACT_QUEUE,
    // conflict in tryBranchCut
    ARITH_CONF_BRANCH_CUT,
    // conflict in replayAssert
    ARITH_CONF_REPLAY_ASSERT,
    // conflict in replayLog
    ARITH_CONF_REPLAY_LOG,
    // conflict in replayLogRec
    ARITH_CONF_REPLAY_LOG_REC,
    // conflict from handleUnateProp
    ARITH_CONF_UNATE_PROP,
    // introduces split on a disequality
    ARITH_SPLIT_DEQ,
    // states the equivalence of two atoms that correspond to the same internal
    // constraint, e.g. (= (= x 0) (= (to_real x) 0.0)) for integer x
    ARITH_EQUIV_ATOM,
    // tighten integer inequalities to ceiling
    ARITH_TIGHTEN_CEIL,
    // tighten integer inequalities to floor
    ARITH_TIGHTEN_FLOOR,
    ARITH_APPROX_CUT,
    ARITH_BB_LEMMA,
    ARITH_DIO_CUT,
    ARITH_DIO_DECOMPOSITION,
    // unate lemma during presolve
    ARITH_UNATE,
    // row implication
    ARITH_ROW_IMPL,
    // a split that occurs when the non-linear solver changes values of arithmetic
    // variables in a model, but those variables are inconsistent with assignments
    // from another theory
    ARITH_SPLIT_FOR_NL_MODEL,
    // dummy lemma to demand a restart
    ARITH_DEMAND_RESTART,
    //-------------------- preprocessing
    // equivalence of term and its preprocessed form
    ARITH_PP_ELIM_OPERATORS,
    // a lemma from arithmetic preprocessing
    ARITH_PP_ELIM_OPERATORS_LEMMA,
    //-------------------- nonlinear core
    // for theory combination when NL model construction identifies shared terms
    ARITH_NL_SHARED_TERM_SPLIT,
    // for theory combination when NL has a multiplication term with factors that
    // are not preregistered.
    ARITH_NL_SHARED_TERM_FACTOR_SPLIT,
    //-------------------- nonlinear incremental linearization solver
    // splitting on zero (NlSolver::checkSplitZero)
    ARITH_NL_SPLIT_ZERO,
    // based on sign (NlSolver::checkMonomialSign)
    ARITH_NL_SIGN,
    // based on comparing (abs) model values (NlSolver::checkMonomialMagnitude)
    ARITH_NL_COMPARISON,
    // based on inferring bounds (NlSolver::checkMonomialInferBounds), for
    // inferences that introduce new terms
    ARITH_NL_INFER_BOUNDS_NT,
    // factoring (NlSolver::checkFactoring)
    ARITH_NL_FACTOR,
    // resolution bound inferences (NlSolver::checkMonomialInferResBounds)
    ARITH_NL_RES_INFER_BOUNDS,
    // tangent planes (NlSolver::checkTangentPlanes)
    ARITH_NL_TANGENT_PLANE,
    // flatten monomials (NonlinearExtension::checkFlattenMonomials).
    ARITH_NL_FLATTEN_MON,
    //-------------------- nonlinear pow2 solver
    // initial refinements (Pow2Solver::checkInitialRefine)
    ARITH_NL_POW2_INIT_REFINE,
    // value refinements (Pow2Solver::checkFullRefine)
    ARITH_NL_POW2_VALUE_REFINE,
    // monotonicity refinements (Pow2Solver::checkFullRefine)
    ARITH_NL_POW2_MONOTONE_REFINE,
    // div0 refinements (Pow2Solver::checkFullRefine)
    ARITH_NL_POW2_DIV0_CASE_REFINE,
    // lower bound refinements (Pow2Solver::checkFullRefine)
    ARITH_NL_POW2_LOWER_BOUND_CASE_REFINE,
    // ---------------------------------- arrays theory
    ARRAYS_EXT,
    ARRAYS_READ_OVER_WRITE,
    ARRAYS_READ_OVER_WRITE_1,
    ARRAYS_READ_OVER_WRITE_CONTRA,
    // (= (select (as const (Array T1 T2) x) y) x)
    ARRAYS_CONST_ARRAY_DEFAULT,
    // an internally inferred tautological equality
    ARRAYS_EQ_TAUTOLOGY,
    // ---------------------------------- bitvector theory
    BV_BITBLAST_CONFLICT,
    BV_BITBLAST_INTERNAL_EAGER_LEMMA,
    BV_BITBLAST_INTERNAL_BITBLAST_LEMMA,
    // ---------------------------------- datatypes theory
    // (= k t) for fresh k
    DATATYPES_PURIFY,
    // (= (C t1 ... tn) (C s1 .. sn)) => (= ti si)
    DATATYPES_UNIF,
    // ((_ is Ci) t) => (= t (Ci (sel_1 t) ... (sel_n t)))
    DATATYPES_INST,
    // (or ((_ is C1) t) V ... V ((_ is Cn) t))
    DATATYPES_SPLIT,
    // (or ((_ is Ci) t) V (not ((_ is Ci) t)))
    DATATYPES_BINARY_SPLIT,
    // (not ((_ is C1) t)) ^ ... [j] ... ^ (not ((_ is Cn) t)) => ((_ is Cj) t)
    DATATYPES_LABEL_EXH,
    // (= t (Ci t1 ... tn)) => (= (sel_j t) rewrite((sel_j (Ci t1 ... tn))))
    DATATYPES_COLLAPSE_SEL,
    // (= (Ci t1...tn) (Cj t1...tn)) => false
    DATATYPES_CLASH_CONFLICT,
    // ((_ is Ci) t) ^ (= t (Cj t1 ... tn)) => false
    DATATYPES_TESTER_CONFLICT,
    // ((_ is Ci) t) ^ ((_ is Cj) s) ^ (= t s) => false
    DATATYPES_TESTER_MERGE_CONFLICT,
    // bisimilarity for codatatypes
    DATATYPES_BISIMILAR,
    // corecursive singleton equality
    DATATYPES_REC_SINGLETON_EQ,
    // corecursive singleton equality (not (= k1 k2)) for fresh k1, k2
    DATATYPES_REC_SINGLETON_FORCE_DEQ,
    // cycle conflict for datatypes
    DATATYPES_CYCLE,
    //-------------------- datatypes height
    // (=> (= (dt.height t) 0) => (and (= (dt.height (sel_1 t)) 0) .... ))
    DATATYPES_HEIGHT_ZERO,
    //-------------------- sygus extension
    // a sygus symmetry breaking lemma (or ~is-C1( t1 ) V ... V ~is-Cn( tn ) )
    // where t1 ... tn are unique shared selector chains. For details see
    // Reynolds et al CAV 2019
    DATATYPES_SYGUS_SYM_BREAK,
    // a conjecture-dependent symmetry breaking lemma, which may be used to
    // exclude constructors for variables that irrelevant for a synthesis
    // conjecture
    DATATYPES_SYGUS_CDEP_SYM_BREAK,
    // an enumerator-specific symmetry breaking lemma, which are used e.g. for
    // excluding certain kinds of constructors
    DATATYPES_SYGUS_ENUM_SYM_BREAK,
    // a simple static symmetry breaking lemma (see Reynolds et al CAV 2019)
    DATATYPES_SYGUS_SIMPLE_SYM_BREAK,
    // (dt.size t) <= N, to implement fair enumeration when sygus-fair=dt-size
    DATATYPES_SYGUS_FAIR_SIZE,
    // (dt.size t) <= N => (or ~is-C1( t1 ) V ... V ~is-Cn( tn ) ) if using
    // sygus-fair=direct
    DATATYPES_SYGUS_FAIR_SIZE_CONFLICT,
    // used for implementing variable agnostic enumeration
    DATATYPES_SYGUS_VAR_AGNOSTIC,
    // handles case the model value for a sygus term does not exist
    DATATYPES_SYGUS_VALUE_CORRECTION,
    // s <= (dt.size t), where s is a term that must be less than the current
    // size bound based on our fairness strategy. For instance, s may be
    // (dt.size e) for (each) enumerator e when multiple enumerators are present.
    DATATYPES_SYGUS_MT_BOUND,
    // (dt.size t) >= 0
    DATATYPES_SYGUS_MT_POS,
    //-------------------------------------- quantifiers theory
    //-------------------- types of instantiations.
    // Notice the identifiers in this section cover all the techniques used for
    // quantifier instantiation. The subcategories below are for specific lemmas
    // that are not instantiation lemmas added, per technique.
    // instantiation from E-matching
    QUANTIFIERS_INST_E_MATCHING,
    // E-matching using simple trigger implementation
    QUANTIFIERS_INST_E_MATCHING_SIMPLE,
    // E-matching using multi-triggers
    QUANTIFIERS_INST_E_MATCHING_MT,
    // E-matching using linear implementation of multi-triggers
    QUANTIFIERS_INST_E_MATCHING_MTL,
    // instantiation due to higher-order matching on top of e-matching
    QUANTIFIERS_INST_E_MATCHING_HO,
    // E-matching based on variable triggers
    QUANTIFIERS_INST_E_MATCHING_VAR_GEN,
    // E-matching based on relational triggers
    QUANTIFIERS_INST_E_MATCHING_RELATIONAL,
    // conflicting instantiation from conflict-based instantiation
    QUANTIFIERS_INST_CBQI_CONFLICT,
    // propagating instantiation from conflict-based instantiation
    QUANTIFIERS_INST_CBQI_PROP,
    // conflicting instantiation from sub conflict-based instantiation
    QUANTIFIERS_INST_SUB_CONFLICT,
    // unsat core from sub conflict-based instantiation
    QUANTIFIERS_SUB_UC,
    // instantiation from naive exhaustive instantiation in finite model finding
    QUANTIFIERS_INST_FMF_EXH,
    // instantiation from finite model finding based on its model-based algorithm
    QUANTIFIERS_INST_FMF_FMC,
    // instantiation from running exhaustive instantiation on a subdomain of
    // the quantified formula in finite model finding based on its model-based
    // algorithm
    QUANTIFIERS_INST_FMF_FMC_EXH,
    // instantiations from counterexample-guided instantiation
    QUANTIFIERS_INST_CEGQI,
    // instantiations from syntax-guided instantiation
    QUANTIFIERS_INST_SYQI,
    // instantiations from model-based instantiation
    QUANTIFIERS_INST_MBQI,
    // instantiations from model-based instantiation (mbqi-enum)
    QUANTIFIERS_INST_MBQI_ENUM,
    // instantiations from enumerative instantiation
    QUANTIFIERS_INST_ENUM,
    // instantiations from pool instantiation
    QUANTIFIERS_INST_POOL,
    // instantiations from pool instantiation (tuple semantics)
    QUANTIFIERS_INST_POOL_TUPLE,
    //-------------------- bounded integers
    // a proxy lemma from bounded integers, used to control bounds on ground terms
    QUANTIFIERS_BINT_PROXY,
    // a proxy lemma to minimize an instantiation of non-ground terms
    QUANTIFIERS_BINT_MIN_NG,
    //-------------------- counterexample-guided instantiation
    // a counterexample lemma
    QUANTIFIERS_CEGQI_CEX,
    // an auxiliary lemma from counterexample lemma
    QUANTIFIERS_CEGQI_CEX_AUX,
    // a reduction lemma for nested quantifier elimination
    QUANTIFIERS_CEGQI_NESTED_QE,
    // G2 => G1 where G2 is a counterexample literal for a nested quantifier whose
    // counterexample literal is G1.
    QUANTIFIERS_CEGQI_CEX_DEP,
    // 0 < delta
    QUANTIFIERS_CEGQI_VTS_LB_DELTA,
    // delta < c, for positive c
    QUANTIFIERS_CEGQI_VTS_UB_DELTA,
    // infinity > c
    QUANTIFIERS_CEGQI_VTS_LB_INF,
    //-------------------- mbqi
    // a choice axiom when enuemrating a choice in mbqi-enum
    QUANTIFIERS_MBQI_ENUM_CHOICE,
    //-------------------- syntax-guided instantiation
    // a counterexample lemma
    QUANTIFIERS_SYQI_CEX,
    // evaluation unfolding for syntax-guided instantiation
    QUANTIFIERS_SYQI_EVAL_UNFOLD,
    //-------------------- sygus solver
    // G or ~G where G is the active guard for a sygus enumerator
    QUANTIFIERS_SYGUS_ENUM_ACTIVE_GUARD_SPLIT,
    // manual exclusion of a current solution for an actively generated enumerator
    QUANTIFIERS_SYGUS_ACTIVE_GEN_EXCLUDE_CURRENT,
    // manual exclusion of a current solution for sygus-stream
    QUANTIFIERS_SYGUS_STREAM_EXCLUDE_CURRENT,
    // manual exclusion of a current solution for incremental sygus
    QUANTIFIERS_SYGUS_INC_EXCLUDE_CURRENT,
    // manual exclusion of a current solution for a failed side condition
    QUANTIFIERS_SYGUS_SC_EXCLUDE_CURRENT,
    // manual exclusion of a current solution for a failed verification
    QUANTIFIERS_SYGUS_NO_VERIFY_EXCLUDE_CURRENT,
    // manual exclusion of a current solution for a repeated counterexample
    QUANTIFIERS_SYGUS_REPEAT_CEX_EXCLUDE_CURRENT,
    // ~Q where Q is a PBE conjecture with conflicting examples
    QUANTIFIERS_SYGUS_EXAMPLE_INFER_CONTRA,
    // infeasible determined by single-invocation solver
    QUANTIFIERS_SYGUS_SI_INFEASIBLE,
    // unif+pi symmetry breaking between multiple enumerators
    QUANTIFIERS_SYGUS_UNIF_PI_INTER_ENUM_SB,
    // unif+pi separation lemma
    QUANTIFIERS_SYGUS_UNIF_PI_SEPARATION,
    // unif+pi lemma for fairness of size of enumerators
    QUANTIFIERS_SYGUS_UNIF_PI_FAIR_SIZE,
    // unif+pi lemma for removing redundant operators
    QUANTIFIERS_SYGUS_UNIF_PI_REM_OPS,
    // symmetry breaking for enumerators
    QUANTIFIERS_SYGUS_UNIF_PI_ENUM_SB,
    // constraining terms to be in the domain of output
    QUANTIFIERS_SYGUS_UNIF_PI_DOMAIN,
    // condition exclusion from sygus unif
    QUANTIFIERS_SYGUS_UNIF_PI_COND_EXCLUDE,
    // refinement lemma from sygus unif
    QUANTIFIERS_SYGUS_UNIF_PI_REFINEMENT,
    // symmetry breaking lemma from unsat core learning algorithm initialization
    QUANTIFIERS_SYGUS_CEGIS_UCL_SYM_BREAK,
    // candidate exclusion lemma from unsat core learning algorithm
    QUANTIFIERS_SYGUS_CEGIS_UCL_EXCLUDE,
    // candidate exclusion lemma from repair constants algorithm
    QUANTIFIERS_SYGUS_REPAIR_CONST_EXCLUDE,
    // a counterexample-guided inductive synthesis refinement lemma
    QUANTIFIERS_SYGUS_CEGIS_REFINE,
    // a cegis refinement lemma found by sampling
    QUANTIFIERS_SYGUS_CEGIS_REFINE_SAMPLE,
    // a lemma based on refinement lemma evaluation
    QUANTIFIERS_SYGUS_REFINE_EVAL,
    // an evaluation unfolding lemma
    QUANTIFIERS_SYGUS_EVAL_UNFOLD,
    // candidate exclusion lemma from programming-by-examples
    QUANTIFIERS_SYGUS_PBE_EXCLUDE,
    // a lemma generated while constructing a candidate solution for PBE
    QUANTIFIERS_SYGUS_PBE_CONSTRUCT_SOL,
    // complete enumeration lemma
    QUANTIFIERS_SYGUS_COMPLETE_ENUM,
    // infeasible due to side condition (e.g. for abduction)
    QUANTIFIERS_SYGUS_SC_INFEASIBLE,
    // infeasible due to non-well-founded grammar
    QUANTIFIERS_SYGUS_NO_WF_GRAMMAR,
    //-------------------- dynamic splitting
    // a dynamic split from quantifiers
    QUANTIFIERS_DSPLIT,
    //-------------------- induction / conjecture generation
    // a split on a conjecture for inductive theorem proving
    QUANTIFIERS_CONJ_GEN_SPLIT,
    // enumeration of ground terms for inductive theorem proving
    QUANTIFIERS_CONJ_GEN_GT_ENUM,
    //-------------------- miscellaneous
    // skolemization
    QUANTIFIERS_SKOLEMIZE,
    // Q1 <=> Q2, where Q1 and Q2 are alpha equivalent
    QUANTIFIERS_REDUCE_ALPHA_EQ,
    // a higher-order match predicate lemma
    QUANTIFIERS_HO_MATCH_PRED,
    // purification of non-variable higher-order function
    QUANTIFIERS_HO_PURIFY,
    // reduction of quantifiers that don't have triggers that cover all variables
    QUANTIFIERS_PARTIAL_TRIGGER_REDUCE,
    // a purification lemma for a ground term appearing in a quantified formula,
    // used to ensure E-matching has equality information for that term
    QUANTIFIERS_GT_PURIFY,
    // when term indexing discovers disequal congruent terms in the master
    // equality engine
    QUANTIFIERS_TDB_DEQ_CONG,
    // An existential corresponding to a witness term generated based on BV
    // invertibility conditions.
    QUANTIFIERS_CEGQI_WITNESS,
    // ---------------------------------- sets theory
    //-------------------- sets core solver
    // split when computing care graph
    SETS_SKOLEM,
    SETS_CG_SPLIT,
    // (or (= A (as set.empty (Set E))) (set.member (set.choose A) A))
    SETS_CHOOSE_MEMBER,
    SETS_DEQ,
    SETS_DOWN_CLOSURE,
    // conflict when two singleton/emptyset terms merge
    SETS_EQ_CONFLICT,
    SETS_EQ_MEM,
    SETS_EQ_MEM_CONFLICT,
    SETS_MEM_EQ,
    SETS_MEM_EQ_CONFLICT,
    SETS_PROXY,
    SETS_PROXY_SINGLETON,
    SETS_SINGLETON_EQ,
    SETS_UP_CLOSURE,
    SETS_UP_CLOSURE_2,
    //-------------------- sets cardinality solver
    // split on emptyset
    SETS_CARD_SPLIT_EMPTY,
    // split on equality between two distinct Venn regions
    SETS_CARD_SPLIT_EQ,
    // cycle of cardinalities, hence all sets have the same
    SETS_CARD_CYCLE,
    // two sets have the same cardinality
    SETS_CARD_EQUAL,
    SETS_CARD_GRAPH_EMP,
    SETS_CARD_GRAPH_EMP_PARENT,
    SETS_CARD_GRAPH_EQ_PARENT,
    SETS_CARD_GRAPH_EQ_PARENT_2,
    SETS_CARD_GRAPH_PARENT_SINGLETON,
    // cardinality is at least the number of elements we already know
    SETS_CARD_MINIMAL,
    // negative members are part of the universe
    SETS_CARD_NEGATIVE_MEMBER,
    // all sets have non-negative cardinality
    SETS_CARD_POSITIVE,
    // the universe is a superset of every set
    SETS_CARD_UNIV_SUPERSET,
    // cardinality of the universe is at most cardinality of the type
    SETS_CARD_UNIV_TYPE,
    //-------------------------------------- strings theory
    //-------------------- base solver
    // initial normalize singular
    //   x1 = "" ^ ... ^ x_{i-1} = "" ^ x_{i+1} = "" ^ ... ^ xn = "" =>
    //   x1 ++ ... ++ xn = xi
    STRINGS_I_NORM_S,
    // initial constant merge
    //   explain_constant(x, c) => x = c
    // Above, explain_constant(x,c) is a basic explanation of why x must be equal
    // to string constant c, which is computed by taking arguments of
    // concatenation terms that are entailed to be constants. For example:
    //  ( y = "AB" ^ z = "C" ) => y ++ z = "ABC"
    STRINGS_I_CONST_MERGE,
    // initial constant conflict
    //    ( explain_constant(x, c1) ^ explain_constant(x, c2) ^ x = y) => false
    // where c1 != c2.
    STRINGS_I_CONST_CONFLICT,
    // An initial cycle conflict, for instance
    //   ( x = x ++ y ) ^ y = "B" => false
    STRINGS_I_CYCLE_CONFLICT,
    // initial normalize
    // Given two concatenation terms, this is applied when we find that they are
    // equal after e.g. removing strings that are currently empty. For example:
    //   y = "" ^ z = "" => x ++ y = z ++ x
    STRINGS_I_NORM,
    // split between the argument of two equated str.unit terms
    STRINGS_UNIT_SPLIT,
    // a code point must be out of bounds due to (str.unit x) = (str.unit y) and
    // x != y.
    STRINGS_UNIT_INJ_OOB,
    // injectivity of seq.unit
    // (seq.unit x) = (seq.unit y) => x=y, or
    // (seq.unit x) = (seq.unit c) => x=c
    STRINGS_UNIT_INJ,
    // unit constant conflict
    // (seq.unit x) = C => false if |C| != 1.
    STRINGS_UNIT_CONST_CONFLICT,
    // injectivity of seq.unit for disequality
    // (seq.unit x) != (seq.unit y) => x != y, or
    // (seq.unit x) != (seq.unit c) => x != c
    STRINGS_UNIT_INJ_DEQ,
    // A split due to cardinality
    STRINGS_CARD_SP,
    // The cardinality inference for strings, see Liang et al CAV 2014.
    STRINGS_CARDINALITY,
    //-------------------- core solver
    // A cycle in the empty string equivalence class, e.g.:
    //   x ++ y = "" => x = ""
    // This is typically not applied due to length constraints implying emptiness.
    STRINGS_I_CYCLE_E,
    // A cycle in the containment ordering.
    //   x = y ++ x => y = "" or
    //   x = y ++ z ^ y = x ++ w => z = "" ^ w = ""
    // This is typically not applied due to length constraints implying emptiness.
    STRINGS_I_CYCLE,
    // Flat form constant
    //   x = y ^ x = z ++ c ... ^ y = z ++ d => false
    // where c and d are distinct constants.
    STRINGS_F_CONST,
    // Flat form unify
    //   x = y ^ x = z ++ x' ... ^ y = z ++ y' ^ len(x') = len(y') => x' = y'
    // Notice flat form instances are similar to normal form inferences but do
    // not involve recursive explanations.
    STRINGS_F_UNIFY,
    // Flat form endpoint empty
    //   x = y ^ x = z ^ y = z ++ y' => y' = ""
    STRINGS_F_ENDPOINT_EMP,
    // Flat form endpoint equal
    //   x = y ^ x = z ++ x' ^ y = z ++ y' => x' = y'
    STRINGS_F_ENDPOINT_EQ,
    // Flat form not contained
    // x = c ^ x = y => false when rewrite( contains( y, c ) ) = false
    STRINGS_F_NCTN,
    // Normal form equality conflict
    //   x = N[x] ^ y = N[y] ^ x=y => false
    // where Rewriter::rewrite(N[x]=N[y]) = false.
    STRINGS_N_EQ_CONF,
    // Given two normal forms, infers that the remainder one of them has to be
    // empty. For example:
    //    If x1 ++ x2 = y1 and x1 = y1, then x2 = ""
    STRINGS_N_ENDPOINT_EMP,
    // Given two normal forms, infers that two components have to be the same if
    // they have the same length. For example:
    //   If x1 ++ x2 = x3 ++ x4 and len(x1) = len(x3) then x1 = x3
    STRINGS_N_UNIFY,
    // Given two normal forms, infers that the endpoints have to be the same. For
    // example:
    //   If x1 ++ x2 = x3 ++ x4 ++ x5 and x1 = x3 then x2 = x4 ++ x5
    STRINGS_N_ENDPOINT_EQ,
    // Given two normal forms with constant endpoints, infers a conflict if the
    // endpoints do not agree. For example:
    //   If "abc" ++ ... = "bc" ++ ... then conflict
    STRINGS_N_CONST,
    // infer empty, for example:
    //     (~) x = ""
    // This is inferred when we encounter an x such that x = "" rewrites to a
    // constant. This inference is used for instance when we otherwise would have
    // split on the emptiness of x but the rewriter tells us the emptiness of x
    // can be inferred.
    STRINGS_INFER_EMP,
    // string split constant propagation, for example:
    //     x = y, x = "abc", y = y1 ++ "b" ++ y2
    //       implies y1 = "a" ++ y1'
    STRINGS_SSPLIT_CST_PROP,
    // string split variable propagation, for example:
    //     x = y, x = x1 ++ x2, y = y1 ++ y2, len( x1 ) >= len( y1 )
    //       implies x1 = y1 ++ x1'
    // This is inspired by Zheng et al CAV 2015.
    STRINGS_SSPLIT_VAR_PROP,
    // length split, for example:
    //     len( x1 ) = len( y1 ) V len( x1 ) != len( y1 )
    // This is inferred when e.g. x = y, x = x1 ++ x2, y = y1 ++ y2.
    STRINGS_LEN_SPLIT,
    // length split empty, for example:
    //     z = "" V z != ""
    // This is inferred when, e.g. x = y, x = z ++ x1, y = y1 ++ z
    STRINGS_LEN_SPLIT_EMP,
    // string split constant
    //    x = y, x = "c" ++ x2, y = y1 ++ y2, y1 != ""
    //      implies y1 = "c" ++ y1'
    // This is a special case of F-Split in Figure 5 of Liang et al CAV 2014.
    STRINGS_SSPLIT_CST,
    // string split variable, for example:
    //    x = y, x = x1 ++ x2, y = y1 ++ y2
    //      implies x1 = y1 ++ x1' V y1 = x1 ++ y1'
    // This is rule F-Split in Figure 5 of Liang et al CAV 2014.
    STRINGS_SSPLIT_VAR,
    // flat form loop, for example:
    //    x = y, x = x1 ++ z, y = z ++ y2
    //      implies z = u2 ++ u1, u in ( u1 ++ u2 )*, x1 = u2 ++ u, y2 = u ++ u1
    //        for fresh u, u1, u2.
    // This is the rule F-Loop from Figure 5 of Liang et al CAV 2014.
    STRINGS_FLOOP,
    // loop conflict ???
    STRINGS_FLOOP_CONFLICT,
    // Normal form inference
    // x = y ^ z = y => x = z
    // This is applied when y is the normal form of both x and z.
    STRINGS_NORMAL_FORM,
    // Normal form not contained, same as FFROM_NCTN but for normal forms
    STRINGS_N_NCTN,
    // Length normalization
    //   x = y => len( x ) = len( y )
    // Typically applied when y is the normal form of x.
    STRINGS_LEN_NORM,
    // When x ++ x' ++ ... != "abc" ++ y' ++ ... ^ len(x) != len(y), we apply the
    // inference:
    //   x = "" v x != ""
    STRINGS_DEQ_DISL_EMP_SPLIT,
    // When x ++ x' ++ ... != "abc" ++ y' ++ ... ^ len(x) = 1, we apply the
    // inference:
    //   x = "a" v x != "a"
    STRINGS_DEQ_DISL_FIRST_CHAR_EQ_SPLIT,
    // When x ++ x' ++ ... != "abc" ++ y' ++ ... ^ len(x) != "", we apply the
    // inference:
    //   ni = x ++ x' ++ ... ^ nj = "abc" ++ y' ++ ... ^ x != "" --->
    //     x = k1 ++ k2 ^ len(k1) = 1 ^ (k1 != "a" v x = "a" ++  k2)
    STRINGS_DEQ_DISL_FIRST_CHAR_STRING_SPLIT,
    // When x ++ x' ++ ... != y ++ y' ++ ... ^ len(x) != len(y), we apply the
    // inference:
    //   ni = x ++ x' ++ ... ^ nj = y ++ y' ++ ... ^ ni != nj ^ len(x) != len(y)
    //     --->
    //       len(k1) = len(x) ^ len(k2) = len(y) ^ (y = k1 ++ k3 v x = k1 ++ k2)
    STRINGS_DEQ_DISL_STRINGS_SPLIT,
    // When x ++ x' ++ ... != y ++ y' ++ ... ^ len(x) = len(y), we apply the
    // inference:
    //   x = y v x != y
    STRINGS_DEQ_STRINGS_EQ,
    // When x ++ x' ++ ... != y ++ y' ++ ... and we do not know how the lengths
    // of x and y compare, we apply the inference:
    //   len(x) = len(y) v len(x) != len(y)
    STRINGS_DEQ_LENS_EQ,
    // When px ++ x ++ ... != py ^ len(px ++ x ++ ...) = len(py), we apply the
    // following inference that infers that the remainder of the longer normal
    // form must be empty:
    //   ni = px ++ x ++ ... ^ nj = py ^ len(ni) = len(nj) --->
    //     x = "" ^ ...
    STRINGS_DEQ_NORM_EMP,
    // When two strings are disequal s != t and the comparison of their lengths
    // is unknown, we apply the inference:
    //   len(s) != len(t) V len(s) = len(t)
    STRINGS_DEQ_LENGTH_SP,
    // Disequality extensionality
    // x != y => ( seq.len(x) != seq.len(y) or
    //             ( seq.nth(x, d) != seq.nth(y, d) ^ 0 <= d < seq.len(x) ) )
    STRINGS_DEQ_EXTENSIONALITY,
    //-------------------- codes solver
    // str.code(x) = -1 V str.code(x) != str.code(y) V x = y
    STRINGS_CODE_INJ,
    //-------------------- sequence update solver
    // update over unit
    STRINGS_ARRAY_UPDATE_UNIT,
    // update over conatenation
    STRINGS_ARRAY_UPDATE_CONCAT,
    // update over conatenation, inverse
    STRINGS_ARRAY_UPDATE_CONCAT_INVERSE,
    // nth over unit
    STRINGS_ARRAY_NTH_UNIT,
    // nth over conatenation
    STRINGS_ARRAY_NTH_CONCAT,
    // nth over extract
    STRINGS_ARRAY_NTH_EXTRACT,
    // nth over update
    STRINGS_ARRAY_NTH_UPDATE,
    // reasoning about the nth term from update term
    STRINGS_ARRAY_NTH_TERM_FROM_UPDATE,
    // reasoning about whether an update changes a term or not
    STRINGS_ARRAY_UPDATE_BOUND,
    // splitting about equality of sequences
    STRINGS_ARRAY_EQ_SPLIT,
    // nth over reverse
    STRINGS_ARRAY_NTH_REV,
    //-------------------- regexp solver
    // regular expression normal form conflict
    //   ( x in R ^ x = y ^ rewrite((str.in_re y R)) = false ) => false
    // where y is the normal form computed for x.
    STRINGS_RE_NF_CONFLICT,
    // regular expression unfolding
    // This is a general class of inferences of the form:
    //   (x in R) => F
    // where F is formula expressing the next step of checking whether x is in
    // R.  For example:
    //   (x in (R)*) =>
    //   x = "" V x in R V ( x = x1 ++ x2 ++ x3 ^ x1 in R ^ x2 in (R)* ^ x3 in R)
    STRINGS_RE_UNFOLD_POS,
    // Same as above, for negative memberships
    STRINGS_RE_UNFOLD_NEG,
    // intersection inclusion conflict
    //   (x in R1 ^ ~ x in R2) => false  where [[includes(R2,R1)]]
    // Where includes(R2,R1) is a heuristic check for whether R2 includes R1.
    STRINGS_RE_INTER_INCLUDE,
    // intersection conflict, using regexp intersection computation
    //   (x in R1 ^ x in R2) => false   where [[intersect(R1, R2) = empty]]
    STRINGS_RE_INTER_CONF,
    // intersection inference
    //   (x in R1 ^ y in R2 ^ x = y) => (x in re.inter(R1,R2))
    STRINGS_RE_INTER_INFER,
    // regular expression delta
    //   (x = "" ^ x in R) => C
    // where "" in R holds if and only if C holds.
    STRINGS_RE_DELTA,
    // regular expression delta conflict
    //   (x = "" ^ x in R) => false
    // where R does not accept the empty string.
    STRINGS_RE_DELTA_CONF,
    // regular expression derive ???
    STRINGS_RE_DERIVE,
    //-------------------- extended function solver
    // Standard extended function inferences from context-dependent rewriting
    // produced by constant substitutions. See Reynolds et al CAV 2017. These are
    // inferences of the form:
    //   X = Y => f(X) = t   when   rewrite( f(Y) ) = t
    // where X = Y is a vector of equalities, where some of Y may be constants.
    STRINGS_EXTF,
    // Same as above, for normal form substitutions.
    STRINGS_EXTF_N,
    // Decompositions based on extended function inferences from context-dependent
    // rewriting produced by constant substitutions. This is like the above, but
    // handles cases where the inferred predicate is not necessarily an equality
    // involving f(X). For example:
    //   x = "A" ^ contains( y ++ x, "B" ) => contains( y, "B" )
    // This is generally only inferred if contains( y, "B" ) is a known term in
    // the current context.
    STRINGS_EXTF_D,
    // Same as above, for normal form substitutions.
    STRINGS_EXTF_D_N,
    // Extended function equality rewrite. This is an inference of the form:
    //   t = s => P
    // where P is a predicate implied by rewrite( t = s ).
    // Typically, t is an application of an extended function and s is a constant.
    // It is generally only inferred if P is a predicate over known terms.
    STRINGS_EXTF_EQ_REW,
    // two terms rewrite to the same thing
    // in particular this is of the form (E1 ^ E2) => t1 = t2
    // where E1 => t1 = tr and E2 => t2 = tr.
    STRINGS_EXTF_REW_SAME,
    // contain transitive
    //   ( str.contains( s, t ) ^ ~contains( s, r ) ) => ~contains( t, r ).
    STRINGS_CTN_TRANS,
    // contain decompose
    //  str.contains( x, str.++( y1, ..., yn ) ) => str.contains( x, yi ) or
    //  ~str.contains( str.++( x1, ..., xn ), y ) => ~str.contains( xi, y )
    STRINGS_CTN_DECOMPOSE,
    // contain neg equal
    //   ( len( x ) = len( s ) ^ ~contains( x, s ) ) => x != s
    STRINGS_CTN_NEG_EQUAL,
    // contain positive
    //   str.contains( x, y ) => x = w1 ++ y ++ w2
    // where w1 and w2 are skolem variables.
    STRINGS_CTN_POS,
    // All reduction inferences of the form:
    //   f(x1, .., xn) = y ^ P(x1, ..., xn, y)
    // where f is an extended function, y is the purification variable for
    // f(x1, .., xn) and P is the reduction predicate for f
    // (see theory_strings_preprocess).
    STRINGS_REDUCTION,
    //-------------------- merge conflicts
    // prefix conflict
    STRINGS_PREFIX_CONFLICT,
    // minimized prefix conflict
    STRINGS_PREFIX_CONFLICT_MIN,
    // arithmetic bound conflict
    STRINGS_ARITH_BOUND_CONFLICT,
    //-------------------- other
    // a lemma added during term registration for an atomic term
    STRINGS_REGISTER_TERM_ATOMIC,
    // a lemma added during term registration
    STRINGS_REGISTER_TERM,
    // a split during collect model info
    STRINGS_CMI_SPLIT,
    // constant sequence purification
    STRINGS_CONST_SEQ_PURIFY,
    // regular expression equality equivalence
    STRINGS_RE_EQ_ELIM_EQUIV,
    //-------------------------------------- uf theory
    // Clause from the uf symmetry breaker
    UF_BREAK_SYMMETRY,
    // Lemma of the form
    // (~distinct(t1...tn) => ~blastDistinct(distinct(t1...tn))
    UF_NOT_DISTINCT_ELIM,
    // Conflict of the form (distinct(t1...tn) ^ ti = tj)
    UF_DISTINCT_DEQ,
    // Lemma of the form (~distinct(t1...tn) or ti != tj) sent during last call
    UF_DISTINCT_DEQ_MODEL,
    //-------------------- cardinality extension to UF
    // The inferences below are described in Reynolds' thesis 2013.
    // conflict of the form (card_T n) => (not (distinct t1 ... tn))
    UF_CARD_CLIQUE,
    // conflict of the form (not (card_T1 n1)) ^ ... (not (card_Tk nk)) ^ (card n)
    // where n1 + ... + nk >= n, where (card n) is a combined cardinality
    // constraint.
    UF_CARD_COMBINED,
    // (not (card_T n)) => (distinct t1 ... tn)
    UF_CARD_ENFORCE_NEGATIVE,
    // conflict of the form (not (card_T n)) ^ (card_T m) where n>m
    UF_CARD_SIMPLE_CONFLICT,
    // equality split requested by cardinality solver
    //  (or (= t1 t2) (not (= t1 t2))
    // to satisfy the cardinality constraints on the type of t1, t2.
    UF_CARD_SPLIT,
    //-------------------- end cardinality extension to UF
    //-------------------- HO extension to UF
    // A care graph split due to HO
    UF_HO_CG_SPLIT,
    // Encodes an n-ary application as a chain of binary HO_APPLY applications
    //   (= (f t1 ... tn) (@ (@ ... (@ f t1) ...) tn))
    UF_HO_APP_ENCODE,
    // A lemma corresponding to the definition of a skolem k used to convert
    // HO_APPLY terms to APPLY_UF terms. This is of the form:
    //   (forall x1 ... xn) (@ (@ k x1) ... xn) = t
    // where notice that t is a function whose free variables (if any) are
    // x1 ... xn.
    UF_HO_APP_CONV_SKOLEM,
    // Adds an extensionality lemma to witness that disequal functions have
    // different applications
    //   (not (= (f sk1 .. skn) (g sk1 .. skn))
    UF_HO_EXTENSIONALITY,
    //-------------------- model-construction specific part
    // These rules are necessary to ensure that we build models properly. For more
    // details see Section 3.3 of Barbosa et al. CADE'19.
    //
    // Enforces that a regular APPLY_UF term in the model is equal to its HO_APPLY
    // equivalent by adding the equality as a lemma
    //   (= (f t1 ... tn) (@ (@ ... (@ f t1) ...) tn))
    UF_HO_MODEL_APP_ENCODE,
    // Adds an extensionality lemma to witness that disequal functions have
    // different applications
    //   (not (= (f sk1 .. skn) (g sk1 .. skn))
    UF_HO_MODEL_EXTENSIONALITY,
    // equivalence of lambdas
    //   l1 = l2 => forall x. reduce(l1(x)) = reduce(l2(x))
    // This is applied when lambdas l1 and l2 are in the same eq class.
    UF_HO_LAMBDA_UNIV_EQ,
    // equivalence of a lambda and an ordinary function
    //   h = l => h(t) = reduce(l(t))
    // This is applied for each application h(t) in the equality engine, when
    // lambda l and ordinary function h are in the same eq class, and l does not
    // need lifting (see LambdaLift::needsLift).
    UF_HO_LAMBDA_APP_REDUCE,
    // Lazy lambda lifting
    //   h = l => forall x. h(x) = l(x)
    // This is applied when lambda l and ordinary function h are in the same eq
    // class, and l needs lifting (see LambdaLift::needsLift).
    UF_HO_LAMBDA_LAZY_LIFT,
    //-------------------- end HO extension to UF
    //-------------------- UF arith/bv conversions solver
    // range constraint for an unsigned bit-vector to integer conversion term
    UF_ARITH_BV_CONV_RANGE,
    // reductions of an arithmetic/bit-vector conversion term
    UF_ARITH_BV_CONV_REDUCTION,
    // value-based refinement of an arithmetic/bit-vector conversion term
    UF_ARITH_BV_CONV_VALUE_REFINE,
    //-------------------------------------- end uf theory
    //-------------------------------------- lemma from modules
    // From the partition generator
    PARTITION_GENERATOR_PARTITION,
    // From a plugin
    PLUGIN_LEMMA,
    //-------------------------------------- unknown
    UNKNOWN,
}

impl InferenceId {
    /// eikon: every identifier in order, for `static_cast<InferenceId>(index)`.
    pub const ALL: &[InferenceId] = &[
        Self::NONE,
        Self::INPUT,
        Self::EQ_CONSTANT_MERGE,
        Self::COMBINATION_SPLIT,
        Self::CONFLICT_REWRITE_LIT,
        Self::EXPLAINED_PROPAGATION,
        Self::THEORY_PP_SKOLEM_LEM,
        Self::EXTT_SIMPLIFY,
        Self::ARITH_BLACK_BOX,
        Self::ARITH_CONF_EQ,
        Self::ARITH_CONF_LOWER,
        Self::ARITH_CONF_TRICHOTOMY,
        Self::ARITH_CONF_UPPER,
        Self::ARITH_CONF_SIMPLEX,
        Self::ARITH_CONF_SOI_SIMPLEX,
        Self::ARITH_CONF_FACT_QUEUE,
        Self::ARITH_CONF_BRANCH_CUT,
        Self::ARITH_CONF_REPLAY_ASSERT,
        Self::ARITH_CONF_REPLAY_LOG,
        Self::ARITH_CONF_REPLAY_LOG_REC,
        Self::ARITH_CONF_UNATE_PROP,
        Self::ARITH_SPLIT_DEQ,
        Self::ARITH_EQUIV_ATOM,
        Self::ARITH_TIGHTEN_CEIL,
        Self::ARITH_TIGHTEN_FLOOR,
        Self::ARITH_APPROX_CUT,
        Self::ARITH_BB_LEMMA,
        Self::ARITH_DIO_CUT,
        Self::ARITH_DIO_DECOMPOSITION,
        Self::ARITH_UNATE,
        Self::ARITH_ROW_IMPL,
        Self::ARITH_SPLIT_FOR_NL_MODEL,
        Self::ARITH_DEMAND_RESTART,
        Self::ARITH_PP_ELIM_OPERATORS,
        Self::ARITH_PP_ELIM_OPERATORS_LEMMA,
        Self::ARITH_NL_SHARED_TERM_SPLIT,
        Self::ARITH_NL_SHARED_TERM_FACTOR_SPLIT,
        Self::ARITH_NL_SPLIT_ZERO,
        Self::ARITH_NL_SIGN,
        Self::ARITH_NL_COMPARISON,
        Self::ARITH_NL_INFER_BOUNDS_NT,
        Self::ARITH_NL_FACTOR,
        Self::ARITH_NL_RES_INFER_BOUNDS,
        Self::ARITH_NL_TANGENT_PLANE,
        Self::ARITH_NL_FLATTEN_MON,
        Self::ARITH_NL_POW2_INIT_REFINE,
        Self::ARITH_NL_POW2_VALUE_REFINE,
        Self::ARITH_NL_POW2_MONOTONE_REFINE,
        Self::ARITH_NL_POW2_DIV0_CASE_REFINE,
        Self::ARITH_NL_POW2_LOWER_BOUND_CASE_REFINE,
        Self::ARRAYS_EXT,
        Self::ARRAYS_READ_OVER_WRITE,
        Self::ARRAYS_READ_OVER_WRITE_1,
        Self::ARRAYS_READ_OVER_WRITE_CONTRA,
        Self::ARRAYS_CONST_ARRAY_DEFAULT,
        Self::ARRAYS_EQ_TAUTOLOGY,
        Self::BV_BITBLAST_CONFLICT,
        Self::BV_BITBLAST_INTERNAL_EAGER_LEMMA,
        Self::BV_BITBLAST_INTERNAL_BITBLAST_LEMMA,
        Self::DATATYPES_PURIFY,
        Self::DATATYPES_UNIF,
        Self::DATATYPES_INST,
        Self::DATATYPES_SPLIT,
        Self::DATATYPES_BINARY_SPLIT,
        Self::DATATYPES_LABEL_EXH,
        Self::DATATYPES_COLLAPSE_SEL,
        Self::DATATYPES_CLASH_CONFLICT,
        Self::DATATYPES_TESTER_CONFLICT,
        Self::DATATYPES_TESTER_MERGE_CONFLICT,
        Self::DATATYPES_BISIMILAR,
        Self::DATATYPES_REC_SINGLETON_EQ,
        Self::DATATYPES_REC_SINGLETON_FORCE_DEQ,
        Self::DATATYPES_CYCLE,
        Self::DATATYPES_HEIGHT_ZERO,
        Self::DATATYPES_SYGUS_SYM_BREAK,
        Self::DATATYPES_SYGUS_CDEP_SYM_BREAK,
        Self::DATATYPES_SYGUS_ENUM_SYM_BREAK,
        Self::DATATYPES_SYGUS_SIMPLE_SYM_BREAK,
        Self::DATATYPES_SYGUS_FAIR_SIZE,
        Self::DATATYPES_SYGUS_FAIR_SIZE_CONFLICT,
        Self::DATATYPES_SYGUS_VAR_AGNOSTIC,
        Self::DATATYPES_SYGUS_VALUE_CORRECTION,
        Self::DATATYPES_SYGUS_MT_BOUND,
        Self::DATATYPES_SYGUS_MT_POS,
        Self::QUANTIFIERS_INST_E_MATCHING,
        Self::QUANTIFIERS_INST_E_MATCHING_SIMPLE,
        Self::QUANTIFIERS_INST_E_MATCHING_MT,
        Self::QUANTIFIERS_INST_E_MATCHING_MTL,
        Self::QUANTIFIERS_INST_E_MATCHING_HO,
        Self::QUANTIFIERS_INST_E_MATCHING_VAR_GEN,
        Self::QUANTIFIERS_INST_E_MATCHING_RELATIONAL,
        Self::QUANTIFIERS_INST_CBQI_CONFLICT,
        Self::QUANTIFIERS_INST_CBQI_PROP,
        Self::QUANTIFIERS_INST_SUB_CONFLICT,
        Self::QUANTIFIERS_SUB_UC,
        Self::QUANTIFIERS_INST_FMF_EXH,
        Self::QUANTIFIERS_INST_FMF_FMC,
        Self::QUANTIFIERS_INST_FMF_FMC_EXH,
        Self::QUANTIFIERS_INST_CEGQI,
        Self::QUANTIFIERS_INST_SYQI,
        Self::QUANTIFIERS_INST_MBQI,
        Self::QUANTIFIERS_INST_MBQI_ENUM,
        Self::QUANTIFIERS_INST_ENUM,
        Self::QUANTIFIERS_INST_POOL,
        Self::QUANTIFIERS_INST_POOL_TUPLE,
        Self::QUANTIFIERS_BINT_PROXY,
        Self::QUANTIFIERS_BINT_MIN_NG,
        Self::QUANTIFIERS_CEGQI_CEX,
        Self::QUANTIFIERS_CEGQI_CEX_AUX,
        Self::QUANTIFIERS_CEGQI_NESTED_QE,
        Self::QUANTIFIERS_CEGQI_CEX_DEP,
        Self::QUANTIFIERS_CEGQI_VTS_LB_DELTA,
        Self::QUANTIFIERS_CEGQI_VTS_UB_DELTA,
        Self::QUANTIFIERS_CEGQI_VTS_LB_INF,
        Self::QUANTIFIERS_MBQI_ENUM_CHOICE,
        Self::QUANTIFIERS_SYQI_CEX,
        Self::QUANTIFIERS_SYQI_EVAL_UNFOLD,
        Self::QUANTIFIERS_SYGUS_ENUM_ACTIVE_GUARD_SPLIT,
        Self::QUANTIFIERS_SYGUS_ACTIVE_GEN_EXCLUDE_CURRENT,
        Self::QUANTIFIERS_SYGUS_STREAM_EXCLUDE_CURRENT,
        Self::QUANTIFIERS_SYGUS_INC_EXCLUDE_CURRENT,
        Self::QUANTIFIERS_SYGUS_SC_EXCLUDE_CURRENT,
        Self::QUANTIFIERS_SYGUS_NO_VERIFY_EXCLUDE_CURRENT,
        Self::QUANTIFIERS_SYGUS_REPEAT_CEX_EXCLUDE_CURRENT,
        Self::QUANTIFIERS_SYGUS_EXAMPLE_INFER_CONTRA,
        Self::QUANTIFIERS_SYGUS_SI_INFEASIBLE,
        Self::QUANTIFIERS_SYGUS_UNIF_PI_INTER_ENUM_SB,
        Self::QUANTIFIERS_SYGUS_UNIF_PI_SEPARATION,
        Self::QUANTIFIERS_SYGUS_UNIF_PI_FAIR_SIZE,
        Self::QUANTIFIERS_SYGUS_UNIF_PI_REM_OPS,
        Self::QUANTIFIERS_SYGUS_UNIF_PI_ENUM_SB,
        Self::QUANTIFIERS_SYGUS_UNIF_PI_DOMAIN,
        Self::QUANTIFIERS_SYGUS_UNIF_PI_COND_EXCLUDE,
        Self::QUANTIFIERS_SYGUS_UNIF_PI_REFINEMENT,
        Self::QUANTIFIERS_SYGUS_CEGIS_UCL_SYM_BREAK,
        Self::QUANTIFIERS_SYGUS_CEGIS_UCL_EXCLUDE,
        Self::QUANTIFIERS_SYGUS_REPAIR_CONST_EXCLUDE,
        Self::QUANTIFIERS_SYGUS_CEGIS_REFINE,
        Self::QUANTIFIERS_SYGUS_CEGIS_REFINE_SAMPLE,
        Self::QUANTIFIERS_SYGUS_REFINE_EVAL,
        Self::QUANTIFIERS_SYGUS_EVAL_UNFOLD,
        Self::QUANTIFIERS_SYGUS_PBE_EXCLUDE,
        Self::QUANTIFIERS_SYGUS_PBE_CONSTRUCT_SOL,
        Self::QUANTIFIERS_SYGUS_COMPLETE_ENUM,
        Self::QUANTIFIERS_SYGUS_SC_INFEASIBLE,
        Self::QUANTIFIERS_SYGUS_NO_WF_GRAMMAR,
        Self::QUANTIFIERS_DSPLIT,
        Self::QUANTIFIERS_CONJ_GEN_SPLIT,
        Self::QUANTIFIERS_CONJ_GEN_GT_ENUM,
        Self::QUANTIFIERS_SKOLEMIZE,
        Self::QUANTIFIERS_REDUCE_ALPHA_EQ,
        Self::QUANTIFIERS_HO_MATCH_PRED,
        Self::QUANTIFIERS_HO_PURIFY,
        Self::QUANTIFIERS_PARTIAL_TRIGGER_REDUCE,
        Self::QUANTIFIERS_GT_PURIFY,
        Self::QUANTIFIERS_TDB_DEQ_CONG,
        Self::QUANTIFIERS_CEGQI_WITNESS,
        Self::SETS_SKOLEM,
        Self::SETS_CG_SPLIT,
        Self::SETS_CHOOSE_MEMBER,
        Self::SETS_DEQ,
        Self::SETS_DOWN_CLOSURE,
        Self::SETS_EQ_CONFLICT,
        Self::SETS_EQ_MEM,
        Self::SETS_EQ_MEM_CONFLICT,
        Self::SETS_MEM_EQ,
        Self::SETS_MEM_EQ_CONFLICT,
        Self::SETS_PROXY,
        Self::SETS_PROXY_SINGLETON,
        Self::SETS_SINGLETON_EQ,
        Self::SETS_UP_CLOSURE,
        Self::SETS_UP_CLOSURE_2,
        Self::SETS_CARD_SPLIT_EMPTY,
        Self::SETS_CARD_SPLIT_EQ,
        Self::SETS_CARD_CYCLE,
        Self::SETS_CARD_EQUAL,
        Self::SETS_CARD_GRAPH_EMP,
        Self::SETS_CARD_GRAPH_EMP_PARENT,
        Self::SETS_CARD_GRAPH_EQ_PARENT,
        Self::SETS_CARD_GRAPH_EQ_PARENT_2,
        Self::SETS_CARD_GRAPH_PARENT_SINGLETON,
        Self::SETS_CARD_MINIMAL,
        Self::SETS_CARD_NEGATIVE_MEMBER,
        Self::SETS_CARD_POSITIVE,
        Self::SETS_CARD_UNIV_SUPERSET,
        Self::SETS_CARD_UNIV_TYPE,
        Self::STRINGS_I_NORM_S,
        Self::STRINGS_I_CONST_MERGE,
        Self::STRINGS_I_CONST_CONFLICT,
        Self::STRINGS_I_CYCLE_CONFLICT,
        Self::STRINGS_I_NORM,
        Self::STRINGS_UNIT_SPLIT,
        Self::STRINGS_UNIT_INJ_OOB,
        Self::STRINGS_UNIT_INJ,
        Self::STRINGS_UNIT_CONST_CONFLICT,
        Self::STRINGS_UNIT_INJ_DEQ,
        Self::STRINGS_CARD_SP,
        Self::STRINGS_CARDINALITY,
        Self::STRINGS_I_CYCLE_E,
        Self::STRINGS_I_CYCLE,
        Self::STRINGS_F_CONST,
        Self::STRINGS_F_UNIFY,
        Self::STRINGS_F_ENDPOINT_EMP,
        Self::STRINGS_F_ENDPOINT_EQ,
        Self::STRINGS_F_NCTN,
        Self::STRINGS_N_EQ_CONF,
        Self::STRINGS_N_ENDPOINT_EMP,
        Self::STRINGS_N_UNIFY,
        Self::STRINGS_N_ENDPOINT_EQ,
        Self::STRINGS_N_CONST,
        Self::STRINGS_INFER_EMP,
        Self::STRINGS_SSPLIT_CST_PROP,
        Self::STRINGS_SSPLIT_VAR_PROP,
        Self::STRINGS_LEN_SPLIT,
        Self::STRINGS_LEN_SPLIT_EMP,
        Self::STRINGS_SSPLIT_CST,
        Self::STRINGS_SSPLIT_VAR,
        Self::STRINGS_FLOOP,
        Self::STRINGS_FLOOP_CONFLICT,
        Self::STRINGS_NORMAL_FORM,
        Self::STRINGS_N_NCTN,
        Self::STRINGS_LEN_NORM,
        Self::STRINGS_DEQ_DISL_EMP_SPLIT,
        Self::STRINGS_DEQ_DISL_FIRST_CHAR_EQ_SPLIT,
        Self::STRINGS_DEQ_DISL_FIRST_CHAR_STRING_SPLIT,
        Self::STRINGS_DEQ_DISL_STRINGS_SPLIT,
        Self::STRINGS_DEQ_STRINGS_EQ,
        Self::STRINGS_DEQ_LENS_EQ,
        Self::STRINGS_DEQ_NORM_EMP,
        Self::STRINGS_DEQ_LENGTH_SP,
        Self::STRINGS_DEQ_EXTENSIONALITY,
        Self::STRINGS_CODE_INJ,
        Self::STRINGS_ARRAY_UPDATE_UNIT,
        Self::STRINGS_ARRAY_UPDATE_CONCAT,
        Self::STRINGS_ARRAY_UPDATE_CONCAT_INVERSE,
        Self::STRINGS_ARRAY_NTH_UNIT,
        Self::STRINGS_ARRAY_NTH_CONCAT,
        Self::STRINGS_ARRAY_NTH_EXTRACT,
        Self::STRINGS_ARRAY_NTH_UPDATE,
        Self::STRINGS_ARRAY_NTH_TERM_FROM_UPDATE,
        Self::STRINGS_ARRAY_UPDATE_BOUND,
        Self::STRINGS_ARRAY_EQ_SPLIT,
        Self::STRINGS_ARRAY_NTH_REV,
        Self::STRINGS_RE_NF_CONFLICT,
        Self::STRINGS_RE_UNFOLD_POS,
        Self::STRINGS_RE_UNFOLD_NEG,
        Self::STRINGS_RE_INTER_INCLUDE,
        Self::STRINGS_RE_INTER_CONF,
        Self::STRINGS_RE_INTER_INFER,
        Self::STRINGS_RE_DELTA,
        Self::STRINGS_RE_DELTA_CONF,
        Self::STRINGS_RE_DERIVE,
        Self::STRINGS_EXTF,
        Self::STRINGS_EXTF_N,
        Self::STRINGS_EXTF_D,
        Self::STRINGS_EXTF_D_N,
        Self::STRINGS_EXTF_EQ_REW,
        Self::STRINGS_EXTF_REW_SAME,
        Self::STRINGS_CTN_TRANS,
        Self::STRINGS_CTN_DECOMPOSE,
        Self::STRINGS_CTN_NEG_EQUAL,
        Self::STRINGS_CTN_POS,
        Self::STRINGS_REDUCTION,
        Self::STRINGS_PREFIX_CONFLICT,
        Self::STRINGS_PREFIX_CONFLICT_MIN,
        Self::STRINGS_ARITH_BOUND_CONFLICT,
        Self::STRINGS_REGISTER_TERM_ATOMIC,
        Self::STRINGS_REGISTER_TERM,
        Self::STRINGS_CMI_SPLIT,
        Self::STRINGS_CONST_SEQ_PURIFY,
        Self::STRINGS_RE_EQ_ELIM_EQUIV,
        Self::UF_BREAK_SYMMETRY,
        Self::UF_NOT_DISTINCT_ELIM,
        Self::UF_DISTINCT_DEQ,
        Self::UF_DISTINCT_DEQ_MODEL,
        Self::UF_CARD_CLIQUE,
        Self::UF_CARD_COMBINED,
        Self::UF_CARD_ENFORCE_NEGATIVE,
        Self::UF_CARD_SIMPLE_CONFLICT,
        Self::UF_CARD_SPLIT,
        Self::UF_HO_CG_SPLIT,
        Self::UF_HO_APP_ENCODE,
        Self::UF_HO_APP_CONV_SKOLEM,
        Self::UF_HO_EXTENSIONALITY,
        Self::UF_HO_MODEL_APP_ENCODE,
        Self::UF_HO_MODEL_EXTENSIONALITY,
        Self::UF_HO_LAMBDA_UNIV_EQ,
        Self::UF_HO_LAMBDA_APP_REDUCE,
        Self::UF_HO_LAMBDA_LAZY_LIFT,
        Self::UF_ARITH_BV_CONV_RANGE,
        Self::UF_ARITH_BV_CONV_REDUCTION,
        Self::UF_ARITH_BV_CONV_VALUE_REFINE,
        Self::PARTITION_GENERATOR_PARTITION,
        Self::PLUGIN_LEMMA,
        Self::UNKNOWN,
    ];

    /// Converts an inference to a string.
    ///
    /// @param i The inference
    /// @return The name of the inference
    pub fn toString(self) -> &'static str {
        match self {
            Self::NONE => "NONE",
            Self::INPUT => "INPUT",
            Self::EQ_CONSTANT_MERGE => "EQ_CONSTANT_MERGE",
            Self::COMBINATION_SPLIT => "COMBINATION_SPLIT",
            Self::CONFLICT_REWRITE_LIT => "CONFLICT_REWRITE_LIT",
            Self::EXPLAINED_PROPAGATION => "EXPLAINED_PROPAGATION",
            Self::THEORY_PP_SKOLEM_LEM => "THEORY_PP_SKOLEM_LEM",
            Self::EXTT_SIMPLIFY => "EXTT_SIMPLIFY",
            Self::ARITH_BLACK_BOX => "ARITH_BLACK_BOX",
            Self::ARITH_CONF_EQ => "ARITH_CONF_EQ",
            Self::ARITH_CONF_LOWER => "ARITH_CONF_LOWER",
            Self::ARITH_CONF_TRICHOTOMY => "ARITH_CONF_TRICHOTOMY",
            Self::ARITH_CONF_UPPER => "ARITH_CONF_UPPER",
            Self::ARITH_CONF_SIMPLEX => "ARITH_CONF_SIMPLEX",
            Self::ARITH_CONF_SOI_SIMPLEX => "ARITH_CONF_SOI_SIMPLEX",
            Self::ARITH_CONF_FACT_QUEUE => "ARITH_CONF_FACT_QUEUE",
            Self::ARITH_CONF_BRANCH_CUT => "ARITH_CONF_BRANCH_CUT",
            Self::ARITH_CONF_REPLAY_ASSERT => "ARITH_CONF_REPLAY_ASSERT",
            Self::ARITH_CONF_REPLAY_LOG => "ARITH_CONF_REPLAY_LOG",
            Self::ARITH_CONF_REPLAY_LOG_REC => "ARITH_CONF_REPLAY_LOG_REC",
            Self::ARITH_CONF_UNATE_PROP => "ARITH_CONF_UNATE_PROP",
            Self::ARITH_SPLIT_DEQ => "ARITH_SPLIT_DEQ",
            Self::ARITH_EQUIV_ATOM => "ARITH_EQUIV_ATOM",
            Self::ARITH_TIGHTEN_CEIL => "ARITH_TIGHTEN_CEIL",
            Self::ARITH_TIGHTEN_FLOOR => "ARITH_TIGHTEN_FLOOR",
            Self::ARITH_APPROX_CUT => "ARITH_APPROX_CUT",
            Self::ARITH_BB_LEMMA => "ARITH_BB_LEMMA",
            Self::ARITH_DIO_CUT => "ARITH_DIO_CUT",
            Self::ARITH_DIO_DECOMPOSITION => "ARITH_DIO_DECOMPOSITION",
            Self::ARITH_UNATE => "ARITH_UNATE",
            Self::ARITH_ROW_IMPL => "ARITH_ROW_IMPL",
            Self::ARITH_SPLIT_FOR_NL_MODEL => "ARITH_SPLIT_FOR_NL_MODEL",
            Self::ARITH_DEMAND_RESTART => "ARITH_DEMAND_RESTART",
            Self::ARITH_PP_ELIM_OPERATORS => "ARITH_PP_ELIM_OPERATORS",
            Self::ARITH_PP_ELIM_OPERATORS_LEMMA => "ARITH_PP_ELIM_OPERATORS_LEMMA",
            Self::ARITH_NL_SHARED_TERM_SPLIT => "ARITH_NL_SHARED_TERM_SPLIT",
            Self::ARITH_NL_SHARED_TERM_FACTOR_SPLIT => "ARITH_NL_SHARED_TERM_FACTOR_SPLIT",
            Self::ARITH_NL_SPLIT_ZERO => "ARITH_NL_SPLIT_ZERO",
            Self::ARITH_NL_SIGN => "ARITH_NL_SIGN",
            Self::ARITH_NL_COMPARISON => "ARITH_NL_COMPARISON",
            Self::ARITH_NL_INFER_BOUNDS_NT => "ARITH_NL_INFER_BOUNDS_NT",
            Self::ARITH_NL_FACTOR => "ARITH_NL_FACTOR",
            Self::ARITH_NL_RES_INFER_BOUNDS => "ARITH_NL_RES_INFER_BOUNDS",
            Self::ARITH_NL_TANGENT_PLANE => "ARITH_NL_TANGENT_PLANE",
            Self::ARITH_NL_FLATTEN_MON => "ARITH_NL_FLATTEN_MON",
            Self::ARITH_NL_POW2_INIT_REFINE => "ARITH_NL_POW2_INIT_REFINE",
            Self::ARITH_NL_POW2_VALUE_REFINE => "ARITH_NL_POW2_VALUE_REFINE",
            Self::ARITH_NL_POW2_MONOTONE_REFINE => "ARITH_NL_POW2_MONOTONE_REFINE",
            Self::ARITH_NL_POW2_DIV0_CASE_REFINE => "ARITH_NL_POW2_DIV0_CASE_REFINE",
            Self::ARITH_NL_POW2_LOWER_BOUND_CASE_REFINE => "ARITH_NL_POW2_LOWER_BOUND_CASE_REFINE",
            Self::ARRAYS_EXT => "ARRAYS_EXT",
            Self::ARRAYS_READ_OVER_WRITE => "ARRAYS_READ_OVER_WRITE",
            Self::ARRAYS_READ_OVER_WRITE_1 => "ARRAYS_READ_OVER_WRITE_1",
            Self::ARRAYS_READ_OVER_WRITE_CONTRA => "ARRAYS_READ_OVER_WRITE_CONTRA",
            Self::ARRAYS_CONST_ARRAY_DEFAULT => "ARRAYS_CONST_ARRAY_DEFAULT",
            Self::ARRAYS_EQ_TAUTOLOGY => "ARRAYS_EQ_TAUTOLOGY",
            Self::BV_BITBLAST_CONFLICT => "BV_BITBLAST_CONFLICT",
            Self::BV_BITBLAST_INTERNAL_EAGER_LEMMA => "BV_BITBLAST_EAGER_LEMMA",
            Self::BV_BITBLAST_INTERNAL_BITBLAST_LEMMA => "BV_BITBLAST_INTERNAL_BITBLAST_LEMMA",
            Self::DATATYPES_PURIFY => "DATATYPES_PURIFY",
            Self::DATATYPES_UNIF => "DATATYPES_UNIF",
            Self::DATATYPES_INST => "DATATYPES_INST",
            Self::DATATYPES_SPLIT => "DATATYPES_SPLIT",
            Self::DATATYPES_BINARY_SPLIT => "DATATYPES_BINARY_SPLIT",
            Self::DATATYPES_LABEL_EXH => "DATATYPES_LABEL_EXH",
            Self::DATATYPES_COLLAPSE_SEL => "DATATYPES_COLLAPSE_SEL",
            Self::DATATYPES_CLASH_CONFLICT => "DATATYPES_CLASH_CONFLICT",
            Self::DATATYPES_TESTER_CONFLICT => "DATATYPES_TESTER_CONFLICT",
            Self::DATATYPES_TESTER_MERGE_CONFLICT => "DATATYPES_TESTER_MERGE_CONFLICT",
            Self::DATATYPES_BISIMILAR => "DATATYPES_BISIMILAR",
            Self::DATATYPES_REC_SINGLETON_EQ => "DATATYPES_REC_SINGLETON_EQ",
            Self::DATATYPES_REC_SINGLETON_FORCE_DEQ => "DATATYPES_REC_SINGLETON_FORCE_DEQ",
            Self::DATATYPES_CYCLE => "DATATYPES_CYCLE",
            Self::DATATYPES_HEIGHT_ZERO => "DATATYPES_HEIGHT_ZERO",
            Self::DATATYPES_SYGUS_SYM_BREAK => "DATATYPES_SYGUS_SYM_BREAK",
            Self::DATATYPES_SYGUS_CDEP_SYM_BREAK => "DATATYPES_SYGUS_CDEP_SYM_BREAK",
            Self::DATATYPES_SYGUS_ENUM_SYM_BREAK => "DATATYPES_SYGUS_ENUM_SYM_BREAK",
            Self::DATATYPES_SYGUS_SIMPLE_SYM_BREAK => "DATATYPES_SYGUS_SIMPLE_SYM_BREAK",
            Self::DATATYPES_SYGUS_FAIR_SIZE => "DATATYPES_SYGUS_FAIR_SIZE",
            Self::DATATYPES_SYGUS_FAIR_SIZE_CONFLICT => "DATATYPES_SYGUS_FAIR_SIZE_CONFLICT",
            Self::DATATYPES_SYGUS_VAR_AGNOSTIC => "DATATYPES_SYGUS_VAR_AGNOSTIC",
            Self::DATATYPES_SYGUS_VALUE_CORRECTION => "DATATYPES_SYGUS_VALUE_CORRECTION",
            Self::DATATYPES_SYGUS_MT_BOUND => "DATATYPES_SYGUS_MT_BOUND",
            Self::DATATYPES_SYGUS_MT_POS => "DATATYPES_SYGUS_MT_POS",
            Self::QUANTIFIERS_INST_E_MATCHING => "QUANTIFIERS_INST_E_MATCHING",
            Self::QUANTIFIERS_INST_E_MATCHING_SIMPLE => "QUANTIFIERS_INST_E_MATCHING_SIMPLE",
            Self::QUANTIFIERS_INST_E_MATCHING_MT => "QUANTIFIERS_INST_E_MATCHING_MT",
            Self::QUANTIFIERS_INST_E_MATCHING_MTL => "QUANTIFIERS_INST_E_MATCHING_MTL",
            Self::QUANTIFIERS_INST_E_MATCHING_HO => "QUANTIFIERS_INST_E_MATCHING_HO",
            Self::QUANTIFIERS_INST_E_MATCHING_VAR_GEN => "QUANTIFIERS_INST_E_MATCHING_VAR_GEN",
            Self::QUANTIFIERS_INST_E_MATCHING_RELATIONAL => {
                "QUANTIFIERS_INST_E_MATCHING_RELATIONAL"
            }
            Self::QUANTIFIERS_INST_CBQI_CONFLICT => "QUANTIFIERS_INST_CBQI_CONFLICT",
            Self::QUANTIFIERS_INST_CBQI_PROP => "QUANTIFIERS_INST_CBQI_PROP",
            Self::QUANTIFIERS_INST_SUB_CONFLICT => "QUANTIFIERS_INST_SUB_CONFLICT",
            Self::QUANTIFIERS_SUB_UC => "QUANTIFIERS_SUB_UC",
            Self::QUANTIFIERS_INST_FMF_EXH => "QUANTIFIERS_INST_FMF_EXH",
            Self::QUANTIFIERS_INST_FMF_FMC => "QUANTIFIERS_INST_FMF_FMC",
            Self::QUANTIFIERS_INST_FMF_FMC_EXH => "QUANTIFIERS_INST_FMF_FMC_EXH",
            Self::QUANTIFIERS_INST_CEGQI => "QUANTIFIERS_INST_CEGQI",
            Self::QUANTIFIERS_INST_SYQI => "QUANTIFIERS_INST_SYQI",
            Self::QUANTIFIERS_INST_MBQI => "QUANTIFIERS_INST_MBQI",
            Self::QUANTIFIERS_INST_MBQI_ENUM => "QUANTIFIERS_INST_MBQI_ENUM",
            Self::QUANTIFIERS_INST_ENUM => "QUANTIFIERS_INST_ENUM",
            Self::QUANTIFIERS_INST_POOL => "QUANTIFIERS_INST_POOL",
            Self::QUANTIFIERS_INST_POOL_TUPLE => "QUANTIFIERS_INST_POOL_TUPLE",
            Self::QUANTIFIERS_BINT_PROXY => "QUANTIFIERS_BINT_PROXY",
            Self::QUANTIFIERS_BINT_MIN_NG => "QUANTIFIERS_BINT_MIN_NG",
            Self::QUANTIFIERS_CEGQI_CEX => "QUANTIFIERS_CEGQI_CEX",
            Self::QUANTIFIERS_CEGQI_CEX_AUX => "QUANTIFIERS_CEGQI_CEX_AUX",
            Self::QUANTIFIERS_CEGQI_NESTED_QE => "QUANTIFIERS_CEGQI_NESTED_QE",
            Self::QUANTIFIERS_CEGQI_CEX_DEP => "QUANTIFIERS_CEGQI_CEX_DEP",
            Self::QUANTIFIERS_CEGQI_VTS_LB_DELTA => "QUANTIFIERS_CEGQI_VTS_LB_DELTA",
            Self::QUANTIFIERS_CEGQI_VTS_UB_DELTA => "QUANTIFIERS_CEGQI_VTS_UB_DELTA",
            Self::QUANTIFIERS_CEGQI_VTS_LB_INF => "QUANTIFIERS_CEGQI_VTS_LB_INF",
            Self::QUANTIFIERS_MBQI_ENUM_CHOICE => "QUANTIFIERS_MBQI_ENUM_CHOICE",
            Self::QUANTIFIERS_SYQI_CEX => "QUANTIFIERS_SYQI_CEX",
            Self::QUANTIFIERS_SYQI_EVAL_UNFOLD => "QUANTIFIERS_SYQI_EVAL_UNFOLD",
            Self::QUANTIFIERS_SYGUS_ENUM_ACTIVE_GUARD_SPLIT => {
                "QUANTIFIERS_SYGUS_ENUM_ACTIVE_GUARD_SPLIT"
            }
            Self::QUANTIFIERS_SYGUS_ACTIVE_GEN_EXCLUDE_CURRENT => {
                "QUANTIFIERS_SYGUS_ACTIVE_GEN_EXCLUDE_CURRENT"
            }
            Self::QUANTIFIERS_SYGUS_STREAM_EXCLUDE_CURRENT => {
                "QUANTIFIERS_SYGUS_STREAM_EXCLUDE_CURRENT"
            }
            Self::QUANTIFIERS_SYGUS_INC_EXCLUDE_CURRENT => "QUANTIFIERS_SYGUS_INC_EXCLUDE_CURRENT",
            Self::QUANTIFIERS_SYGUS_SC_EXCLUDE_CURRENT => "QUANTIFIERS_SYGUS_SC_EXCLUDE_CURRENT",
            Self::QUANTIFIERS_SYGUS_NO_VERIFY_EXCLUDE_CURRENT => {
                "QUANTIFIERS_SYGUS_NO_VERIFY_EXCLUDE_CURRENT"
            }
            Self::QUANTIFIERS_SYGUS_REPEAT_CEX_EXCLUDE_CURRENT => {
                "QUANTIFIERS_SYGUS_REPEAT_CEX_EXCLUDE_CURRENT"
            }
            Self::QUANTIFIERS_SYGUS_EXAMPLE_INFER_CONTRA => {
                "QUANTIFIERS_SYGUS_EXAMPLE_INFER_CONTRA"
            }
            Self::QUANTIFIERS_SYGUS_SI_INFEASIBLE => "QUANTIFIERS_SYGUS_SI_INFEASIBLE",
            Self::QUANTIFIERS_SYGUS_UNIF_PI_INTER_ENUM_SB => {
                "QUANTIFIERS_SYGUS_UNIF_PI_INTER_ENUM_SB"
            }
            Self::QUANTIFIERS_SYGUS_UNIF_PI_SEPARATION => "QUANTIFIERS_SYGUS_UNIF_PI_SEPARATION",
            Self::QUANTIFIERS_SYGUS_UNIF_PI_FAIR_SIZE => "QUANTIFIERS_SYGUS_UNIF_PI_FAIR_SIZE",
            Self::QUANTIFIERS_SYGUS_UNIF_PI_REM_OPS => "QUANTIFIERS_SYGUS_UNIF_PI_REM_OPS",
            Self::QUANTIFIERS_SYGUS_UNIF_PI_ENUM_SB => "QUANTIFIERS_SYGUS_UNIF_PI_ENUM_SB",
            Self::QUANTIFIERS_SYGUS_UNIF_PI_DOMAIN => "QUANTIFIERS_SYGUS_UNIF_PI_DOMAIN",
            Self::QUANTIFIERS_SYGUS_UNIF_PI_COND_EXCLUDE => {
                "QUANTIFIERS_SYGUS_UNIF_PI_COND_EXCLUDE"
            }
            Self::QUANTIFIERS_SYGUS_UNIF_PI_REFINEMENT => "QUANTIFIERS_SYGUS_UNIF_PI_REFINEMENT",
            Self::QUANTIFIERS_SYGUS_CEGIS_UCL_SYM_BREAK => "QUANTIFIERS_SYGUS_CEGIS_UCL_SYM_BREAK",
            Self::QUANTIFIERS_SYGUS_CEGIS_UCL_EXCLUDE => "QUANTIFIERS_SYGUS_CEGIS_UCL_EXCLUDE",
            Self::QUANTIFIERS_SYGUS_REPAIR_CONST_EXCLUDE => {
                "QUANTIFIERS_SYGUS_REPAIR_CONST_EXCLUDE"
            }
            Self::QUANTIFIERS_SYGUS_CEGIS_REFINE => "QUANTIFIERS_SYGUS_CEGIS_REFINE",
            Self::QUANTIFIERS_SYGUS_CEGIS_REFINE_SAMPLE => "QUANTIFIERS_SYGUS_CEGIS_REFINE_SAMPLE",
            Self::QUANTIFIERS_SYGUS_REFINE_EVAL => "QUANTIFIERS_SYGUS_REFINE_EVAL",
            Self::QUANTIFIERS_SYGUS_EVAL_UNFOLD => "QUANTIFIERS_SYGUS_EVAL_UNFOLD",
            Self::QUANTIFIERS_SYGUS_PBE_EXCLUDE => "QUANTIFIERS_SYGUS_PBE_EXCLUDE",
            Self::QUANTIFIERS_SYGUS_PBE_CONSTRUCT_SOL => "QUANTIFIERS_SYGUS_PBE_CONSTRUCT_SOL",
            Self::QUANTIFIERS_SYGUS_COMPLETE_ENUM => "QUANTIFIERS_SYGUS_COMPLETE_ENUM",
            Self::QUANTIFIERS_SYGUS_SC_INFEASIBLE => "QUANTIFIERS_SYGUS_SC_INFEASIBLE",
            Self::QUANTIFIERS_SYGUS_NO_WF_GRAMMAR => "QUANTIFIERS_SYGUS_NO_WF_GRAMMAR",
            Self::QUANTIFIERS_DSPLIT => "QUANTIFIERS_DSPLIT",
            Self::QUANTIFIERS_CONJ_GEN_SPLIT => "QUANTIFIERS_CONJ_GEN_SPLIT",
            Self::QUANTIFIERS_CONJ_GEN_GT_ENUM => "QUANTIFIERS_CONJ_GEN_GT_ENUM",
            Self::QUANTIFIERS_SKOLEMIZE => "QUANTIFIERS_SKOLEMIZE",
            Self::QUANTIFIERS_REDUCE_ALPHA_EQ => "QUANTIFIERS_REDUCE_ALPHA_EQ",
            Self::QUANTIFIERS_HO_MATCH_PRED => "QUANTIFIERS_HO_MATCH_PRED",
            Self::QUANTIFIERS_HO_PURIFY => "QUANTIFIERS_HO_PURIFY",
            Self::QUANTIFIERS_PARTIAL_TRIGGER_REDUCE => "QUANTIFIERS_PARTIAL_TRIGGER_REDUCE",
            Self::QUANTIFIERS_GT_PURIFY => "QUANTIFIERS_GT_PURIFY",
            Self::QUANTIFIERS_TDB_DEQ_CONG => "QUANTIFIERS_TDB_DEQ_CONG",
            Self::QUANTIFIERS_CEGQI_WITNESS => "QUANTIFIERS_CEGQI_WITNESS",
            Self::SETS_SKOLEM => "SETS_SKOLEM",
            Self::SETS_CG_SPLIT => "SETS_CG_SPLIT",
            Self::SETS_CHOOSE_MEMBER => "SETS_CHOOSE_MEMBER",
            Self::SETS_DEQ => "SETS_DEQ",
            Self::SETS_DOWN_CLOSURE => "SETS_DOWN_CLOSURE",
            Self::SETS_EQ_CONFLICT => "SETS_EQ_CONFLICT",
            Self::SETS_EQ_MEM => "SETS_EQ_MEM",
            Self::SETS_EQ_MEM_CONFLICT => "SETS_EQ_MEM_CONFLICT",
            Self::SETS_MEM_EQ => "SETS_MEM_EQ",
            Self::SETS_MEM_EQ_CONFLICT => "SETS_MEM_EQ_CONFLICT",
            Self::SETS_PROXY => "SETS_PROXY",
            Self::SETS_PROXY_SINGLETON => "SETS_PROXY_SINGLETON",
            Self::SETS_SINGLETON_EQ => "SETS_SINGLETON_EQ",
            Self::SETS_UP_CLOSURE => "SETS_UP_CLOSURE",
            Self::SETS_UP_CLOSURE_2 => "SETS_UP_CLOSURE_2",
            Self::SETS_CARD_SPLIT_EMPTY => "SETS_CARD_SPLIT_EMPTY",
            Self::SETS_CARD_SPLIT_EQ => "SETS_CARD_SPLIT_EQ",
            Self::SETS_CARD_CYCLE => "SETS_CARD_CYCLE",
            Self::SETS_CARD_EQUAL => "SETS_CARD_EQUAL",
            Self::SETS_CARD_GRAPH_EMP => "SETS_CARD_GRAPH_EMP",
            Self::SETS_CARD_GRAPH_EMP_PARENT => "SETS_CARD_GRAPH_EMP_PARENT",
            Self::SETS_CARD_GRAPH_EQ_PARENT => "SETS_CARD_GRAPH_EQ_PARENT",
            Self::SETS_CARD_GRAPH_EQ_PARENT_2 => "SETS_CARD_GRAPH_EQ_PARENT_2",
            Self::SETS_CARD_GRAPH_PARENT_SINGLETON => "SETS_CARD_GRAPH_PARENT_SINGLETON",
            Self::SETS_CARD_MINIMAL => "SETS_CARD_MINIMAL",
            Self::SETS_CARD_NEGATIVE_MEMBER => "SETS_CARD_NEGATIVE_MEMBER",
            Self::SETS_CARD_POSITIVE => "SETS_CARD_POSITIVE",
            Self::SETS_CARD_UNIV_SUPERSET => "SETS_CARD_UNIV_SUPERSET",
            Self::SETS_CARD_UNIV_TYPE => "SETS_CARD_UNIV_TYPE",
            Self::STRINGS_I_NORM_S => "STRINGS_I_NORM_S",
            Self::STRINGS_I_CONST_MERGE => "STRINGS_I_CONST_MERGE",
            Self::STRINGS_I_CONST_CONFLICT => "STRINGS_I_CONST_CONFLICT",
            Self::STRINGS_I_CYCLE_CONFLICT => "STRINGS_I_CYCLE_CONFLICT",
            Self::STRINGS_I_NORM => "STRINGS_I_NORM",
            Self::STRINGS_UNIT_SPLIT => "STRINGS_UNIT_SPLIT",
            Self::STRINGS_UNIT_INJ_OOB => "STRINGS_UNIT_INJ_OOB",
            Self::STRINGS_UNIT_INJ => "STRINGS_UNIT_INJ",
            Self::STRINGS_UNIT_CONST_CONFLICT => "STRINGS_UNIT_CONST_CONFLICT",
            Self::STRINGS_UNIT_INJ_DEQ => "STRINGS_UNIT_INJ_DEQ",
            Self::STRINGS_CARD_SP => "STRINGS_CARD_SP",
            Self::STRINGS_CARDINALITY => "STRINGS_CARDINALITY",
            Self::STRINGS_I_CYCLE_E => "STRINGS_I_CYCLE_E",
            Self::STRINGS_I_CYCLE => "STRINGS_I_CYCLE",
            Self::STRINGS_F_CONST => "STRINGS_F_CONST",
            Self::STRINGS_F_UNIFY => "STRINGS_F_UNIFY",
            Self::STRINGS_F_ENDPOINT_EMP => "STRINGS_F_ENDPOINT_EMP",
            Self::STRINGS_F_ENDPOINT_EQ => "STRINGS_F_ENDPOINT_EQ",
            Self::STRINGS_F_NCTN => "STRINGS_F_NCTN",
            Self::STRINGS_N_EQ_CONF => "STRINGS_N_EQ_CONF",
            Self::STRINGS_N_ENDPOINT_EMP => "STRINGS_N_ENDPOINT_EMP",
            Self::STRINGS_N_UNIFY => "STRINGS_N_UNIFY",
            Self::STRINGS_N_ENDPOINT_EQ => "STRINGS_N_ENDPOINT_EQ",
            Self::STRINGS_N_CONST => "STRINGS_N_CONST",
            Self::STRINGS_INFER_EMP => "STRINGS_INFER_EMP",
            Self::STRINGS_SSPLIT_CST_PROP => "STRINGS_SSPLIT_CST_PROP",
            Self::STRINGS_SSPLIT_VAR_PROP => "STRINGS_SSPLIT_VAR_PROP",
            Self::STRINGS_LEN_SPLIT => "STRINGS_LEN_SPLIT",
            Self::STRINGS_LEN_SPLIT_EMP => "STRINGS_LEN_SPLIT_EMP",
            Self::STRINGS_SSPLIT_CST => "STRINGS_SSPLIT_CST",
            Self::STRINGS_SSPLIT_VAR => "STRINGS_SSPLIT_VAR",
            Self::STRINGS_FLOOP => "STRINGS_FLOOP",
            Self::STRINGS_FLOOP_CONFLICT => "STRINGS_FLOOP_CONFLICT",
            Self::STRINGS_NORMAL_FORM => "STRINGS_NORMAL_FORM",
            Self::STRINGS_N_NCTN => "STRINGS_N_NCTN",
            Self::STRINGS_LEN_NORM => "STRINGS_LEN_NORM",
            Self::STRINGS_DEQ_DISL_EMP_SPLIT => "STRINGS_DEQ_DISL_EMP_SPLIT",
            Self::STRINGS_DEQ_DISL_FIRST_CHAR_EQ_SPLIT => "STRINGS_DEQ_DISL_FIRST_CHAR_EQ_SPLIT",
            Self::STRINGS_DEQ_DISL_FIRST_CHAR_STRING_SPLIT => {
                "STRINGS_DEQ_DISL_FIRST_CHAR_STRING_SPLIT"
            }
            Self::STRINGS_DEQ_DISL_STRINGS_SPLIT => "STRINGS_DEQ_DISL_STRINGS_SPLIT",
            Self::STRINGS_DEQ_STRINGS_EQ => "STRINGS_DEQ_STRINGS_EQ",
            Self::STRINGS_DEQ_LENS_EQ => "STRINGS_DEQ_LENS_EQ",
            Self::STRINGS_DEQ_NORM_EMP => "STRINGS_DEQ_NORM_EMP",
            Self::STRINGS_DEQ_LENGTH_SP => "STRINGS_DEQ_LENGTH_SP",
            Self::STRINGS_DEQ_EXTENSIONALITY => "STRINGS_DEQ_EXTENSIONALITY",
            Self::STRINGS_CODE_INJ => "STRINGS_CODE_INJ",
            Self::STRINGS_ARRAY_UPDATE_UNIT => "STRINGS_ARRAY_UPDATE_UNIT",
            Self::STRINGS_ARRAY_UPDATE_CONCAT => "STRINGS_ARRAY_UPDATE_CONCAT",
            Self::STRINGS_ARRAY_UPDATE_CONCAT_INVERSE => "STRINGS_ARRAY_UPDATE_CONCAT_INVERSE",
            Self::STRINGS_ARRAY_NTH_UNIT => "STRINGS_ARRAY_NTH_UNIT",
            Self::STRINGS_ARRAY_NTH_CONCAT => "STRINGS_ARRAY_NTH_CONCAT",
            Self::STRINGS_ARRAY_NTH_EXTRACT => "STRINGS_ARRAY_NTH_EXTRACT",
            Self::STRINGS_ARRAY_NTH_UPDATE => "STRINGS_ARRAY_NTH_UPDATE",
            Self::STRINGS_ARRAY_NTH_TERM_FROM_UPDATE => "STRINGS_ARRAY_NTH_TERM_FROM_UPDATE",
            Self::STRINGS_ARRAY_UPDATE_BOUND => "STRINGS_ARRAY_UPDATE_BOUND",
            Self::STRINGS_ARRAY_EQ_SPLIT => "STRINGS_ARRAY_EQ_SPLIT",
            Self::STRINGS_ARRAY_NTH_REV => "STRINGS_ARRAY_NTH_REV",
            Self::STRINGS_RE_NF_CONFLICT => "STRINGS_RE_NF_CONFLICT",
            Self::STRINGS_RE_UNFOLD_POS => "STRINGS_RE_UNFOLD_POS",
            Self::STRINGS_RE_UNFOLD_NEG => "STRINGS_RE_UNFOLD_NEG",
            Self::STRINGS_RE_INTER_INCLUDE => "STRINGS_RE_INTER_INCLUDE",
            Self::STRINGS_RE_INTER_CONF => "STRINGS_RE_INTER_CONF",
            Self::STRINGS_RE_INTER_INFER => "STRINGS_RE_INTER_INFER",
            Self::STRINGS_RE_DELTA => "STRINGS_RE_DELTA",
            Self::STRINGS_RE_DELTA_CONF => "STRINGS_RE_DELTA_CONF",
            Self::STRINGS_RE_DERIVE => "STRINGS_RE_DERIVE",
            Self::STRINGS_EXTF => "STRINGS_EXTF",
            Self::STRINGS_EXTF_N => "STRINGS_EXTF_N",
            Self::STRINGS_EXTF_D => "STRINGS_EXTF_D",
            Self::STRINGS_EXTF_D_N => "STRINGS_EXTF_D_N",
            Self::STRINGS_EXTF_EQ_REW => "STRINGS_EXTF_EQ_REW",
            Self::STRINGS_EXTF_REW_SAME => "STRINGS_EXTF_REW_SAME",
            Self::STRINGS_CTN_TRANS => "STRINGS_CTN_TRANS",
            Self::STRINGS_CTN_DECOMPOSE => "STRINGS_CTN_DECOMPOSE",
            Self::STRINGS_CTN_NEG_EQUAL => "STRINGS_CTN_NEG_EQUAL",
            Self::STRINGS_CTN_POS => "STRINGS_CTN_POS",
            Self::STRINGS_REDUCTION => "STRINGS_REDUCTION",
            Self::STRINGS_PREFIX_CONFLICT => "STRINGS_PREFIX_CONFLICT",
            Self::STRINGS_PREFIX_CONFLICT_MIN => "STRINGS_PREFIX_CONFLICT_MIN",
            Self::STRINGS_ARITH_BOUND_CONFLICT => "STRINGS_ARITH_BOUND_CONFLICT",
            Self::STRINGS_REGISTER_TERM_ATOMIC => "STRINGS_REGISTER_TERM_ATOMIC",
            Self::STRINGS_REGISTER_TERM => "STRINGS_REGISTER_TERM",
            Self::STRINGS_CMI_SPLIT => "STRINGS_CMI_SPLIT",
            Self::STRINGS_CONST_SEQ_PURIFY => "STRINGS_CONST_SEQ_PURIFY",
            Self::STRINGS_RE_EQ_ELIM_EQUIV => "STRINGS_RE_EQ_ELIM_EQUIV",
            Self::UF_BREAK_SYMMETRY => "UF_BREAK_SYMMETRY",
            Self::UF_NOT_DISTINCT_ELIM => "UF_NOT_DISTINCT_ELIM",
            Self::UF_DISTINCT_DEQ => "UF_DISTINCT_DEQ",
            Self::UF_DISTINCT_DEQ_MODEL => "UF_DISTINCT_DEQ_MODEL",
            Self::UF_CARD_CLIQUE => "UF_CARD_CLIQUE",
            Self::UF_CARD_COMBINED => "UF_CARD_COMBINED",
            Self::UF_CARD_ENFORCE_NEGATIVE => "UF_CARD_ENFORCE_NEGATIVE",
            Self::UF_CARD_SIMPLE_CONFLICT => "UF_CARD_SIMPLE_CONFLICT",
            Self::UF_CARD_SPLIT => "UF_CARD_SPLIT",
            Self::UF_HO_CG_SPLIT => "UF_HO_CG_SPLIT",
            Self::UF_HO_APP_ENCODE => "UF_HO_APP_ENCODE",
            Self::UF_HO_APP_CONV_SKOLEM => "UF_HO_APP_CONV_SKOLEM",
            Self::UF_HO_EXTENSIONALITY => "UF_HO_EXTENSIONALITY",
            Self::UF_HO_MODEL_APP_ENCODE => "UF_HO_MODEL_APP_ENCODE",
            Self::UF_HO_MODEL_EXTENSIONALITY => "UF_HO_MODEL_EXTENSIONALITY",
            Self::UF_HO_LAMBDA_UNIV_EQ => "HO_LAMBDA_UNIV_EQ",
            Self::UF_HO_LAMBDA_APP_REDUCE => "HO_LAMBDA_APP_REDUCE",
            Self::UF_HO_LAMBDA_LAZY_LIFT => "UF_HO_LAMBDA_LAZY_LIFT",
            Self::UF_ARITH_BV_CONV_RANGE => "UF_ARITH_BV_CONV_RANGE",
            Self::UF_ARITH_BV_CONV_REDUCTION => "UF_ARITH_BV_CONV_REDUCTION",
            Self::UF_ARITH_BV_CONV_VALUE_REFINE => "UF_ARITH_BV_CONV_VALUE_REFINE",
            Self::PARTITION_GENERATOR_PARTITION => "PARTITION_GENERATOR_PARTITION",
            Self::PLUGIN_LEMMA => "PLUGIN_LEMMA",
            Self::UNKNOWN => "?",
        }
    }
}

/// Writes an inference name to a stream.
impl fmt::Display for InferenceId {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        out.write_str(self.toString())
    }
}

/// Make node from inference id
pub fn mkInferenceIdNode(nm: &NodeManager, i: InferenceId) -> Node {
    nm.mkConstInt(&Rational::from(i as u32))
}

/// get an inference identifier from a node, return false if we fail
///
/// eikon: returns the identifier, if `n` is the numeral of one. cvc5 casts any
/// numeral of 32 bits, whether an identifier has it or not.
/// `ProofRuleChecker::getUInt32`, which reads the numeral, is not ported yet,
/// and is written out here.
pub fn getInferenceId(n: &TNode) -> Option<InferenceId> {
    // must be a non-negative integer constant that fits an unsigned int
    if n.getKind() != Kind::CONST_INTEGER || n.getConst::<Rational>().sgn() < 0 {
        return None;
    }
    let i = n.getConst::<Rational>().getNumerator();
    if !i.fitsUnsignedInt() {
        return None;
    }
    InferenceId::ALL.get(i.toUnsignedInt() as usize).copied()
}
