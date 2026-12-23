//! Port of src/proof/eo/eo_printer.{h,cpp}.
//!
//! The printer for the Eunoia format (CPC). Tracing is omitted.
//!
//! eikon: without what safe mode cannot reach (docs/porting.md, "Safe mode
//! decides the scope"). The safe build does not accept the expert options
//! --proof-dag-global and --proof-allow-trust, which are true by default:
//! the printer always uses its let binding (cvc5's `d_lbindUse` is always
//! `&d_lbind`), and the error for a trusted step when trust is not allowed
//! is left out. `printNext` and `getLetBinding` serve only the proof logger
//! (--proof-log, expert).
//! The cases that only unrestricted builds handle are left out of
//! `isHandled` and `isHandledTheoryRewrite`: ARITH_TRANS_*, SETS_FILTER_UP,
//! SETS_FILTER_DOWN and BAGS_* among the proof rules, and ARITH_POW_ELIM,
//! ARRAYS_SELECT_CONST, BETA_REDUCE, LAMBDA_ELIM, BAGS_TABLE_PROJECT_ELIM,
//! DT_TUPLE_PROJECT_ELIM and DT_NULLABLE_LIFT_* among the rewrites; each
//! returns false in safe mode, as the default case does. So are the expert
//! variants of `aci_norm`, for separation logic and finite fields.
//!
//! The cases of `isHandled`, `getRuleName` and `getArgsFromProofRule`
//! follow eikon's `ProofRule`, which grows with the code that makes the
//! rules: a rule that eikon does not yet have cannot be asked about, and is
//! added here with the rule (in cvc5's order).
//!
//! The let binding is shared with the print channels
//! (`Rc<RefCell<LetBinding>>`), and `d_eletify`, a channel that holds
//! nothing else, is made by `print`. Proof nodes are told apart by their
//! addresses, as cvc5's maps of `const ProofNode*` do; the printed proof is
//! alive while they are used.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::Rc;

use crate::base::ostream::{endl, ostream, stringstream};
use crate::context::cdhashmap::CDHashMap;
use crate::context::cdhashset::CDHashSet;
use crate::context::context::Context;
use crate::expr::metakind::metakind;
use crate::expr::nary_term_util as nary;
use crate::expr::node::{Node, TNode};
use crate::expr::node_algorithm as expr;
use crate::expr::node_converter::NodeConverter;
use crate::expr::sequence::Sequence;
use crate::expr::subs::Subs;
use crate::expr::type_node::TypeNode;
use crate::options::io_utils;
use crate::options::language::Language;
use crate::printer::let_binding::LetBinding;
use crate::printer::printer::Printer;
use crate::printer::smt2::smt2_printer::{Smt2Printer, Variant};
use crate::proof::eo::eo_dependent_type_converter::EoDependentTypeConverter;
use crate::proof::eo::eo_list_node_converter::EoListNodeConverter;
use crate::proof::eo::eo_node_converter::BaseEoNodeConverter;
use crate::proof::eo::eo_print_channel::{EoPrintChannel, EoPrintChannelOut, EoPrintChannelPre};
use crate::proof::proof_node::{Pf, ProofNode};
use crate::proof::proof_node_algorithm::{AssumptionCache, containsAssumption_cached};
use crate::rewriter::rewrite_db::RewriteDb;
use crate::rewriter::rewrites::getRewriteRule;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::smt::print_benchmark::PrintBenchmark;
use crate::smt::proof_manager::ProofScopeMode;
use crate::theory::builtin::generic_op::GenericOp;
use crate::theory::strings::regexp_entail::RegExpEntail;
use crate::theory::strings::theory_strings_utils::utils;
use crate::theory::strings::word::Word;
use crate::theory::theory::Theory;
use crate::theory::theory_id::THEORY_BV;
use crate::util::hash::{HashMap, HashSet};
use crate::util::string::String as CvcString;
use crate::{AlwaysAssert, Assert, Kind, Options, ProofRewriteRule, ProofRule, Unhandled, stream};

/// The identity of a proof node, as cvc5's `const ProofNode*`.
fn key(pn: &ProofNode) -> usize {
    pn as *const ProofNode as usize
}

/// An printer for the Eunoia format.
///
/// eikon: the fields are in the order in which cvc5's destructor destroys
/// them.
pub struct EoPrinter {
    /// Cache of explicit type-of lists for DSL rules
    d_explicitTypeOf: BTreeMap<ProofRewriteRule, Vec<Node>>,
    /// The let binding
    d_lbind: Rc<RefCell<LetBinding>>,
    /// Pointer to the rewrite database
    d_rdb: Option<Rc<RewriteDb>>,
    /// The abstract type, used for witness terms of DSL rules
    d_absType: TypeNode,
    /// The false node
    d_false: Node,
    /// term prefix
    d_termLetPrefix: String,
    /// mapping assumed formulas to identifiers
    d_passumeMap: CDHashMap<Node, usize>,
    /// Cache for the method containsAssumption
    d_caMap: AssumptionCache,
    /// The top-level assumptions, which are the assertions of the outermost
    /// scope
    d_topAssumps: HashSet<Node>,
    /// The proof nodes we have already printed
    d_alreadyPrinted: CDHashSet<usize>,
    /// Context for d_passumeMap, which is pushed and popped when we encounter
    /// SCOPE.
    d_passumeCtx: Rc<Context>,
    /// Mapping proofs to identifiers, for printing proofs
    d_pletMap: HashMap<usize, usize>,
    /// Counter for proofs
    d_pfIdCounter: usize,
    /// The term processor
    d_tproc: Rc<dyn BaseEoNodeConverter>,
    base: EnvObj,
}

impl EoPrinter {
    /// `letThresh` is 2 by default.
    pub fn new(
        env: &Rc<Env>,
        atp: &Rc<dyn BaseEoNodeConverter>,
        rdb: Option<&Rc<RewriteDb>>,
        letThresh: Option<u32>,
    ) -> Self {
        let base = EnvObj::new(env);
        let nm = base.nodeManager();
        let d_passumeCtx = Context::new();
        let d_termLetPrefix = "@t".to_owned();
        Self {
            d_explicitTypeOf: BTreeMap::new(),
            // Use a let binding (eikon: always, above). We can traverse
            // binders due to the way we print global declare-var, since
            // terms beneath binders will always have their variables in
            // scope and hence can be printed in define commands. We
            // additionally traverse skolems with this utility.
            d_lbind: Rc::new(RefCell::new(LetBinding::new(
                &d_termLetPrefix,
                Some(letThresh.unwrap_or(2)),
                Some(true),
                Some(true),
            ))),
            d_rdb: rdb.cloned(),
            d_absType: nm.mkAbstractType(Kind::ABSTRACT_TYPE),
            d_false: nm.mkConst(&false),
            d_termLetPrefix,
            d_passumeMap: CDHashMap::new(&d_passumeCtx),
            d_caMap: AssumptionCache::default(),
            d_topAssumps: HashSet::default(),
            d_alreadyPrinted: CDHashSet::new(&d_passumeCtx),
            d_passumeCtx,
            d_pletMap: HashMap::default(),
            d_pfIdCounter: 0,
            d_tproc: Rc::clone(atp),
            base,
        }
    }

    /// Is the given proof rule handled? This is used to decide whether the
    /// proof can be printed in CPC.
    pub fn isHandled(opts: &Options, pfn: &ProofNode) -> bool {
        let pargs = pfn.getArguments();
        match pfn.getRule() {
            // List of handled rules
            ProofRule::ASSUME
            | ProofRule::SCOPE
            | ProofRule::REFL
            | ProofRule::SYMM
            | ProofRule::TRANS
            | ProofRule::CONG
            | ProofRule::NARY_CONG
            | ProofRule::PAIRWISE_CONG
            | ProofRule::HO_CONG
            | ProofRule::TRUE_INTRO
            | ProofRule::TRUE_ELIM
            | ProofRule::FALSE_INTRO
            | ProofRule::FALSE_ELIM
            | ProofRule::SPLIT
            | ProofRule::EQ_RESOLVE
            | ProofRule::MODUS_PONENS
            | ProofRule::NOT_NOT_ELIM
            | ProofRule::CONTRA
            | ProofRule::AND_ELIM
            | ProofRule::AND_INTRO
            | ProofRule::NOT_OR_ELIM
            | ProofRule::IMPLIES_ELIM
            | ProofRule::NOT_IMPLIES_ELIM1
            | ProofRule::NOT_IMPLIES_ELIM2
            | ProofRule::EQUIV_ELIM1
            | ProofRule::EQUIV_ELIM2
            | ProofRule::NOT_EQUIV_ELIM1
            | ProofRule::NOT_EQUIV_ELIM2
            | ProofRule::XOR_ELIM1
            | ProofRule::XOR_ELIM2
            | ProofRule::NOT_XOR_ELIM1
            | ProofRule::NOT_XOR_ELIM2
            | ProofRule::ITE_ELIM1
            | ProofRule::ITE_ELIM2
            | ProofRule::NOT_ITE_ELIM1
            | ProofRule::NOT_ITE_ELIM2
            | ProofRule::NOT_AND
            | ProofRule::CNF_AND_NEG
            | ProofRule::CNF_OR_POS
            | ProofRule::CNF_OR_NEG
            | ProofRule::CNF_IMPLIES_POS
            | ProofRule::CNF_IMPLIES_NEG1
            | ProofRule::CNF_IMPLIES_NEG2
            | ProofRule::CNF_EQUIV_POS1
            | ProofRule::CNF_EQUIV_POS2
            | ProofRule::CNF_EQUIV_NEG1
            | ProofRule::CNF_EQUIV_NEG2
            | ProofRule::CNF_XOR_POS1
            | ProofRule::CNF_XOR_POS2
            | ProofRule::CNF_XOR_NEG1
            | ProofRule::CNF_XOR_NEG2
            | ProofRule::CNF_ITE_POS1
            | ProofRule::CNF_ITE_POS2
            | ProofRule::CNF_ITE_POS3
            | ProofRule::CNF_ITE_NEG1
            | ProofRule::CNF_ITE_NEG2
            | ProofRule::CNF_ITE_NEG3
            | ProofRule::CNF_AND_POS
            | ProofRule::FACTORING
            | ProofRule::REORDERING
            | ProofRule::RESOLUTION
            | ProofRule::CHAIN_RESOLUTION
            | ProofRule::CHAIN_M_RESOLUTION
            | ProofRule::ARRAYS_READ_OVER_WRITE
            | ProofRule::ARRAYS_READ_OVER_WRITE_CONTRA
            | ProofRule::ARRAYS_READ_OVER_WRITE_1
            | ProofRule::ARRAYS_EXT
            | ProofRule::ARITH_SUM_UB
            | ProofRule::ARITH_MULT_POS
            | ProofRule::ARITH_MULT_NEG
            | ProofRule::ARITH_MULT_TANGENT
            | ProofRule::ARITH_MULT_SIGN
            | ProofRule::ARITH_MULT_ABS_COMPARISON
            | ProofRule::ARITH_TRICHOTOMY
            | ProofRule::INT_TIGHT_LB
            | ProofRule::INT_TIGHT_UB
            | ProofRule::SKOLEM_INTRO
            | ProofRule::SETS_SINGLETON_INJ
            | ProofRule::SETS_EXT
            | ProofRule::SETS_CHOOSE_MEMBER
            | ProofRule::CONCAT_EQ
            | ProofRule::CONCAT_UNIFY
            | ProofRule::CONCAT_CSPLIT
            | ProofRule::CONCAT_CPROP
            | ProofRule::CONCAT_SPLIT
            | ProofRule::CONCAT_LPROP
            | ProofRule::STRING_LENGTH_POS
            | ProofRule::STRING_LENGTH_NON_EMPTY
            | ProofRule::RE_INTER
            | ProofRule::RE_CONCAT
            | ProofRule::RE_UNFOLD_POS
            | ProofRule::RE_UNFOLD_NEG_CONCAT_FIXED
            | ProofRule::RE_UNFOLD_NEG
            | ProofRule::STRING_CODE_INJ
            | ProofRule::STRING_SEQ_UNIT_INJ
            | ProofRule::STRING_DECOMPOSE
            | ProofRule::STRING_EXT
            | ProofRule::DT_SPLIT
            | ProofRule::DT_INST
            | ProofRule::ITE_EQ
            | ProofRule::INSTANTIATE
            | ProofRule::SKOLEMIZE
            | ProofRule::ALPHA_EQUIV
            | ProofRule::QUANT_VAR_REORDERING
            | ProofRule::ENCODE_EQ_INTRO
            | ProofRule::UBV_TO_INT_RANGE
            | ProofRule::BV_EAGER_ATOM
            | ProofRule::ACI_NORM
            | ProofRule::ABSORB
            | ProofRule::ARITH_POLY_NORM
            | ProofRule::ARITH_POLY_NORM_REL
            | ProofRule::BV_POLY_NORM
            | ProofRule::BV_POLY_NORM_EQ
            | ProofRule::EXISTS_STRING_LENGTH
            | ProofRule::ANNOTATE
            | ProofRule::DSL_REWRITE => true,
            ProofRule::BV_BITBLAST_STEP => Self::isHandledBitblastStep(&pargs[0]),
            ProofRule::THEORY_REWRITE => {
                let mut id = ProofRewriteRule::NONE;
                getRewriteRule(&pargs[0], &mut id);
                Self::isHandledTheoryRewrite(opts, id, &pargs[1])
            }
            ProofRule::ARITH_REDUCTION => {
                let k = pargs[0].getKind();
                matches!(
                    k,
                    Kind::TO_INTEGER
                        | Kind::IS_INTEGER
                        | Kind::DIVISION
                        | Kind::DIVISION_TOTAL
                        | Kind::INTS_DIVISION
                        | Kind::INTS_DIVISION_TOTAL
                        | Kind::INTS_MODULUS
                        | Kind::INTS_MODULUS_TOTAL
                        | Kind::ABS
                        | Kind::INTS_LOG2
                )
            }
            ProofRule::STRING_REDUCTION => {
                // depends on the operator
                Assert!(!pargs.is_empty());
                let k = pargs[0].getKind();
                matches!(
                    k,
                    Kind::STRING_CONTAINS
                        | Kind::STRING_SUBSTR
                        | Kind::STRING_INDEXOF
                        | Kind::STRING_INDEXOF_RE
                        | Kind::STRING_REPLACE
                        | Kind::STRING_REPLACE_ALL
                        | Kind::STRING_REPLACE_RE
                        | Kind::STRING_REPLACE_RE_ALL
                        | Kind::STRING_STOI
                        | Kind::STRING_ITOS
                        | Kind::SEQ_NTH
                        | Kind::STRING_UPDATE
                        | Kind::STRING_LEQ
                        | Kind::STRING_REV
                        | Kind::STRING_TO_LOWER
                        | Kind::STRING_TO_UPPER
                )
            }
            ProofRule::STRING_EAGER_REDUCTION => {
                // depends on the operator
                Assert!(!pargs.is_empty());
                let k = pargs[0].getKind();
                if k == Kind::STRING_TO_CODE || k == Kind::STRING_FROM_CODE {
                    // depends on the alphabet size
                    return Self::isAlphaCardSupported(opts);
                }
                k == Kind::STRING_CONTAINS
                    || k == Kind::STRING_INDEXOF
                    || k == Kind::STRING_INDEXOF_RE
                    || k == Kind::STRING_IN_REGEXP
                    || k == Kind::STRING_STOI
            }
            ProofRule::EVALUATE => {
                if Self::canEvaluate(&pargs[0]) {
                    // the evaluation of str.from_code depends on the
                    // alphabet size
                    if !Self::isAlphaCardSupported(opts)
                        && expr::hasSubtermKind(Kind::STRING_FROM_CODE, &pargs[0])
                    {
                        return false;
                    }
                    return true;
                }
                false
            }
            ProofRule::DISTINCT_VALUES => {
                Self::isHandledDistinctValues(&pargs[0]) && Self::isHandledDistinctValues(&pargs[1])
            }
            // otherwise not handled
            _ => false,
        }
    }

    /// Is the given theory rewrite handled? This is used to decide whether
    /// a THEORY_REWRITE step with rewrite id and conclusion n can be printed
    /// in CPC.
    pub fn isHandledTheoryRewrite(_opts: &Options, id: ProofRewriteRule, n: &Node) -> bool {
        match id {
            ProofRewriteRule::DISTINCT_ELIM
            | ProofRewriteRule::DISTINCT_CARD_CONFLICT
            | ProofRewriteRule::DISTINCT_TRUE
            | ProofRewriteRule::DISTINCT_FALSE
            | ProofRewriteRule::UBV_TO_INT_ELIM
            | ProofRewriteRule::INT_TO_BV_ELIM
            | ProofRewriteRule::ARITH_STRING_PRED_ENTAIL
            | ProofRewriteRule::ARITH_STRING_PRED_SAFE_APPROX
            | ProofRewriteRule::EXISTS_ELIM
            | ProofRewriteRule::QUANT_UNUSED_VARS
            | ProofRewriteRule::DT_COLLAPSE_SELECTOR
            | ProofRewriteRule::DT_COLLAPSE_TESTER
            | ProofRewriteRule::DT_COLLAPSE_TESTER_SINGLETON
            | ProofRewriteRule::DT_CONS_EQ
            | ProofRewriteRule::DT_CONS_EQ_CLASH
            | ProofRewriteRule::DT_CYCLE
            | ProofRewriteRule::DT_COLLAPSE_UPDATER
            | ProofRewriteRule::DT_UPDATER_ELIM
            | ProofRewriteRule::QUANT_MERGE_PRENEX
            | ProofRewriteRule::QUANT_MINISCOPE_AND
            | ProofRewriteRule::QUANT_MINISCOPE_OR
            | ProofRewriteRule::QUANT_MINISCOPE_ITE
            | ProofRewriteRule::QUANT_VAR_ELIM_EQ
            | ProofRewriteRule::QUANT_DT_SPLIT
            | ProofRewriteRule::RE_LOOP_ELIM
            | ProofRewriteRule::RE_EQ_ELIM
            | ProofRewriteRule::SETS_EVAL_OP
            | ProofRewriteRule::STR_IN_RE_CONCAT_STAR_CHAR
            | ProofRewriteRule::STR_IN_RE_SIGMA
            | ProofRewriteRule::STR_IN_RE_SIGMA_STAR
            | ProofRewriteRule::STR_IN_RE_CONSUME
            | ProofRewriteRule::STR_INDEXOF_RE_EVAL
            | ProofRewriteRule::STR_REPLACE_RE_EVAL
            | ProofRewriteRule::STR_REPLACE_RE_ALL_EVAL
            | ProofRewriteRule::RE_INTER_INCLUSION
            | ProofRewriteRule::RE_UNION_INCLUSION
            | ProofRewriteRule::BV_SMULO_ELIM
            | ProofRewriteRule::BV_UMULO_ELIM
            | ProofRewriteRule::BV_REPEAT_ELIM
            | ProofRewriteRule::BV_BITWISE_SLICING
            | ProofRewriteRule::STR_OVERLAP_SPLIT_CTN
            | ProofRewriteRule::STR_OVERLAP_ENDPOINTS_CTN
            | ProofRewriteRule::STR_OVERLAP_ENDPOINTS_INDEXOF
            | ProofRewriteRule::STR_OVERLAP_ENDPOINTS_REPLACE
            | ProofRewriteRule::STR_CTN_MULTISET_SUBSET
            | ProofRewriteRule::SEQ_EVAL_OP => true,
            ProofRewriteRule::STR_IN_RE_EVAL => {
                let n0 = &n[0];
                Assert!(n0.getKind() == Kind::STRING_IN_REGEXP && n0[0].isConst());
                if Word::isEmpty(&n0[0]) {
                    // If the string is empty, the signature only requires
                    // determining whether the regular expression is
                    // nullable, which does not require it to be evaluatable.
                    let mut res = false;
                    return RegExpEntail::isNullable(&n0[1], &mut res);
                }
                Self::canEvaluateRegExp(&Node::from(&n0[1]))
            }
            _ => false,
        }
    }

    /// Is the given bitblast step handled? This is used to decide whether
    /// a BV_BITBLAST_STEP step with conclusion eq can be printed in CPC.
    pub fn isHandledBitblastStep(eq: &Node) -> bool {
        Assert!(eq.getKind() == Kind::EQUAL);
        if <dyn Theory>::isLeafOf(&eq[0], THEORY_BV, None) {
            return true;
        }
        matches!(
            eq[0].getKind(),
            Kind::CONST_BITVECTOR
                | Kind::BITVECTOR_EXTRACT
                | Kind::BITVECTOR_CONCAT
                | Kind::BITVECTOR_AND
                | Kind::BITVECTOR_OR
                | Kind::BITVECTOR_XOR
                | Kind::BITVECTOR_XNOR
                | Kind::BITVECTOR_NOT
                | Kind::BITVECTOR_ADD
                | Kind::BITVECTOR_SUB
                | Kind::BITVECTOR_NEG
                | Kind::BITVECTOR_MULT
                | Kind::BITVECTOR_SIGN_EXTEND
                | Kind::BITVECTOR_SHL
                | Kind::BITVECTOR_ASHR
                | Kind::BITVECTOR_LSHR
                | Kind::BITVECTOR_UDIV
                | Kind::BITVECTOR_UREM
                | Kind::EQUAL
                | Kind::BITVECTOR_SLT
                | Kind::BITVECTOR_SLE
                | Kind::BITVECTOR_ULT
                | Kind::BITVECTOR_ULE
                | Kind::BITVECTOR_ITE
                | Kind::BITVECTOR_COMP
                | Kind::BITVECTOR_ULTBV
                | Kind::BITVECTOR_SLTBV
        )
    }

    /// Is the alphabet cardinality supported? The minimum maximum code point
    /// supported by Ethos is 127.
    fn isAlphaCardSupported(opts: &Options) -> bool {
        // the minimum maximum code point supported by Ethos is 127
        let card = opts.strings().stringsAlphaCard;
        card >= 128 && card <= u64::from(CvcString::num_codes())
    }

    /// Can evaluate, true if we can evaluate the term n in CPC.
    fn canEvaluate(n: &Node) -> bool {
        let mut visited: HashSet<TNode> = HashSet::default();
        let mut visit: Vec<TNode> = vec![TNode::from(n)];
        while let Some(cur) = visit.pop() {
            if visited.insert(cur.clone()) {
                let mut k = cur.getKind();
                if k == Kind::APPLY_INDEXED_SYMBOLIC {
                    k = cur.getOperator().getConst::<GenericOp>().getKind();
                }
                match k {
                    Kind::ITE
                    | Kind::NOT
                    | Kind::AND
                    | Kind::OR
                    | Kind::IMPLIES
                    | Kind::XOR
                    | Kind::CONST_BOOLEAN
                    | Kind::CONST_INTEGER
                    | Kind::CONST_RATIONAL
                    | Kind::CONST_STRING
                    | Kind::CONST_BITVECTOR
                    | Kind::ADD
                    | Kind::SUB
                    | Kind::NEG
                    | Kind::LT
                    | Kind::GT
                    | Kind::GEQ
                    | Kind::LEQ
                    | Kind::MULT
                    | Kind::NONLINEAR_MULT
                    | Kind::INTS_MODULUS
                    | Kind::INTS_MODULUS_TOTAL
                    | Kind::DIVISION
                    | Kind::DIVISION_TOTAL
                    | Kind::INTS_DIVISION
                    | Kind::INTS_DIVISION_TOTAL
                    | Kind::INTS_ISPOW2
                    | Kind::INTS_LOG2
                    | Kind::POW2
                    | Kind::TO_REAL
                    | Kind::TO_INTEGER
                    | Kind::IS_INTEGER
                    | Kind::ABS
                    | Kind::STRING_CONCAT
                    | Kind::STRING_SUBSTR
                    | Kind::STRING_LENGTH
                    | Kind::STRING_CONTAINS
                    | Kind::STRING_REPLACE
                    | Kind::STRING_REPLACE_ALL
                    | Kind::STRING_INDEXOF
                    | Kind::STRING_TO_CODE
                    | Kind::STRING_FROM_CODE
                    | Kind::STRING_PREFIX
                    | Kind::STRING_SUFFIX
                    | Kind::STRING_ITOS
                    | Kind::STRING_STOI
                    | Kind::STRING_TO_LOWER
                    | Kind::STRING_TO_UPPER
                    | Kind::STRING_REV
                    | Kind::STRING_CHARAT
                    | Kind::STRING_UPDATE
                    | Kind::STRING_LEQ
                    | Kind::BITVECTOR_EXTRACT
                    | Kind::BITVECTOR_CONCAT
                    | Kind::BITVECTOR_ADD
                    | Kind::BITVECTOR_SUB
                    | Kind::BITVECTOR_NEG
                    | Kind::BITVECTOR_NOT
                    | Kind::BITVECTOR_MULT
                    | Kind::BITVECTOR_UDIV
                    | Kind::BITVECTOR_UREM
                    | Kind::BITVECTOR_SHL
                    | Kind::BITVECTOR_LSHR
                    | Kind::BITVECTOR_ASHR
                    | Kind::BITVECTOR_AND
                    | Kind::BITVECTOR_OR
                    | Kind::BITVECTOR_XOR
                    | Kind::BITVECTOR_ULT
                    | Kind::BITVECTOR_ULE
                    | Kind::BITVECTOR_UGT
                    | Kind::BITVECTOR_UGE
                    | Kind::BITVECTOR_SLT
                    | Kind::BITVECTOR_SLE
                    | Kind::BITVECTOR_SGT
                    | Kind::BITVECTOR_SGE
                    | Kind::BITVECTOR_REPEAT
                    | Kind::BITVECTOR_SIGN_EXTEND
                    | Kind::BITVECTOR_ZERO_EXTEND
                    | Kind::CONST_BITVECTOR_SYMBOLIC
                    | Kind::BITVECTOR_UBV_TO_INT
                    | Kind::BITVECTOR_SBV_TO_INT
                    | Kind::INT_TO_BITVECTOR
                    | Kind::EQUAL => {} // note that equality falls through
                    Kind::BITVECTOR_SIZE => {
                        // special case, evaluates no matter what is inside
                        continue;
                    }
                    _ => return false,
                }
                visit.extend(cur.begin().cloned());
            }
        }
        true
    }

    /// Is the given node a value that can be distinguished from others in
    /// CPC (rule DISTINCT_VALUES)?
    fn isHandledDistinctValues(n: &Node) -> bool {
        let mut visited: HashSet<TNode> = HashSet::default();
        let mut visit: Vec<TNode> = vec![TNode::from(n)];
        // eikon: the concatenations made for sequence constants, kept alive
        // while their children are visited (cvc5 holds them in a TNode)
        let mut concats: Vec<Node> = Vec::new();
        while let Some(mut cur) = visit.pop() {
            if visited.insert(cur.clone()) {
                // Note we don't currently handle constants in expert theories
                // or array constants.
                match cur.getKind() {
                    Kind::CONST_BOOLEAN
                    | Kind::CONST_INTEGER
                    | Kind::CONST_RATIONAL
                    | Kind::CONST_STRING
                    | Kind::CONST_BITVECTOR
                    | Kind::SET_SINGLETON
                    | Kind::SET_UNION
                    | Kind::SET_EMPTY
                    | Kind::APPLY_CONSTRUCTOR
                    | Kind::SEQ_UNIT => {}
                    Kind::CONST_SEQUENCE => {
                        if !cur.getConst::<Sequence>().empty() {
                            // must traverse on component values
                            concats.push(utils::mkConcatForConstSequence(&Node::from(&cur)));
                            cur = TNode::from(concats.last().expect("just pushed"));
                        }
                    }
                    _ => return false,
                }
                visit.extend(cur.begin().cloned());
            }
        }
        true
    }
    /// Whether we support evaluating (str.in_re s r) for any constant s.
    fn canEvaluateRegExp(r: &Node) -> bool {
        Assert!(r.getType(None).isRegExp());
        let mut visited: HashSet<TNode> = HashSet::default();
        let mut visit: Vec<TNode> = vec![TNode::from(r)];
        while let Some(cur) = visit.pop() {
            if visited.insert(cur.clone()) {
                match cur.getKind() {
                    Kind::REGEXP_ALL
                    | Kind::REGEXP_ALLCHAR
                    | Kind::REGEXP_COMPLEMENT
                    | Kind::REGEXP_NONE
                    | Kind::REGEXP_UNION
                    | Kind::REGEXP_INTER
                    | Kind::REGEXP_CONCAT
                    | Kind::REGEXP_STAR => {}
                    Kind::REGEXP_RANGE => {
                        if !utils::isCharacterRange(&cur) {
                            return false;
                        }
                        continue;
                    }
                    Kind::STRING_TO_REGEXP => {
                        if !Self::canEvaluate(&Node::from(&cur[0])) {
                            return false;
                        }
                        continue;
                    }
                    _ => return false,
                }
                visit.extend(cur.begin().cloned());
            }
        }
        true
    }

    /// Get the rule name for the given proof node
    fn getRuleName(&self, pfn: &ProofNode) -> String {
        let r = pfn.getRule();
        if r == ProofRule::DSL_REWRITE || r == ProofRule::THEORY_REWRITE {
            let mut id = ProofRewriteRule::NONE;
            getRewriteRule(&pfn.getArguments()[0], &mut id);
            return id.to_string();
        } else if r == ProofRule::ENCODE_EQ_INTRO || r == ProofRule::BV_EAGER_ATOM {
            // ENCODE_EQ_INTRO proves (= t (convert t)) from argument t,
            // where (convert t) is indistinguishable from t according to the
            // proof. BV_EAGER_ATOM also is indistinguishable as the eager
            // atom predicate is ignored in the printer.
            return "refl".to_owned();
        } else if r == ProofRule::ACI_NORM {
            // may have to use the "expert" version (eikon: only for the
            // kinds that safe mode excludes, above).
            Assert!(pfn.getArguments()[0].getKind() == Kind::EQUAL);
            return "aci_norm".to_owned();
        }
        r.to_string().to_lowercase()
    }

    /// Print DSL rule name r to output stream out.
    pub fn printDslRule(&self, out: &mut dyn ostream, r: ProofRewriteRule) {
        // restore the options of out when this method returns
        let mut scope = io_utils::Scope::new(out);
        let out: &mut dyn ostream = &mut *scope;
        // Eunoia proofs may not contain let, we never letify terms here
        io_utils::applyDagThresh(out, 0);
        io_utils::applyPrintArithLitToken(out, true);
        io_utils::applyPrintSkolemDefinitions(out, true);
        let rdb = self.d_rdb.as_ref().expect("the rewrite database");
        let rpr = rdb.getRule(r);
        let varList = rpr.getVarList();
        let uvarList = rpr.getUserVarList();
        let conds = rpr.getConditions();
        let conc = rpr.getConclusion(Some(true));
        // We must map variables of the rule to internal symbols (via
        // mkInternalSymbol) so that the Eunoia node converter will not treat
        // the BOUND_VARIABLE of this rule as user provided variables. The
        // substitution su stores this mapping.
        let su = Subs::default();
        stream!(out, "(declare-rule ", r, " (");
        let nm = self.base.nodeManager();
        let mut adtc = EoDependentTypeConverter::new(&nm, &*self.d_tproc);
        let mut ssExplicit = stringstream::new();
        let mut nameCount: BTreeMap<String, usize> = BTreeMap::new();
        let mut uviList: Vec<Node> = Vec::new();
        let mut adtcConvMap: BTreeMap<Node, Node> = BTreeMap::new();
        for (i, uv) in uvarList.iter().enumerate() {
            if i > 0 {
                stream!(&mut ssExplicit, " ");
            }
            // Use a consistent variable name, which e.g. ensures that minor
            // changes to the RARE rules do not induce major changes in the
            // CPC definition. Below, we have a variable when the user has
            // named x (which itself may contain digits), and the cvc5 RARE
            // parser has renamed to xN where N is <numeral>+. We rename this
            // to xM where M is the number of times we have seen a variable
            // with prefix M. For example, the variable `x1s2` may be renamed
            // to `x1s2123`, which will be renamed to `x1s1` here.
            let mut sss = stringstream::new();
            stream!(&mut sss, uv);
            let str = sss.str();
            let result = str
                .trim_end_matches(|c: char| c.is_ascii_digit())
                .to_owned();
            let count = nameCount.entry(result.clone()).or_insert(0);
            *count += 1;
            let name = format!("{result}{count}");
            let uvi = self
                .d_tproc
                .mkInternalSymbol(&name, &uv.getType(None), None);
            uviList.push(uvi.clone());
            su.add(&varList[i], Some(&uvi));
            stream!(&mut ssExplicit, "(", name, " ");
            let uvt = uv.getType(None);
            let uvtp = adtc.process(&uvt);
            adtcConvMap.insert(uvi.clone(), uvtp.clone());
            stream!(&mut ssExplicit, uvtp);
            if nary::isListVar(&uv.into()) {
                // carry over whether it is a list variable
                nary::markListVar(&uvi);
                stream!(&mut ssExplicit, " :list");
            }
            stream!(&mut ssExplicit, ")");
        }
        // print implicit parameters introduced in dependent type conversion
        for p in adtc.getFreeParameters() {
            stream!(out, "(", p, " ", p.getType(None), ") ");
        }
        // carry the mapping from symbols to their types, which is used when
        // eliminating internal-only operators for representing empty set and
        // sequence
        let ltproc = EoListNodeConverter::new(&nm, &*self.d_tproc, &adtcConvMap, None);
        // now print variables of the proof rule
        stream!(out, ssExplicit.str());
        stream!(out, ")", endl);
        if !conds.is_empty() {
            stream!(out, "  :premises (");
            for (j, c) in conds.iter().enumerate() {
                if j > 0 {
                    stream!(out, " ");
                }
                // note we apply list conversion to premises as well.
                let cc = self.d_tproc.convert(&su.apply(c), None);
                let cc = ltproc.convert(&cc, None);
                stream!(out, cc);
            }
            stream!(out, ")", endl);
        }
        stream!(out, "  :args (");
        let mut printedArg = false;
        for v in &uviList {
            stream!(out, if printedArg { " " } else { "" });
            printedArg = true;
            stream!(out, v);
        }
        // Special case: must print explicit types.
        // This is to handle rules where Kind::TYPE_OF appears in the
        // conclusion or in the premises. Since RARE rules do not take types
        // as arguments, we must add them here. The printer for proof steps
        // will add them in a similar manner.
        for et in rpr.getExplicitTypeOfList() {
            stream!(out, if printedArg { " " } else { "" });
            printedArg = true;
            Assert!(et.getKind() == Kind::TYPE_OF);
            let v = su.apply(&Node::from(&et[0]));
            let itet = adtcConvMap.get(&v);
            Assert!(itet.is_some());
            stream!(out, itet.expect("the type of an explicit type-of"));
        }
        stream!(out, ")", endl);
        let sconc = self.d_tproc.convert(&su.apply(&conc), None);
        let rhs = ltproc.convert(&Node::from(&sconc[1]), None);
        // do not apply singleton elimination to head
        let ltprocNse = EoListNodeConverter::new(&nm, &*self.d_tproc, &adtcConvMap, Some(false));
        let lhs = ltprocNse.convert(&Node::from(&sconc[0]), None);
        Assert!(sconc.getKind() == Kind::EQUAL);
        stream!(out, "  :conclusion (= ", lhs, " ", rhs, ")", endl);
        stream!(out, ")", endl);
    }

    /// Print the let list of lbind on out, as define commands
    fn printLetList(&self, out: &mut dyn ostream, lbind: &RefCell<LetBinding>) {
        let mut letList: Vec<Node> = Vec::new();
        lbind.borrow_mut().letify_list(&mut letList);
        for n in &letList {
            // use define commands, which do not invoke type checking
            let def = lbind.borrow().getDefinition(n);
            if !def.isNull() {
                // a defined symbol, whose definition is printed with the let
                // binding
                stream!(out, "(define ", n, " () ");
                <dyn Printer>::getPrinter(out).toStream_lbind(
                    out,
                    &(&def).into(),
                    Some(&lbind.borrow()),
                    true,
                );
                stream!(out, ")", endl);
                continue;
            }
            stream!(
                out,
                "(define ",
                self.d_termLetPrefix,
                lbind.borrow().getId(n),
                " () "
            );
            <dyn Printer>::getPrinter(out).toStream_lbind(
                out,
                &n.into(),
                Some(&lbind.borrow()),
                false,
            );
            stream!(out, ")", endl);
        }
    }

    /// Print the full proof pfn.
    /// @param out The output stream.
    /// @param pfn The proof node.
    /// @param psm The scope mode, which determines whether there are
    /// outermost scope to process in pfn. If this is the case, we print
    /// assume steps. By default DEFINITIONS_AND_ASSERTIONS.
    pub fn print(&mut self, out: &mut dyn ostream, pfn: &Pf, psm: Option<ProofScopeMode>) {
        // ensures options are set once and for all
        io_utils::applyOutputLanguage(out, Language::LANG_SMTLIB_V2_6);
        // A proof must contain complete terms, with bit-vectors in literal
        // form.
        io_utils::applyNodeDepth(out, -1);
        io_utils::applyBvPrintConstsAsIndexedSymbols(out, false);
        io_utils::applyPrintArithLitToken(out, true);
        io_utils::applyPrintSkolemDefinitions(out, true);
        // Eunoia proofs may not contain let. Sharing of terms is handled by
        // the define commands printed by this class, hence we never let
        // SMT-LIB printing letify terms.
        io_utils::applyDagThresh(out, 0);
        // allocate a print channel
        let mut aprint = EoPrintChannelOut::new(out, &self.d_lbind, true);
        self.print_channel(&mut aprint, pfn, psm);
    }

    /// Same as above, but with a Eunoia print channel.
    ///
    /// eikon: on any final channel, `EoPrintChannelOut` or pathos's
    /// (eo_pathos_channel). The declarations and the let list are printed
    /// only on a channel that prints text.
    pub fn print_channel(
        &mut self,
        aout: &mut dyn EoPrintChannel,
        pfn: &Pf,
        psm: Option<ProofScopeMode>,
    ) {
        let psm = psm.unwrap_or(ProofScopeMode::DEFINITIONS_AND_ASSERTIONS);
        Assert!(self.d_pletMap.is_empty());
        self.d_pfIdCounter = 0;
        self.d_topAssumps.clear();
        self.d_caMap.clear();

        let mut ascope: Option<Pf> = None;
        let mut dscope: Option<Pf> = None;
        let pnBody: Pf = match psm {
            ProofScopeMode::NONE => pfn.clone(),
            ProofScopeMode::UNIFIED => {
                ascope = Some(pfn.clone());
                Assert!(pfn.getRule() == ProofRule::SCOPE);
                pfn.getChildren()[0].clone()
            }
            ProofScopeMode::DEFINITIONS_AND_ASSERTIONS => {
                dscope = Some(pfn.clone());
                Assert!(pfn.getRule() == ProofRule::SCOPE);
                let a = pfn.getChildren()[0].clone();
                Assert!(a.getRule() == ProofRule::SCOPE);
                let body = a.getChildren()[0].clone();
                ascope = Some(a);
                body
            }
        };

        // Get the definitions and assertions and print the declarations from
        // them
        let definitions: Vec<Node> = dscope
            .as_ref()
            .map(|d| d.getArguments())
            .unwrap_or_default();
        let assertions: Vec<Node> = ascope
            .as_ref()
            .map(|a| a.getArguments())
            .unwrap_or_default();

        let proofPrintReference = self.base.options().borrow().proof().proofPrintReference;
        // If we are using a global let binding, the ordinary definitions are
        // printed with the let binding, which ensures they are printed after
        // the terms their bodies depend on, and before the terms that contain
        // them. This includes definitions of functions as lambdas (in
        // higher-order logic), whose bodies may depend on other defined
        // symbols.
        let mut letDefs: HashSet<Node> = HashSet::default();
        if !proofPrintReference {
            for n in &definitions {
                if n.getKind() == Kind::EQUAL && n[0].isVar() {
                    // convert separately to ensure node ids are assigned in a
                    // deterministic order
                    let sym = self.d_tproc.convert(&Node::from(&n[0]), None);
                    let body = self.d_tproc.convert(&Node::from(&n[1]), None);
                    self.d_lbind.borrow_mut().addDefinition(&sym, &body);
                    letDefs.insert(Node::from(&n[0]));
                }
            }
        }
        let mut wasAlloc = false;
        let mut eletify = EoPrintChannelPre::new(&self.d_lbind);
        for i in 0..2 {
            if i == 1
                && let Some(out) = aout.getTextStream()
            {
                // do not need to print DSL rules
                if !proofPrintReference {
                    // [1] print the declarations
                    let eprinter: Rc<dyn Printer> =
                        Rc::new(Smt2Printer::new(Some(Variant::eo_variant)));
                    let conv: Rc<dyn NodeConverter> = self.d_tproc.clone();
                    // eikon: the declarations are sorted by node id, so that
                    // the proof does not depend on the order of a hash set;
                    // cvc5 does not sort them, to reduce overhead
                    // (docs/cvc5-changes.md, "Proofs declare their symbols
                    // in hash order").
                    let pb = PrintBenchmark::new(
                        &self.base.nodeManager(),
                        &eprinter,
                        Some(true),
                        Some(&conv),
                    );
                    let mut outDecl = stringstream::new();
                    let mut outDef = stringstream::new();
                    // never letify terms in declarations or definitions
                    io_utils::applyDagThresh(&mut outDecl, 0);
                    io_utils::applyDagThresh(&mut outDef, 0);
                    io_utils::applyNodeDepth(&mut outDef, -1);
                    io_utils::applyBvPrintConstsAsIndexedSymbols(&mut outDef, false);
                    io_utils::applyPrintArithLitToken(&mut outDef, true);
                    pb.printDeclarationsFrom(
                        &mut outDecl,
                        Some(&mut outDef),
                        &definitions,
                        &assertions,
                        Some(&letDefs),
                    );
                    stream!(out, outDecl.str());
                    // [2] print the definitions not printed with the let
                    // binding
                    stream!(out, outDef.str());
                }
                // [3] print proof-level term bindings, including the
                // definitions in letDefs
                self.printLetList(out, &self.d_lbind);
            }
            let ao: &mut dyn EoPrintChannel = if i == 0 { &mut eletify } else { &mut *aout };
            // [4] print (unique) assumptions, including definitions, which
            // are the top-level assumptions of the proof body
            self.d_topAssumps.clear();
            for n in &assertions {
                if !self.d_topAssumps.insert(n.clone()) {
                    continue;
                }
                let id = self.allocateAssumeId(n, &mut wasAlloc);
                let nc = self.d_tproc.convert(n, None);
                ao.printAssume(&nc, id, false);
            }
            for n in &definitions {
                if n.getKind() != Kind::EQUAL {
                    // skip define-fun-rec?
                    continue;
                }
                if !self.d_topAssumps.insert(n.clone()) {
                    continue;
                }
                let id = self.allocateAssumeId(n, &mut wasAlloc);
                let f = self.d_tproc.convert(&Node::from(&n[0]), None);
                let lam = self.d_tproc.convert(&Node::from(&n[1]), None);
                if proofPrintReference {
                    // The definitions are not printed above. In the reference
                    // file, they are assertions over declared symbols.
                    ao.printAssume(&f.eqNode(&lam), id, false);
                    continue;
                }
                // define-fun are HO equalities that can be proven by refl
                ao.printStep(
                    "refl",
                    &f.eqNode(&lam),
                    id,
                    &[],
                    std::slice::from_ref(&lam),
                    false,
                );
            }
            // [5] print proof body
            self.printProofInternal(ao, &pnBody, i == 1);
        }
        // [6] If the body of the proof is an assumption, then no step was
        // printed for it above and the proof would end with an assume
        // command. We print a dummy step here so that the proof always ends
        // with a step.
        if pnBody.getRule() == ProofRule::ASSUME {
            self.printAssumeBodyStep(aout, &pnBody);
        }
    }

    /// Print a dummy step deriving the assumption pn from itself, which
    /// ensures that the proof ends with a step
    fn printAssumeBodyStep(&mut self, aout: &mut dyn EoPrintChannel, pn: &ProofNode) {
        Assert!(pn.getRule() == ProofRule::ASSUME);
        // The body of the proof is an assumption. This is the case e.g. if
        // false is one of the input assertions, in which case the proof of
        // false is the assumption of false itself. Since we require that
        // proofs end with a step and not an assume command, we print a dummy
        // derivation of the assumed formula F from the assumption of F:
        //
        //                            ------------- refl
        //   @p_a: F                  @p_r: (= F F)
        //  ------------------------------------------ eq_resolve
        //   @p_c: F
        let f = self.d_tproc.convert(&pn.getResult(), None);
        let mut wasAlloc = false;
        let aid = self.allocateAssumeId(&pn.getResult(), &mut wasAlloc);
        if wasAlloc {
            // Print the assumption if it was not printed above, which should
            // only happen if we are not printing the proof within a scope.
            aout.printAssume(&f, aid, false);
        }
        self.d_pfIdCounter += 1;
        let rid = self.d_pfIdCounter;
        aout.printStep(
            "refl",
            &f.eqNode(&f),
            rid,
            &[],
            std::slice::from_ref(&f),
            false,
        );
        self.d_pfIdCounter += 1;
        aout.printStep(
            "eq_resolve",
            &f,
            self.d_pfIdCounter,
            &[aid, rid],
            &[],
            false,
        );
        // Note that F is not necessarily false here, since this method
        // applies to any proof whose body is an assumption, e.g. the
        // preprocessed input proof printed when proof logging. The dummy step
        // is unnecessary in that case, but harmless.
    }

    /// Print proof internal, after term lets and proofs for assumptions have
    /// been computed.
    fn printProofInternal(&mut self, out: &mut dyn EoPrintChannel, pn: &Pf, addToCache: bool) {
        // the stack
        let mut visit: Vec<Pf> = vec![pn.clone()];
        // Whether we have to process children.
        // This map is dependent on the proof assumption context, e.g.
        // subproofs of SCOPE are reprocessed if they happen to occur in
        // different proof scopes.
        let processingChildren: CDHashMap<usize, bool> = CDHashMap::new(&self.d_passumeCtx);
        // The SCOPE proofs whose closed subproofs we have processed, see
        // getClosedSubproofs.
        let hoisted: CDHashSet<usize> = CDHashSet::new(&self.d_passumeCtx);
        while let Some(cur) = visit.last().cloned() {
            let ck = key(&cur);
            if self.d_alreadyPrinted.contains(&ck) {
                visit.pop();
                continue;
            }
            let pit = processingChildren.find(&ck).map(|e| *e.get());
            match pit {
                None => {
                    let r = cur.getRule();
                    if r == ProofRule::ASSUME {
                        // ignore
                        visit.pop();
                        continue;
                    }
                    if r == ProofRule::SCOPE && !hoisted.contains(&ck) {
                        // Process the closed subproofs of the body of the
                        // scope beforehand, so that they are printed outside
                        // of the scope and can be shared.
                        hoisted.insert(&ck);
                        let mut pfs: Vec<Pf> = Vec::new();
                        self.getClosedSubproofs(&cur.getChildren()[0], &mut pfs);
                        let mut hasHoisted = false;
                        for p in pfs {
                            // skip those already processed in this traversal
                            if processingChildren.find(&key(&p)).is_none() {
                                visit.push(p);
                                hasHoisted = true;
                            }
                        }
                        if hasHoisted {
                            continue;
                        }
                    }
                    // print preorder traversal
                    self.printStepPre(out, &cur);
                    processingChildren.insert(&ck, &true);
                    // will revisit this proof node
                    let children = self.getChildrenFromProofRule(&cur);
                    // visit each child
                    visit.extend(children);
                }
                Some(processing) => {
                    visit.pop();
                    if processing {
                        processingChildren.insert(&ck, &false);
                        // print postorder traversal
                        self.printStepPost(out, &cur);
                        if addToCache {
                            self.d_alreadyPrinted.insert(&ck);
                        }
                    }
                }
            }
        }
    }

    /// Get the closed subproofs of pn, i.e. the maximal subproofs whose free
    /// assumptions are among the top-level assumptions, which may be printed
    /// outside of the scope of pn.
    fn getClosedSubproofs(&mut self, pn: &Pf, pfs: &mut Vec<Pf>) {
        let mut visited: HashSet<usize> = HashSet::default();
        let mut visit: Vec<Pf> = vec![pn.clone()];
        while let Some(cur) = visit.pop() {
            let ck = key(&cur);
            if cur.getRule() == ProofRule::ASSUME
                || !visited.insert(ck)
                || self.d_alreadyPrinted.contains(&ck)
            {
                continue;
            }
            // closed if all of its free assumptions are top-level assumptions
            if !containsAssumption_cached(&cur, &mut self.d_caMap, &self.d_topAssumps) {
                pfs.push(cur);
                continue;
            }
            visit.extend(self.getChildrenFromProofRule(&cur));
        }
    }

    /// Called at preorder traversal of proof node pn. Prints (if necessary)
    /// to out.
    fn printStepPre(&mut self, out: &mut dyn EoPrintChannel, pn: &ProofNode) {
        // if we haven't yet allocated a proof id, do it now
        let r = pn.getRule();
        if r == ProofRule::SCOPE {
            // The assumptions only are valid within the body of the SCOPE,
            // thus we push a context scope.
            self.d_passumeCtx.push();
            for a in pn.getArguments() {
                let aid = self.allocateAssumePushId(&a);
                let aa = self.d_tproc.convert(&a, None);
                // print a push
                out.printAssume(&aa, aid, true);
            }
        }
    }

    /// Get the children of the proof node pn that we print as premises.
    fn getChildrenFromProofRule(&self, pn: &ProofNode) -> Vec<Pf> {
        let cc = pn.getChildren();
        if pn.getRule() == ProofRule::CONG {
            // Ignore prefix of premises that are just REFL. Moreover this is
            // required to ensure CONG over APPLY_INDEXED_SYMBOLIC do not
            // include premises stating equality over indices to indexed
            // operators, which cong does not handle.
            let mut start = 0;
            while start < cc.len() && {
                let r = cc[start].getResult();
                r[0] == r[1]
            } {
                start += 1;
            }
            let res = pn.getResult();
            if res[0].isClosure() {
                // Ignore the children after the required arguments.
                // This ensures that we ignore e.g. equalities between
                // patterns which can appear in term conversion proofs.
                let arity = metakind::getMinArityForKind(res[0].getKind()) as usize;
                return cc[start..arity - 1].to_vec();
            } else if start > 0 {
                return cc[start..].to_vec();
            }
        }
        cc.to_vec()
    }

    /// Get the arguments of the proof node pn that we print.
    fn getArgsFromProofRule(&mut self, pn: &ProofNode) -> Vec<Node> {
        let mut args: Vec<Node> = Vec::new();
        let pargs = pn.getArguments();
        match pn.getRule() {
            ProofRule::HO_CONG => {
                // argument is ignored
                return args;
            }
            ProofRule::INSTANTIATE => {
                // ignore arguments past the term vector
                args.push(self.d_tproc.convert(&pargs[0], None));
                return args;
            }
            ProofRule::DSL_REWRITE => {
                let mut dr = ProofRewriteRule::NONE;
                if !getRewriteRule(&pargs[0], &mut dr) {
                    Unhandled!("Failed to get DSL proof rule");
                }
                let rdb = self.d_rdb.clone().expect("the rewrite database");
                let rpr = rdb.getRule(dr);
                let ss: Vec<Node> = pargs[1..].to_vec();
                let mut witnessTerms: Vec<(Kind, Vec<Node>)> = Vec::new();
                rpr.getConclusionFor_witness(&ss, &mut witnessTerms);
                // the arguments are the computed witness terms
                for (k, ws) in &witnessTerms {
                    if *k == Kind::UNDEFINED_KIND {
                        Assert!(ws.len() == 1);
                        args.push(self.d_tproc.convert(&ws[0], None));
                    } else {
                        let wargs: Vec<Node> =
                            ws.iter().map(|wc| self.d_tproc.convert(wc, None)).collect();
                        args.push(self.d_tproc.mkInternalApp(
                            &Smt2Printer::smtKindString(*k),
                            &wargs,
                            &self.d_absType,
                            None,
                        ));
                    }
                }
                // special case: explicit type-of terms, which require explicit
                // type arguments
                let et = self
                    .d_explicitTypeOf
                    .entry(dr)
                    .or_insert_with(|| rpr.getExplicitTypeOfList())
                    .clone();
                if !et.is_empty() {
                    let fvs = rpr.getVarList();
                    AlwaysAssert!(fvs.len() == ss.len());
                    for t in &et {
                        Assert!(t.getKind() == Kind::TYPE_OF);
                        let tts = Node::from(&t[0]).substitute_iter(fvs, &ss, None);
                        args.push(self.d_tproc.typeAsNode(&tts.getType(None)));
                    }
                }
                return args;
            }
            ProofRule::THEORY_REWRITE => {
                // ignore the identifier
                Assert!(pargs.len() == 2);
                args.push(self.d_tproc.convert(&pargs[1], None));
                return args;
            }
            _ => {}
        }
        for a in &pargs {
            args.push(self.d_tproc.convert(a, None));
        }
        args
    }

    /// Called at postorder traversal of proof node pn. Prints (if
    /// necessary) to out.
    fn printStepPost(&mut self, out: &mut dyn EoPrintChannel, pn: &ProofNode) {
        Assert!(pn.getRule() != ProofRule::ASSUME);
        // if we have yet to allocate a proof id, do it now
        let mut wasAlloc = false;
        let conclusion = self.d_tproc.convert(&pn.getResult(), None);
        // print conclusion only if option is set, or this is false
        let conclusionPrint = if self.base.options().borrow().proof().proofPrintConclusion
            || conclusion == self.d_false
        {
            conclusion.clone()
        } else {
            Node::null()
        };
        let r = pn.getRule();
        let children = self.getChildrenFromProofRule(pn);
        let handled = Self::isHandled(&self.base.options().borrow(), pn);
        let args = if handled {
            self.getArgsFromProofRule(pn)
        } else {
            Vec::new()
        };
        let id = self.allocateProofId(pn, &mut wasAlloc);
        // get the premises
        let mut premises: Vec<usize> = Vec::new();
        for c in &children {
            // if assume, lookup in passumeMap
            let pid = if c.getRule() == ProofRule::ASSUME {
                let ita = self.d_passumeMap.find(&c.getResult());
                Assert!(ita.is_some());
                *ita.expect("the identifier of an assumption").get()
            } else {
                let itp = self.d_pletMap.get(&key(c));
                Assert!(itp.is_some());
                *itp.expect("the identifier of a premise")
            };
            premises.push(pid);
        }
        // if we don't handle the rule, print trust (eikon: always allowed,
        // above)
        if !handled {
            out.printTrustStep(
                pn.getRule(),
                &conclusionPrint,
                id,
                &premises,
                &pn.getArguments(),
                &conclusion,
            );
            return;
        }
        if r == ProofRule::ANNOTATE {
            Assert!(premises.len() == 1);
            self.d_pletMap.insert(key(pn), premises[0]);
            return;
        }
        let rname = self.getRuleName(pn);
        if r == ProofRule::SCOPE {
            if args.is_empty() {
                // If there are no premises, any reference to this proof can
                // just refer to the body.
                self.d_pletMap.insert(key(pn), premises[0]);
            } else {
                // Assuming the body of the scope has identifier id_0, the
                // following prints: (step-pop id_1 :rule scope :premises
                // (id_0))
                // ...
                // (step-pop id_n :rule scope :premises (id_{n-1}))
                // (step id :rule process_scope :premises (id_n) :args (C))
                for _ in 0..args.len() {
                    // Manually increment proof id counter and premises. Note
                    // they will only be used locally here to chain together
                    // the pops mentioned above.
                    self.d_pfIdCounter += 1;
                    let tmpId = self.d_pfIdCounter;
                    out.printStep(&rname, &Node::null(), tmpId, &premises, &[], true);
                    // The current id is the premises of the next.
                    premises.clear();
                    premises.push(tmpId);
                }
                // Finish with the process scope step.
                let pargs = vec![self.d_tproc.convert(&children[0].getResult(), None)];
                out.printStep(
                    "process_scope",
                    &conclusionPrint,
                    id,
                    &premises,
                    &pargs,
                    false,
                );
            }
            // We are done with the assumptions in scope, pop a context.
            self.d_passumeCtx.pop();
        } else {
            out.printStep(&rname, &conclusionPrint, id, &premises, &args, false);
        }
    }

    /// Allocate the identifier for an assume-push step for assumption a.
    fn allocateAssumePushId(&mut self, a: &Node) -> usize {
        let mut wasAlloc = false;
        let mut aid = self.allocateAssumeId(a, &mut wasAlloc);
        // if we assigned an id to the assumption
        if !wasAlloc {
            // otherwise we shadow, just use a dummy
            self.d_pfIdCounter += 1;
            aid = self.d_pfIdCounter;
        }
        aid
    }

    /// Allocate (if necessary) the identifier for an assume step for the
    /// assumption for formula n and return the identifier. Note this
    /// identifier is unique for each assumed formula, although multiple
    /// assume steps may be printed with the same id. wasAlloc is set to true
    /// if the identifier was newly allocated.
    fn allocateAssumeId(&mut self, n: &Node, wasAlloc: &mut bool) -> usize {
        if let Some(it) = self.d_passumeMap.find(n) {
            *wasAlloc = false;
            return *it.get();
        }
        *wasAlloc = true;
        self.d_pfIdCounter += 1;
        self.d_passumeMap.insert(n, &self.d_pfIdCounter);
        self.d_pfIdCounter
    }

    /// Allocate (if necessary) the identifier for step
    fn allocateProofId(&mut self, pn: &ProofNode, wasAlloc: &mut bool) -> usize {
        if let Some(it) = self.d_pletMap.get(&key(pn)) {
            *wasAlloc = false;
            return *it;
        }
        *wasAlloc = true;
        self.d_pfIdCounter += 1;
        self.d_pletMap.insert(key(pn), self.d_pfIdCounter);
        self.d_pfIdCounter
    }
}
