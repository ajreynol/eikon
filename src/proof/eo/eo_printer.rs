//! Port of src/proof/eo/eo_printer.{h,cpp}.
//!
//! The printer for the Eunoia format (CPC). Tracing is omitted.
//!
//! eikon: so far only the static functions that say whether a step can be
//! printed in CPC, which the final proof callback asks for every step when
//! checking for complete proofs (smt/proof_final_callback); the printer
//! itself is not yet ported. Their cases follow eikon's `ProofRule`, which
//! grows with the code that makes the rules: a rule that eikon does not yet
//! have cannot be asked about, and is added here with the rule (in cvc5's
//! order). The cases that only unrestricted builds handle are left out,
//! as safe mode fixes `--safe-mode` (an expert option) to `safe`
//! (docs/porting.md, "Safe mode decides the scope"): ARITH_TRANS_*,
//! SETS_FILTER_UP, SETS_FILTER_DOWN and BAGS_* among the proof rules, and
//! ARITH_POW_ELIM, ARRAYS_SELECT_CONST, BETA_REDUCE, LAMBDA_ELIM,
//! BAGS_TABLE_PROJECT_ELIM, DT_TUPLE_PROJECT_ELIM and DT_NULLABLE_LIFT_*
//! among the rewrites. Each returns false in safe mode, as the default case
//! does. `isHandledBitblastStep` comes with the rule BV_BITBLAST_STEP, its
//! only use.

use crate::expr::node_algorithm as expr;
use crate::expr::sequence::Sequence;
use crate::proof::proof_node::ProofNode;
use crate::rewriter::rewrites::getRewriteRule;
use crate::theory::builtin::generic_op::GenericOp;
use crate::theory::strings::regexp_entail::RegExpEntail;
use crate::theory::strings::theory_strings_utils::utils;
use crate::theory::strings::word::Word;
use crate::util::hash::HashSet;
use crate::util::string::String as CvcString;
use crate::{Assert, Kind, Node, Options, ProofRewriteRule, ProofRule, TNode};

/// An printer for the Eunoia format.
///
/// eikon: the printer's state comes with the printer (above).
pub struct EoPrinter;

impl EoPrinter {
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
            | ProofRule::ARITH_SUM_UB
            | ProofRule::ARITH_MULT_POS
            | ProofRule::ARITH_MULT_NEG
            | ProofRule::ARITH_MULT_TANGENT
            | ProofRule::ARITH_MULT_SIGN
            | ProofRule::ARITH_MULT_ABS_COMPARISON
            | ProofRule::SKOLEM_INTRO
            | ProofRule::CONCAT_CSPLIT
            | ProofRule::CONCAT_CPROP
            | ProofRule::CONCAT_SPLIT
            | ProofRule::CONCAT_LPROP
            | ProofRule::ITE_EQ
            | ProofRule::INSTANTIATE
            | ProofRule::ALPHA_EQUIV
            | ProofRule::QUANT_VAR_REORDERING
            | ProofRule::ENCODE_EQ_INTRO
            | ProofRule::UBV_TO_INT_RANGE
            | ProofRule::ACI_NORM
            | ProofRule::ABSORB
            | ProofRule::ARITH_POLY_NORM
            | ProofRule::ARITH_POLY_NORM_REL
            | ProofRule::BV_POLY_NORM
            | ProofRule::BV_POLY_NORM_EQ
            | ProofRule::ANNOTATE
            | ProofRule::DSL_REWRITE => true,
            ProofRule::THEORY_REWRITE => {
                let mut id = ProofRewriteRule::NONE;
                getRewriteRule(&pargs[0], &mut id);
                Self::isHandledTheoryRewrite(opts, id, &pargs[1])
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
}
