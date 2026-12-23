//! Port of src/api/cpp/cvc5.cpp.
//!
//! The cvc5 C++ API.
//!
//! eikon: the classes are declared in include/cvc5/cvc5.rs, and their
//! methods are defined here, in cvc5.cpp's order. `CVC5_API_TRY_CATCH_BEGIN`
//! and `CVC5_API_TRY_CATCH_END` around a body are `CVC5_API_TRY_CATCH!`
//! (src/api/cpp/cvc5_checks.rs). Overloads are told apart as elsewhere
//! (docs/porting.md, "Conventions"): trailing default arguments are
//! `Option`s, and the overload cvc5 declares first keeps the bare name
//! (`mkTerm(kind, children)`, `mkTerm_op(op, children)`). `operator==` and
//! the orderings are `PartialEq` and `PartialOrd`, whose bodies cvc5 wraps
//! in a try block that has nothing to catch; `operator<<` is `Display`,
//! whose `to_string()` is `toString()`; `operator[]` is the method `index`;
//! `std::hash<T>` is `THashFunction::hash`, which `Hash` calls. A copy
//! constructor is `Clone`; a destructor that asserts and releases the
//! wrapped object is `Drop`, which releases it first, as cvc5 does.
//!
//! Not ported: the destructors of the exception classes, which are defined
//! here only to anchor their type information; the rounding modes'
//! conversion tables, with floating point; `PluginInternal`, with `Plugin`;
//! and what include/cvc5/cvc5.rs leaves out. The kinds that safe mode
//! excludes are not in the conversion tables, as they are not in either
//! `Kind` (docs/porting.md, "Safe mode decides the scope").

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fmt;
use std::hash::{Hash, Hasher};
use std::rc::Rc;
use std::sync::LazyLock;

use crate as internal;
use crate::base::exception::{catch, rethrow};
use crate::include::cvc5::cvc5::*;
use crate::include::cvc5::cvc5_kind::{Kind, KindHashFunction, SortKind, SortKindHashFunction};
use crate::include::cvc5::cvc5_types::modes;
use crate::util::statistics_value::StatExportData;
use crate::{AnnotationId, ProofRewriteRule, ProofRule, SkolemId, Unreachable, throw};
use crate::{
    Assert, AssertEqual, CVC5_API_ARG_AT_INDEX_CHECK_EXPECTED, CVC5_API_ARG_CHECK_EXPECTED,
    CVC5_API_ARG_CHECK_NOT_NULL, CVC5_API_ARG_CHECK_TM, CVC5_API_ARG_SIZE_CHECK_EXPECTED,
    CVC5_API_CHECK, CVC5_API_CHECK_DOMAIN_SORTS, CVC5_API_CHECK_NOT_NULL, CVC5_API_CHECK_OP_INDEX,
    CVC5_API_CHECK_SORT, CVC5_API_CHECK_SORTS, CVC5_API_CHECK_TERM, CVC5_API_CHECK_TERMS_WITH_SORT,
    CVC5_API_KIND_CHECK, CVC5_API_KIND_CHECK_EXPECTED, CVC5_API_OP_CHECK_ARITY,
    CVC5_API_RECOVERABLE_ARG_CHECK_EXPECTED, CVC5_API_RECOVERABLE_CHECK,
    CVC5_API_SOLVER_CHECK_BOUND_VAR_AT_INDEX, CVC5_API_SOLVER_CHECK_BOUND_VARS,
    CVC5_API_SOLVER_CHECK_BOUND_VARS_DEF_FUN_SORTS, CVC5_API_SOLVER_CHECK_CODOMAIN_SORT,
    CVC5_API_SOLVER_CHECK_DOMAIN_SORTS, CVC5_API_SOLVER_CHECK_DTCTORDECL_AT_INDEX,
    CVC5_API_SOLVER_CHECK_GRAMMAR, CVC5_API_SOLVER_CHECK_SORT, CVC5_API_SOLVER_CHECK_SORTS,
    CVC5_API_SOLVER_CHECK_TERM, CVC5_API_SOLVER_CHECK_TERM_WITH_SORT, CVC5_API_SOLVER_CHECK_TERMS,
    CVC5_API_SOLVER_CHECK_TERMS_WITH_SORT, CVC5_API_TERM_CHECK_TERMS_WITH_TERMS_SORT_EQUAL_TO,
    CVC5_API_TM_CHECK_BOUND_VARS, CVC5_API_TM_CHECK_CODOMAIN_SORT, CVC5_API_TM_CHECK_DOMAIN_SORTS,
    CVC5_API_TM_CHECK_DTDECL, CVC5_API_TM_CHECK_DTDECLS, CVC5_API_TM_CHECK_OP,
    CVC5_API_TM_CHECK_SORT, CVC5_API_TM_CHECK_SORT_AT_INDEX, CVC5_API_TM_CHECK_SORTS,
    CVC5_API_TM_CHECK_TERM, CVC5_API_TM_CHECK_TERMS, CVC5_API_TRY_CATCH,
    CVC5_API_UNSUPPORTED_CHECK, CVC5_EQUAL, stream,
};

/// eikon: `d_nm == arg.d_nm` for two `NodeManagerSharedPtr`s, which compares
/// the pointers.
pub fn same_nm(a: &NodeManagerSharedPtr, b: &NodeManagerSharedPtr) -> bool {
    match (a, b) {
        (Some(a), Some(b)) => Rc::ptr_eq(a, b),
        (None, None) => true,
        _ => false,
    }
}

/// eikon: `d_nm == arg.d_nm` where `d_nm` is a term manager's node manager,
/// which is never null.
pub fn same_nm_tm(a: &Rc<internal::NodeManager>, b: &NodeManagerSharedPtr) -> bool {
    matches!(b, Some(b) if Rc::ptr_eq(a, b))
}

/* -------------------------------------------------------------------------- */
/* APIStatistics                                                              */
/* -------------------------------------------------------------------------- */

pub(crate) struct APIStatistics {
    pub(crate) d_consts: internal::util::statistics_stats::HistogramStat<internal::TypeConstant>,
    pub(crate) d_vars: internal::util::statistics_stats::HistogramStat<internal::TypeConstant>,
    pub(crate) d_terms: internal::util::statistics_stats::HistogramStat<Kind>,
}

/* -------------------------------------------------------------------------- */
/* Kind                                                                       */
/* -------------------------------------------------------------------------- */

/// Mapping from external (API) kind to internal kind.
static s_kinds: LazyLock<HashMap<Kind, (internal::Kind, &'static str)>> = LazyLock::new(|| {
    HashMap::from([
        (
            Kind::INTERNAL_KIND,
            (internal::Kind::UNDEFINED_KIND, "INTERNAL_KIND"),
        ),
        (
            Kind::UNDEFINED_KIND,
            (internal::Kind::UNDEFINED_KIND, "UNDEFINED_KIND"),
        ),
        (Kind::NULL_TERM, (internal::Kind::NULL_EXPR, "NULL_TERM")),
        /* Builtin ---------------------------------------------------------- */
        (
            Kind::UNINTERPRETED_SORT_VALUE,
            (
                internal::Kind::UNINTERPRETED_SORT_VALUE,
                "UNINTERPRETED_SORT_VALUE",
            ),
        ),
        (Kind::EQUAL, (internal::Kind::EQUAL, "EQUAL")),
        (Kind::DISTINCT, (internal::Kind::DISTINCT, "DISTINCT")),
        (Kind::CONSTANT, (internal::Kind::VARIABLE, "CONSTANT")),
        (Kind::VARIABLE, (internal::Kind::BOUND_VARIABLE, "VARIABLE")),
        (Kind::SKOLEM, (internal::Kind::SKOLEM, "SKOLEM")),
        (Kind::SEXPR, (internal::Kind::SEXPR, "SEXPR")),
        (Kind::LAMBDA, (internal::Kind::LAMBDA, "LAMBDA")),
        (Kind::WITNESS, (internal::Kind::WITNESS, "WITNESS")),
        /* Boolean ---------------------------------------------------------- */
        (
            Kind::CONST_BOOLEAN,
            (internal::Kind::CONST_BOOLEAN, "CONST_BOOLEAN"),
        ),
        (Kind::NOT, (internal::Kind::NOT, "NOT")),
        (Kind::AND, (internal::Kind::AND, "AND")),
        (Kind::IMPLIES, (internal::Kind::IMPLIES, "IMPLIES")),
        (Kind::OR, (internal::Kind::OR, "OR")),
        (Kind::XOR, (internal::Kind::XOR, "XOR")),
        (Kind::ITE, (internal::Kind::ITE, "ITE")),
        /* UF --------------------------------------------------------------- */
        (Kind::APPLY_UF, (internal::Kind::APPLY_UF, "APPLY_UF")),
        (
            Kind::CARDINALITY_CONSTRAINT,
            (
                internal::Kind::CARDINALITY_CONSTRAINT,
                "CARDINALITY_CONSTRAINT",
            ),
        ),
        (Kind::HO_APPLY, (internal::Kind::HO_APPLY, "HO_APPLY")),
        /* Arithmetic ------------------------------------------------------- */
        (Kind::ADD, (internal::Kind::ADD, "ADD")),
        (Kind::MULT, (internal::Kind::MULT, "MULT")),
        (Kind::POW2, (internal::Kind::POW2, "POW2")),
        (Kind::LOG2, (internal::Kind::INTS_LOG2, "LOG2")),
        (Kind::SUB, (internal::Kind::SUB, "SUB")),
        (Kind::NEG, (internal::Kind::NEG, "NEG")),
        (Kind::DIVISION, (internal::Kind::DIVISION, "DIVISION")),
        (
            Kind::DIVISION_TOTAL,
            (internal::Kind::DIVISION_TOTAL, "DIVISION_TOTAL"),
        ),
        (
            Kind::INTS_DIVISION,
            (internal::Kind::INTS_DIVISION, "INTS_DIVISION"),
        ),
        (
            Kind::INTS_DIVISION_TOTAL,
            (internal::Kind::INTS_DIVISION_TOTAL, "INTS_DIVISION_TOTAL"),
        ),
        (
            Kind::INTS_MODULUS,
            (internal::Kind::INTS_MODULUS, "INTS_MODULUS"),
        ),
        (
            Kind::INTS_MODULUS_TOTAL,
            (internal::Kind::INTS_MODULUS_TOTAL, "INTS_MODULUS_TOTAL"),
        ),
        (Kind::ABS, (internal::Kind::ABS, "ABS")),
        (Kind::DIVISIBLE, (internal::Kind::DIVISIBLE, "DIVISIBLE")),
        (
            Kind::CONST_RATIONAL,
            (internal::Kind::CONST_RATIONAL, "CONST_RATIONAL"),
        ),
        (
            Kind::CONST_INTEGER,
            (internal::Kind::CONST_INTEGER, "CONST_INTEGER"),
        ),
        (Kind::LT, (internal::Kind::LT, "LT")),
        (Kind::LEQ, (internal::Kind::LEQ, "LEQ")),
        (Kind::GT, (internal::Kind::GT, "GT")),
        (Kind::GEQ, (internal::Kind::GEQ, "GEQ")),
        (Kind::IS_INTEGER, (internal::Kind::IS_INTEGER, "IS_INTEGER")),
        (Kind::TO_INTEGER, (internal::Kind::TO_INTEGER, "TO_INTEGER")),
        (Kind::TO_REAL, (internal::Kind::TO_REAL, "TO_REAL")),
        /* BV --------------------------------------------------------------- */
        (
            Kind::CONST_BITVECTOR,
            (internal::Kind::CONST_BITVECTOR, "CONST_BITVECTOR"),
        ),
        (
            Kind::BITVECTOR_CONCAT,
            (internal::Kind::BITVECTOR_CONCAT, "BITVECTOR_CONCAT"),
        ),
        (
            Kind::BITVECTOR_AND,
            (internal::Kind::BITVECTOR_AND, "BITVECTOR_AND"),
        ),
        (
            Kind::BITVECTOR_OR,
            (internal::Kind::BITVECTOR_OR, "BITVECTOR_OR"),
        ),
        (
            Kind::BITVECTOR_XOR,
            (internal::Kind::BITVECTOR_XOR, "BITVECTOR_XOR"),
        ),
        (
            Kind::BITVECTOR_NOT,
            (internal::Kind::BITVECTOR_NOT, "BITVECTOR_NOT"),
        ),
        (
            Kind::BITVECTOR_NAND,
            (internal::Kind::BITVECTOR_NAND, "BITVECTOR_NAND"),
        ),
        (
            Kind::BITVECTOR_NOR,
            (internal::Kind::BITVECTOR_NOR, "BITVECTOR_NOR"),
        ),
        (
            Kind::BITVECTOR_XNOR,
            (internal::Kind::BITVECTOR_XNOR, "BITVECTOR_XNOR"),
        ),
        (
            Kind::BITVECTOR_COMP,
            (internal::Kind::BITVECTOR_COMP, "BITVECTOR_COMP"),
        ),
        (
            Kind::BITVECTOR_MULT,
            (internal::Kind::BITVECTOR_MULT, "BITVECTOR_MULT"),
        ),
        (
            Kind::BITVECTOR_ADD,
            (internal::Kind::BITVECTOR_ADD, "BITVECTOR_ADD"),
        ),
        (
            Kind::BITVECTOR_SUB,
            (internal::Kind::BITVECTOR_SUB, "BITVECTOR_SUB"),
        ),
        (
            Kind::BITVECTOR_NEG,
            (internal::Kind::BITVECTOR_NEG, "BITVECTOR_NEG"),
        ),
        (
            Kind::BITVECTOR_UDIV,
            (internal::Kind::BITVECTOR_UDIV, "BITVECTOR_UDIV"),
        ),
        (
            Kind::BITVECTOR_UREM,
            (internal::Kind::BITVECTOR_UREM, "BITVECTOR_UREM"),
        ),
        (
            Kind::BITVECTOR_SDIV,
            (internal::Kind::BITVECTOR_SDIV, "BITVECTOR_SDIV"),
        ),
        (
            Kind::BITVECTOR_SREM,
            (internal::Kind::BITVECTOR_SREM, "BITVECTOR_SREM"),
        ),
        (
            Kind::BITVECTOR_SMOD,
            (internal::Kind::BITVECTOR_SMOD, "BITVECTOR_SMOD"),
        ),
        (
            Kind::BITVECTOR_SHL,
            (internal::Kind::BITVECTOR_SHL, "BITVECTOR_SHL"),
        ),
        (
            Kind::BITVECTOR_LSHR,
            (internal::Kind::BITVECTOR_LSHR, "BITVECTOR_LSHR"),
        ),
        (
            Kind::BITVECTOR_ASHR,
            (internal::Kind::BITVECTOR_ASHR, "BITVECTOR_ASHR"),
        ),
        (
            Kind::BITVECTOR_ULT,
            (internal::Kind::BITVECTOR_ULT, "BITVECTOR_ULT"),
        ),
        (
            Kind::BITVECTOR_ULE,
            (internal::Kind::BITVECTOR_ULE, "BITVECTOR_ULE"),
        ),
        (
            Kind::BITVECTOR_UGT,
            (internal::Kind::BITVECTOR_UGT, "BITVECTOR_UGT"),
        ),
        (
            Kind::BITVECTOR_UGE,
            (internal::Kind::BITVECTOR_UGE, "BITVECTOR_UGE"),
        ),
        (
            Kind::BITVECTOR_SLT,
            (internal::Kind::BITVECTOR_SLT, "BITVECTOR_SLT"),
        ),
        (
            Kind::BITVECTOR_SLE,
            (internal::Kind::BITVECTOR_SLE, "BITVECTOR_SLE"),
        ),
        (
            Kind::BITVECTOR_SGT,
            (internal::Kind::BITVECTOR_SGT, "BITVECTOR_SGT"),
        ),
        (
            Kind::BITVECTOR_SGE,
            (internal::Kind::BITVECTOR_SGE, "BITVECTOR_SGE"),
        ),
        (
            Kind::BITVECTOR_ULTBV,
            (internal::Kind::BITVECTOR_ULTBV, "BITVECTOR_ULTBV"),
        ),
        (
            Kind::BITVECTOR_SLTBV,
            (internal::Kind::BITVECTOR_SLTBV, "BITVECTOR_SLTBV"),
        ),
        (
            Kind::BITVECTOR_NEGO,
            (internal::Kind::BITVECTOR_NEGO, "BITVECTOR_NEGO"),
        ),
        (
            Kind::BITVECTOR_UADDO,
            (internal::Kind::BITVECTOR_UADDO, "BITVECTOR_UADDO"),
        ),
        (
            Kind::BITVECTOR_SADDO,
            (internal::Kind::BITVECTOR_SADDO, "BITVECTOR_SADDO"),
        ),
        (
            Kind::BITVECTOR_UMULO,
            (internal::Kind::BITVECTOR_UMULO, "BITVECTOR_UMULO"),
        ),
        (
            Kind::BITVECTOR_SMULO,
            (internal::Kind::BITVECTOR_SMULO, "BITVECTOR_SMULO"),
        ),
        (
            Kind::BITVECTOR_USUBO,
            (internal::Kind::BITVECTOR_USUBO, "BITVECTOR_USUBO"),
        ),
        (
            Kind::BITVECTOR_SSUBO,
            (internal::Kind::BITVECTOR_SSUBO, "BITVECTOR_SSUBO"),
        ),
        (
            Kind::BITVECTOR_SDIVO,
            (internal::Kind::BITVECTOR_SDIVO, "BITVECTOR_SDIVO"),
        ),
        (
            Kind::BITVECTOR_ITE,
            (internal::Kind::BITVECTOR_ITE, "BITVECTOR_ITE"),
        ),
        (
            Kind::BITVECTOR_REDOR,
            (internal::Kind::BITVECTOR_REDOR, "BITVECTOR_REDOR"),
        ),
        (
            Kind::BITVECTOR_REDAND,
            (internal::Kind::BITVECTOR_REDAND, "BITVECTOR_REDAND"),
        ),
        (
            Kind::BITVECTOR_EXTRACT,
            (internal::Kind::BITVECTOR_EXTRACT, "BITVECTOR_EXTRACT"),
        ),
        (
            Kind::BITVECTOR_REPEAT,
            (internal::Kind::BITVECTOR_REPEAT, "BITVECTOR_REPEAT"),
        ),
        (
            Kind::BITVECTOR_ZERO_EXTEND,
            (
                internal::Kind::BITVECTOR_ZERO_EXTEND,
                "BITVECTOR_ZERO_EXTEND",
            ),
        ),
        (
            Kind::BITVECTOR_SIGN_EXTEND,
            (
                internal::Kind::BITVECTOR_SIGN_EXTEND,
                "BITVECTOR_SIGN_EXTEND",
            ),
        ),
        (
            Kind::BITVECTOR_ROTATE_LEFT,
            (
                internal::Kind::BITVECTOR_ROTATE_LEFT,
                "BITVECTOR_ROTATE_LEFT",
            ),
        ),
        (
            Kind::BITVECTOR_ROTATE_RIGHT,
            (
                internal::Kind::BITVECTOR_ROTATE_RIGHT,
                "BITVECTOR_ROTATE_RIGHT",
            ),
        ),
        (
            Kind::INT_TO_BITVECTOR,
            (internal::Kind::INT_TO_BITVECTOR, "INT_TO_BITVECTOR"),
        ),
        (
            Kind::BITVECTOR_UBV_TO_INT,
            (internal::Kind::BITVECTOR_UBV_TO_INT, "BITVECTOR_UBV_TO_INT"),
        ),
        (
            Kind::BITVECTOR_SBV_TO_INT,
            (internal::Kind::BITVECTOR_SBV_TO_INT, "BITVECTOR_SBV_TO_INT"),
        ),
        // note we silently change BITVECTOR_TO_NAT to BITVECTOR_UBV_TO_INT
        (
            Kind::BITVECTOR_TO_NAT,
            (internal::Kind::BITVECTOR_UBV_TO_INT, "BITVECTOR_TO_NAT"),
        ),
        (
            Kind::BITVECTOR_FROM_BOOLS,
            (internal::Kind::BITVECTOR_FROM_BOOLS, "BITVECTOR_FROM_BOOLS"),
        ),
        (
            Kind::BITVECTOR_BIT,
            (internal::Kind::BITVECTOR_BIT, "BITVECTOR_BIT"),
        ),
        /* Arrays ----------------------------------------------------------- */
        (Kind::SELECT, (internal::Kind::SELECT, "SELECT")),
        (Kind::STORE, (internal::Kind::STORE, "STORE")),
        (
            Kind::CONST_ARRAY,
            (internal::Kind::STORE_ALL, "CONST_ARRAY"),
        ),
        /* Datatypes -------------------------------------------------------- */
        (
            Kind::APPLY_SELECTOR,
            (internal::Kind::APPLY_SELECTOR, "APPLY_SELECTOR"),
        ),
        (
            Kind::APPLY_CONSTRUCTOR,
            (internal::Kind::APPLY_CONSTRUCTOR, "APPLY_CONSTRUCTOR"),
        ),
        (
            Kind::APPLY_TESTER,
            (internal::Kind::APPLY_TESTER, "APPLY_TESTER"),
        ),
        (
            Kind::APPLY_UPDATER,
            (internal::Kind::APPLY_UPDATER, "APPLY_UPDATER"),
        ),
        (
            Kind::TUPLE_PROJECT,
            (internal::Kind::TUPLE_PROJECT, "TUPLE_PROJECT"),
        ),
        /* Sets ------------------------------------------------------------- */
        (Kind::SET_EMPTY, (internal::Kind::SET_EMPTY, "SET_EMPTY")),
        (Kind::SET_UNION, (internal::Kind::SET_UNION, "SET_UNION")),
        (Kind::SET_INTER, (internal::Kind::SET_INTER, "SET_INTER")),
        (Kind::SET_MINUS, (internal::Kind::SET_MINUS, "SET_MINUS")),
        (Kind::SET_SUBSET, (internal::Kind::SET_SUBSET, "SET_SUBSET")),
        (Kind::SET_MEMBER, (internal::Kind::SET_MEMBER, "SET_MEMBER")),
        (
            Kind::SET_SINGLETON,
            (internal::Kind::SET_SINGLETON, "SET_SINGLETON"),
        ),
        (Kind::SET_INSERT, (internal::Kind::SET_INSERT, "SET_INSERT")),
        (Kind::SET_CHOOSE, (internal::Kind::SET_CHOOSE, "SET_CHOOSE")),
        (
            Kind::SET_IS_EMPTY,
            (internal::Kind::SET_IS_EMPTY, "SET_IS_EMPTY"),
        ),
        (
            Kind::SET_IS_SINGLETON,
            (internal::Kind::SET_IS_SINGLETON, "SET_IS_SINGLETON"),
        ),
        /* Strings ---------------------------------------------------------- */
        (
            Kind::STRING_CONCAT,
            (internal::Kind::STRING_CONCAT, "STRING_CONCAT"),
        ),
        (
            Kind::STRING_IN_REGEXP,
            (internal::Kind::STRING_IN_REGEXP, "STRING_IN_REGEXP"),
        ),
        (
            Kind::STRING_LENGTH,
            (internal::Kind::STRING_LENGTH, "STRING_LENGTH"),
        ),
        (
            Kind::STRING_SUBSTR,
            (internal::Kind::STRING_SUBSTR, "STRING_SUBSTR"),
        ),
        (
            Kind::STRING_UPDATE,
            (internal::Kind::STRING_UPDATE, "STRING_UPDATE"),
        ),
        (
            Kind::STRING_CHARAT,
            (internal::Kind::STRING_CHARAT, "STRING_CHARAT"),
        ),
        (
            Kind::STRING_CONTAINS,
            (internal::Kind::STRING_CONTAINS, "STRING_CONTAINS"),
        ),
        (
            Kind::STRING_INDEXOF,
            (internal::Kind::STRING_INDEXOF, "STRING_INDEXOF"),
        ),
        (
            Kind::STRING_INDEXOF_RE,
            (internal::Kind::STRING_INDEXOF_RE, "STRING_INDEXOF_RE"),
        ),
        (
            Kind::STRING_REPLACE,
            (internal::Kind::STRING_REPLACE, "STRING_REPLACE"),
        ),
        (
            Kind::STRING_REPLACE_ALL,
            (internal::Kind::STRING_REPLACE_ALL, "STRING_REPLACE_ALL"),
        ),
        (
            Kind::STRING_REPLACE_RE,
            (internal::Kind::STRING_REPLACE_RE, "STRING_REPLACE_RE"),
        ),
        (
            Kind::STRING_REPLACE_RE_ALL,
            (
                internal::Kind::STRING_REPLACE_RE_ALL,
                "STRING_REPLACE_RE_ALL",
            ),
        ),
        (
            Kind::STRING_TO_LOWER,
            (internal::Kind::STRING_TO_LOWER, "STRING_TO_LOWER"),
        ),
        (
            Kind::STRING_TO_UPPER,
            (internal::Kind::STRING_TO_UPPER, "STRING_TO_UPPER"),
        ),
        (Kind::STRING_REV, (internal::Kind::STRING_REV, "STRING_REV")),
        (
            Kind::STRING_FROM_CODE,
            (internal::Kind::STRING_FROM_CODE, "STRING_FROM_CODE"),
        ),
        (
            Kind::STRING_TO_CODE,
            (internal::Kind::STRING_TO_CODE, "STRING_TO_CODE"),
        ),
        (Kind::STRING_LT, (internal::Kind::STRING_LT, "STRING_LT")),
        (Kind::STRING_LEQ, (internal::Kind::STRING_LEQ, "STRING_LEQ")),
        (
            Kind::STRING_PREFIX,
            (internal::Kind::STRING_PREFIX, "STRING_PREFIX"),
        ),
        (
            Kind::STRING_SUFFIX,
            (internal::Kind::STRING_SUFFIX, "STRING_SUFFIX"),
        ),
        (
            Kind::STRING_IS_DIGIT,
            (internal::Kind::STRING_IS_DIGIT, "STRING_IS_DIGIT"),
        ),
        (
            Kind::STRING_FROM_INT,
            (internal::Kind::STRING_ITOS, "STRING_FROM_INT"),
        ),
        (
            Kind::STRING_TO_INT,
            (internal::Kind::STRING_STOI, "STRING_TO_INT"),
        ),
        (
            Kind::CONST_STRING,
            (internal::Kind::CONST_STRING, "CONST_STRING"),
        ),
        (
            Kind::STRING_TO_REGEXP,
            (internal::Kind::STRING_TO_REGEXP, "STRING_TO_REGEXP"),
        ),
        (
            Kind::REGEXP_CONCAT,
            (internal::Kind::REGEXP_CONCAT, "REGEXP_CONCAT"),
        ),
        (
            Kind::REGEXP_UNION,
            (internal::Kind::REGEXP_UNION, "REGEXP_UNION"),
        ),
        (
            Kind::REGEXP_INTER,
            (internal::Kind::REGEXP_INTER, "REGEXP_INTER"),
        ),
        (
            Kind::REGEXP_DIFF,
            (internal::Kind::REGEXP_DIFF, "REGEXP_DIFF"),
        ),
        (
            Kind::REGEXP_STAR,
            (internal::Kind::REGEXP_STAR, "REGEXP_STAR"),
        ),
        (
            Kind::REGEXP_PLUS,
            (internal::Kind::REGEXP_PLUS, "REGEXP_PLUS"),
        ),
        (Kind::REGEXP_OPT, (internal::Kind::REGEXP_OPT, "REGEXP_OPT")),
        (
            Kind::REGEXP_RANGE,
            (internal::Kind::REGEXP_RANGE, "REGEXP_RANGE"),
        ),
        (
            Kind::REGEXP_REPEAT,
            (internal::Kind::REGEXP_REPEAT, "REGEXP_REPEAT"),
        ),
        (
            Kind::REGEXP_LOOP,
            (internal::Kind::REGEXP_LOOP, "REGEXP_LOOP"),
        ),
        (
            Kind::REGEXP_NONE,
            (internal::Kind::REGEXP_NONE, "REGEXP_NONE"),
        ),
        (Kind::REGEXP_ALL, (internal::Kind::REGEXP_ALL, "REGEXP_ALL")),
        (
            Kind::REGEXP_ALLCHAR,
            (internal::Kind::REGEXP_ALLCHAR, "REGEXP_ALLCHAR"),
        ),
        (
            Kind::REGEXP_COMPLEMENT,
            (internal::Kind::REGEXP_COMPLEMENT, "REGEXP_COMPLEMENT"),
        ),
        // maps to the same kind as the string versions
        (
            Kind::SEQ_CONCAT,
            (internal::Kind::STRING_CONCAT, "SEQ_CONCAT"),
        ),
        (
            Kind::SEQ_LENGTH,
            (internal::Kind::STRING_LENGTH, "SEQ_LENGTH"),
        ),
        (
            Kind::SEQ_EXTRACT,
            (internal::Kind::STRING_SUBSTR, "SEQ_EXTRACT"),
        ),
        (
            Kind::SEQ_UPDATE,
            (internal::Kind::STRING_UPDATE, "SEQ_UPDATE"),
        ),
        (Kind::SEQ_AT, (internal::Kind::STRING_CHARAT, "SEQ_AT")),
        (
            Kind::SEQ_CONTAINS,
            (internal::Kind::STRING_CONTAINS, "SEQ_CONTAINS"),
        ),
        (
            Kind::SEQ_INDEXOF,
            (internal::Kind::STRING_INDEXOF, "SEQ_INDEXOF"),
        ),
        (
            Kind::SEQ_REPLACE,
            (internal::Kind::STRING_REPLACE, "SEQ_REPLACE"),
        ),
        (
            Kind::SEQ_REPLACE_ALL,
            (internal::Kind::STRING_REPLACE_ALL, "SEQ_REPLACE_ALL"),
        ),
        (Kind::SEQ_REV, (internal::Kind::STRING_REV, "SEQ_REV")),
        (
            Kind::SEQ_PREFIX,
            (internal::Kind::STRING_PREFIX, "SEQ_PREFIX"),
        ),
        (
            Kind::SEQ_SUFFIX,
            (internal::Kind::STRING_SUFFIX, "SEQ_SUFFIX"),
        ),
        (
            Kind::CONST_SEQUENCE,
            (internal::Kind::CONST_SEQUENCE, "CONST_SEQUENCE"),
        ),
        (Kind::SEQ_UNIT, (internal::Kind::SEQ_UNIT, "SEQ_UNIT")),
        (Kind::SEQ_NTH, (internal::Kind::SEQ_NTH, "SEQ_NTH")),
        /* Quantifiers ------------------------------------------------------ */
        (Kind::FORALL, (internal::Kind::FORALL, "FORALL")),
        (Kind::EXISTS, (internal::Kind::EXISTS, "EXISTS")),
        (
            Kind::VARIABLE_LIST,
            (internal::Kind::BOUND_VAR_LIST, "VARIABLE_LIST"),
        ),
        (
            Kind::INST_PATTERN,
            (internal::Kind::INST_PATTERN, "INST_PATTERN"),
        ),
        (
            Kind::INST_NO_PATTERN,
            (internal::Kind::INST_NO_PATTERN, "INST_NO_PATTERN"),
        ),
        (Kind::INST_POOL, (internal::Kind::INST_POOL, "INST_POOL")),
        (
            Kind::INST_ADD_TO_POOL,
            (internal::Kind::INST_ADD_TO_POOL, "INST_ADD_TO_POOL"),
        ),
        (
            Kind::SKOLEM_ADD_TO_POOL,
            (internal::Kind::SKOLEM_ADD_TO_POOL, "SKOLEM_ADD_TO_POOL"),
        ),
        (
            Kind::INST_ATTRIBUTE,
            (internal::Kind::INST_ATTRIBUTE, "INST_ATTRIBUTE"),
        ),
        (
            Kind::INST_PATTERN_LIST,
            (internal::Kind::INST_PATTERN_LIST, "INST_PATTERN_LIST"),
        ),
        (Kind::LAST_KIND, (internal::Kind::LAST_KIND, "LAST_KIND")),
    ])
});

/* -------------------------------------------------------------------------- */
/* SortKind                                                                   */
/* -------------------------------------------------------------------------- */

/// Mapping from external (API) kind to internal kind.
static s_sort_kinds: LazyLock<HashMap<SortKind, (internal::Kind, &'static str)>> =
    LazyLock::new(|| {
        HashMap::from([
            (
                SortKind::INTERNAL_SORT_KIND,
                (internal::Kind::UNDEFINED_KIND, "INTERNAL_SORT_KIND"),
            ),
            (
                SortKind::UNDEFINED_SORT_KIND,
                (internal::Kind::UNDEFINED_KIND, "UNDEFINED_SORT_KIND"),
            ),
            (
                SortKind::NULL_SORT,
                (internal::Kind::NULL_EXPR, "NULL_SORT"),
            ),
            /* Sorts ------------------------------------------------------------ */
            // Note that many entries in this map (e.g. for type constants) are
            // given only for completeness and are not used since we don't
            // construct sorts based on SortKind.
            (
                SortKind::ABSTRACT_SORT,
                (internal::Kind::ABSTRACT_TYPE, "ABSTRACT_SORT"),
            ),
            (
                SortKind::ARRAY_SORT,
                (internal::Kind::ARRAY_TYPE, "ARRAY_SORT"),
            ),
            (
                SortKind::BITVECTOR_SORT,
                (internal::Kind::BITVECTOR_TYPE, "BITVECTOR_SORT"),
            ),
            (
                SortKind::BOOLEAN_SORT,
                (internal::Kind::TYPE_CONSTANT, "BOOLEAN_SORT"),
            ),
            (
                SortKind::DATATYPE_SORT,
                (internal::Kind::DATATYPE_TYPE, "DATATYPE_SORT"),
            ),
            (
                SortKind::FUNCTION_SORT,
                (internal::Kind::FUNCTION_TYPE, "FUNCTION_SORT"),
            ),
            (
                SortKind::INTEGER_SORT,
                (internal::Kind::TYPE_CONSTANT, "INTEGER_SORT"),
            ),
            (
                SortKind::REAL_SORT,
                (internal::Kind::TYPE_CONSTANT, "REAL_SORT"),
            ),
            (
                SortKind::REGLAN_SORT,
                (internal::Kind::TYPE_CONSTANT, "REGLAN_SORT"),
            ),
            (
                SortKind::SEQUENCE_SORT,
                (internal::Kind::SEQUENCE_TYPE, "SEQUENCE_SORT"),
            ),
            (SortKind::SET_SORT, (internal::Kind::SET_TYPE, "SET_SORT")),
            (
                SortKind::STRING_SORT,
                (internal::Kind::TYPE_CONSTANT, "STRING_SORT"),
            ),
            (
                SortKind::TUPLE_SORT,
                (internal::Kind::TUPLE_TYPE, "TUPLE_SORT"),
            ),
            (
                SortKind::UNINTERPRETED_SORT,
                (internal::Kind::SORT_TYPE, "UNINTERPRETED_SORT"),
            ),
            (
                SortKind::LAST_SORT_KIND,
                (internal::Kind::LAST_KIND, "LAST_SORT_KIND"),
            ),
        ])
    });

/// Mapping from internal kind to external (API) kind.
static s_kinds_internal: LazyLock<HashMap<internal::Kind, Kind>> = LazyLock::new(|| {
    HashMap::from([
        (internal::Kind::UNDEFINED_KIND, Kind::UNDEFINED_KIND),
        (internal::Kind::NULL_EXPR, Kind::NULL_TERM),
        /* Builtin --------------------------------------------------------- */
        (
            internal::Kind::UNINTERPRETED_SORT_VALUE,
            Kind::UNINTERPRETED_SORT_VALUE,
        ),
        (internal::Kind::EQUAL, Kind::EQUAL),
        (internal::Kind::DISTINCT, Kind::DISTINCT),
        (internal::Kind::VARIABLE, Kind::CONSTANT),
        (internal::Kind::SKOLEM, Kind::SKOLEM),
        (internal::Kind::BOUND_VARIABLE, Kind::VARIABLE),
        (internal::Kind::SEXPR, Kind::SEXPR),
        (internal::Kind::LAMBDA, Kind::LAMBDA),
        (internal::Kind::WITNESS, Kind::WITNESS),
        /* Boolean --------------------------------------------------------- */
        (internal::Kind::CONST_BOOLEAN, Kind::CONST_BOOLEAN),
        (internal::Kind::NOT, Kind::NOT),
        (internal::Kind::AND, Kind::AND),
        (internal::Kind::IMPLIES, Kind::IMPLIES),
        (internal::Kind::OR, Kind::OR),
        (internal::Kind::XOR, Kind::XOR),
        (internal::Kind::ITE, Kind::ITE),
        /* UF -------------------------------------------------------------- */
        (internal::Kind::APPLY_UF, Kind::APPLY_UF),
        (
            internal::Kind::CARDINALITY_CONSTRAINT,
            Kind::CARDINALITY_CONSTRAINT,
        ),
        (internal::Kind::HO_APPLY, Kind::HO_APPLY),
        /* Arithmetic ------------------------------------------------------ */
        (internal::Kind::ADD, Kind::ADD),
        (internal::Kind::MULT, Kind::MULT),
        (internal::Kind::NONLINEAR_MULT, Kind::MULT),
        (internal::Kind::POW2, Kind::POW2),
        (internal::Kind::INTS_LOG2, Kind::LOG2),
        (internal::Kind::SUB, Kind::SUB),
        (internal::Kind::NEG, Kind::NEG),
        (internal::Kind::DIVISION, Kind::DIVISION),
        (internal::Kind::DIVISION_TOTAL, Kind::DIVISION_TOTAL),
        (internal::Kind::INTS_DIVISION, Kind::INTS_DIVISION),
        (
            internal::Kind::INTS_DIVISION_TOTAL,
            Kind::INTS_DIVISION_TOTAL,
        ),
        (internal::Kind::INTS_MODULUS, Kind::INTS_MODULUS),
        (internal::Kind::INTS_MODULUS_TOTAL, Kind::INTS_MODULUS_TOTAL),
        (internal::Kind::ABS, Kind::ABS),
        (internal::Kind::DIVISIBLE, Kind::DIVISIBLE),
        (internal::Kind::DIVISIBLE_OP, Kind::DIVISIBLE),
        (internal::Kind::CONST_RATIONAL, Kind::CONST_RATIONAL),
        (internal::Kind::CONST_INTEGER, Kind::CONST_INTEGER),
        (internal::Kind::LT, Kind::LT),
        (internal::Kind::LEQ, Kind::LEQ),
        (internal::Kind::GT, Kind::GT),
        (internal::Kind::GEQ, Kind::GEQ),
        (internal::Kind::IS_INTEGER, Kind::IS_INTEGER),
        (internal::Kind::TO_INTEGER, Kind::TO_INTEGER),
        (internal::Kind::TO_REAL, Kind::TO_REAL),
        /* BV -------------------------------------------------------------- */
        (internal::Kind::CONST_BITVECTOR, Kind::CONST_BITVECTOR),
        (internal::Kind::BITVECTOR_CONCAT, Kind::BITVECTOR_CONCAT),
        (internal::Kind::BITVECTOR_AND, Kind::BITVECTOR_AND),
        (internal::Kind::BITVECTOR_OR, Kind::BITVECTOR_OR),
        (internal::Kind::BITVECTOR_XOR, Kind::BITVECTOR_XOR),
        (internal::Kind::BITVECTOR_NOT, Kind::BITVECTOR_NOT),
        (internal::Kind::BITVECTOR_NAND, Kind::BITVECTOR_NAND),
        (internal::Kind::BITVECTOR_NOR, Kind::BITVECTOR_NOR),
        (internal::Kind::BITVECTOR_XNOR, Kind::BITVECTOR_XNOR),
        (internal::Kind::BITVECTOR_COMP, Kind::BITVECTOR_COMP),
        (internal::Kind::BITVECTOR_MULT, Kind::BITVECTOR_MULT),
        (internal::Kind::BITVECTOR_ADD, Kind::BITVECTOR_ADD),
        (internal::Kind::BITVECTOR_SUB, Kind::BITVECTOR_SUB),
        (internal::Kind::BITVECTOR_NEG, Kind::BITVECTOR_NEG),
        (internal::Kind::BITVECTOR_UDIV, Kind::BITVECTOR_UDIV),
        (internal::Kind::BITVECTOR_UREM, Kind::BITVECTOR_UREM),
        (internal::Kind::BITVECTOR_SDIV, Kind::BITVECTOR_SDIV),
        (internal::Kind::BITVECTOR_SREM, Kind::BITVECTOR_SREM),
        (internal::Kind::BITVECTOR_SMOD, Kind::BITVECTOR_SMOD),
        (internal::Kind::BITVECTOR_SHL, Kind::BITVECTOR_SHL),
        (internal::Kind::BITVECTOR_LSHR, Kind::BITVECTOR_LSHR),
        (internal::Kind::BITVECTOR_ASHR, Kind::BITVECTOR_ASHR),
        (internal::Kind::BITVECTOR_ULT, Kind::BITVECTOR_ULT),
        (internal::Kind::BITVECTOR_ULE, Kind::BITVECTOR_ULE),
        (internal::Kind::BITVECTOR_UGT, Kind::BITVECTOR_UGT),
        (internal::Kind::BITVECTOR_UGE, Kind::BITVECTOR_UGE),
        (internal::Kind::BITVECTOR_SLT, Kind::BITVECTOR_SLT),
        (internal::Kind::BITVECTOR_SLE, Kind::BITVECTOR_SLE),
        (internal::Kind::BITVECTOR_SGT, Kind::BITVECTOR_SGT),
        (internal::Kind::BITVECTOR_SGE, Kind::BITVECTOR_SGE),
        (internal::Kind::BITVECTOR_ULTBV, Kind::BITVECTOR_ULTBV),
        (internal::Kind::BITVECTOR_SLTBV, Kind::BITVECTOR_SLTBV),
        (internal::Kind::BITVECTOR_NEGO, Kind::BITVECTOR_NEGO),
        (internal::Kind::BITVECTOR_UADDO, Kind::BITVECTOR_UADDO),
        (internal::Kind::BITVECTOR_SADDO, Kind::BITVECTOR_SADDO),
        (internal::Kind::BITVECTOR_UMULO, Kind::BITVECTOR_UMULO),
        (internal::Kind::BITVECTOR_SMULO, Kind::BITVECTOR_SMULO),
        (internal::Kind::BITVECTOR_USUBO, Kind::BITVECTOR_USUBO),
        (internal::Kind::BITVECTOR_SSUBO, Kind::BITVECTOR_SSUBO),
        (internal::Kind::BITVECTOR_SDIVO, Kind::BITVECTOR_SDIVO),
        (internal::Kind::BITVECTOR_ITE, Kind::BITVECTOR_ITE),
        (internal::Kind::BITVECTOR_REDOR, Kind::BITVECTOR_REDOR),
        (internal::Kind::BITVECTOR_REDAND, Kind::BITVECTOR_REDAND),
        (internal::Kind::BITVECTOR_BIT_OP, Kind::BITVECTOR_BIT),
        (
            internal::Kind::BITVECTOR_EXTRACT_OP,
            Kind::BITVECTOR_EXTRACT,
        ),
        (internal::Kind::BITVECTOR_REPEAT_OP, Kind::BITVECTOR_REPEAT),
        (
            internal::Kind::BITVECTOR_ZERO_EXTEND_OP,
            Kind::BITVECTOR_ZERO_EXTEND,
        ),
        (
            internal::Kind::BITVECTOR_SIGN_EXTEND_OP,
            Kind::BITVECTOR_SIGN_EXTEND,
        ),
        (
            internal::Kind::BITVECTOR_ROTATE_LEFT_OP,
            Kind::BITVECTOR_ROTATE_LEFT,
        ),
        (
            internal::Kind::BITVECTOR_ROTATE_RIGHT_OP,
            Kind::BITVECTOR_ROTATE_RIGHT,
        ),
        (internal::Kind::BITVECTOR_EXTRACT, Kind::BITVECTOR_EXTRACT),
        (internal::Kind::BITVECTOR_REPEAT, Kind::BITVECTOR_REPEAT),
        (
            internal::Kind::BITVECTOR_ZERO_EXTEND,
            Kind::BITVECTOR_ZERO_EXTEND,
        ),
        (
            internal::Kind::BITVECTOR_SIGN_EXTEND,
            Kind::BITVECTOR_SIGN_EXTEND,
        ),
        (
            internal::Kind::BITVECTOR_ROTATE_LEFT,
            Kind::BITVECTOR_ROTATE_LEFT,
        ),
        (
            internal::Kind::BITVECTOR_ROTATE_RIGHT,
            Kind::BITVECTOR_ROTATE_RIGHT,
        ),
        (internal::Kind::INT_TO_BITVECTOR_OP, Kind::INT_TO_BITVECTOR),
        (internal::Kind::INT_TO_BITVECTOR, Kind::INT_TO_BITVECTOR),
        // note that BITVECTOR_TO_NAT does not exist internally, only the
        // case for BITVECTOR_UBV_TO_INT is given
        (
            internal::Kind::BITVECTOR_UBV_TO_INT,
            Kind::BITVECTOR_UBV_TO_INT,
        ),
        (
            internal::Kind::BITVECTOR_SBV_TO_INT,
            Kind::BITVECTOR_SBV_TO_INT,
        ),
        (
            internal::Kind::BITVECTOR_FROM_BOOLS,
            Kind::BITVECTOR_FROM_BOOLS,
        ),
        (internal::Kind::BITVECTOR_BIT_OP, Kind::BITVECTOR_BIT),
        (internal::Kind::BITVECTOR_BIT, Kind::BITVECTOR_BIT),
        /* Arrays ---------------------------------------------------------- */
        (internal::Kind::SELECT, Kind::SELECT),
        (internal::Kind::STORE, Kind::STORE),
        (internal::Kind::STORE_ALL, Kind::CONST_ARRAY),
        /* Datatypes ------------------------------------------------------- */
        (internal::Kind::APPLY_SELECTOR, Kind::APPLY_SELECTOR),
        (internal::Kind::APPLY_CONSTRUCTOR, Kind::APPLY_CONSTRUCTOR),
        (internal::Kind::APPLY_TESTER, Kind::APPLY_TESTER),
        (internal::Kind::APPLY_UPDATER, Kind::APPLY_UPDATER),
        (internal::Kind::TUPLE_PROJECT, Kind::TUPLE_PROJECT),
        (internal::Kind::TUPLE_PROJECT_OP, Kind::TUPLE_PROJECT),
        /* Sets ------------------------------------------------------------ */
        (internal::Kind::SET_EMPTY, Kind::SET_EMPTY),
        (internal::Kind::SET_UNION, Kind::SET_UNION),
        (internal::Kind::SET_INTER, Kind::SET_INTER),
        (internal::Kind::SET_MINUS, Kind::SET_MINUS),
        (internal::Kind::SET_SUBSET, Kind::SET_SUBSET),
        (internal::Kind::SET_MEMBER, Kind::SET_MEMBER),
        (internal::Kind::SET_SINGLETON, Kind::SET_SINGLETON),
        (internal::Kind::SET_INSERT, Kind::SET_INSERT),
        (internal::Kind::SET_CHOOSE, Kind::SET_CHOOSE),
        (internal::Kind::SET_IS_EMPTY, Kind::SET_IS_EMPTY),
        (internal::Kind::SET_IS_SINGLETON, Kind::SET_IS_SINGLETON),
        /* Strings --------------------------------------------------------- */
        (internal::Kind::STRING_CONCAT, Kind::STRING_CONCAT),
        (internal::Kind::STRING_IN_REGEXP, Kind::STRING_IN_REGEXP),
        (internal::Kind::STRING_LENGTH, Kind::STRING_LENGTH),
        (internal::Kind::STRING_SUBSTR, Kind::STRING_SUBSTR),
        (internal::Kind::STRING_UPDATE, Kind::STRING_UPDATE),
        (internal::Kind::STRING_CHARAT, Kind::STRING_CHARAT),
        (internal::Kind::STRING_CONTAINS, Kind::STRING_CONTAINS),
        (internal::Kind::STRING_INDEXOF, Kind::STRING_INDEXOF),
        (internal::Kind::STRING_INDEXOF_RE, Kind::STRING_INDEXOF_RE),
        (internal::Kind::STRING_REPLACE, Kind::STRING_REPLACE),
        (internal::Kind::STRING_REPLACE_ALL, Kind::STRING_REPLACE_ALL),
        (internal::Kind::STRING_REPLACE_RE, Kind::STRING_REPLACE_RE),
        (
            internal::Kind::STRING_REPLACE_RE_ALL,
            Kind::STRING_REPLACE_RE_ALL,
        ),
        (internal::Kind::STRING_TO_LOWER, Kind::STRING_TO_LOWER),
        (internal::Kind::STRING_TO_UPPER, Kind::STRING_TO_UPPER),
        (internal::Kind::STRING_REV, Kind::STRING_REV),
        (internal::Kind::STRING_FROM_CODE, Kind::STRING_FROM_CODE),
        (internal::Kind::STRING_TO_CODE, Kind::STRING_TO_CODE),
        (internal::Kind::STRING_LT, Kind::STRING_LT),
        (internal::Kind::STRING_LEQ, Kind::STRING_LEQ),
        (internal::Kind::STRING_PREFIX, Kind::STRING_PREFIX),
        (internal::Kind::STRING_SUFFIX, Kind::STRING_SUFFIX),
        (internal::Kind::STRING_IS_DIGIT, Kind::STRING_IS_DIGIT),
        (internal::Kind::STRING_ITOS, Kind::STRING_FROM_INT),
        (internal::Kind::STRING_STOI, Kind::STRING_TO_INT),
        (internal::Kind::CONST_STRING, Kind::CONST_STRING),
        (internal::Kind::STRING_TO_REGEXP, Kind::STRING_TO_REGEXP),
        (internal::Kind::REGEXP_CONCAT, Kind::REGEXP_CONCAT),
        (internal::Kind::REGEXP_UNION, Kind::REGEXP_UNION),
        (internal::Kind::REGEXP_INTER, Kind::REGEXP_INTER),
        (internal::Kind::REGEXP_DIFF, Kind::REGEXP_DIFF),
        (internal::Kind::REGEXP_STAR, Kind::REGEXP_STAR),
        (internal::Kind::REGEXP_PLUS, Kind::REGEXP_PLUS),
        (internal::Kind::REGEXP_OPT, Kind::REGEXP_OPT),
        (internal::Kind::REGEXP_RANGE, Kind::REGEXP_RANGE),
        (internal::Kind::REGEXP_REPEAT, Kind::REGEXP_REPEAT),
        (internal::Kind::REGEXP_REPEAT_OP, Kind::REGEXP_REPEAT),
        (internal::Kind::REGEXP_LOOP, Kind::REGEXP_LOOP),
        (internal::Kind::REGEXP_LOOP_OP, Kind::REGEXP_LOOP),
        (internal::Kind::REGEXP_NONE, Kind::REGEXP_NONE),
        (internal::Kind::REGEXP_ALL, Kind::REGEXP_ALL),
        (internal::Kind::REGEXP_ALLCHAR, Kind::REGEXP_ALLCHAR),
        (internal::Kind::REGEXP_COMPLEMENT, Kind::REGEXP_COMPLEMENT),
        (internal::Kind::CONST_SEQUENCE, Kind::CONST_SEQUENCE),
        (internal::Kind::SEQ_UNIT, Kind::SEQ_UNIT),
        (internal::Kind::SEQ_NTH, Kind::SEQ_NTH),
        /* Quantifiers ----------------------------------------------------- */
        (internal::Kind::FORALL, Kind::FORALL),
        (internal::Kind::EXISTS, Kind::EXISTS),
        (internal::Kind::BOUND_VAR_LIST, Kind::VARIABLE_LIST),
        (internal::Kind::INST_PATTERN, Kind::INST_PATTERN),
        (internal::Kind::INST_NO_PATTERN, Kind::INST_NO_PATTERN),
        (internal::Kind::INST_POOL, Kind::INST_POOL),
        (internal::Kind::INST_ADD_TO_POOL, Kind::INST_ADD_TO_POOL),
        (internal::Kind::SKOLEM_ADD_TO_POOL, Kind::SKOLEM_ADD_TO_POOL),
        (internal::Kind::INST_ATTRIBUTE, Kind::INST_ATTRIBUTE),
        (internal::Kind::INST_PATTERN_LIST, Kind::INST_PATTERN_LIST),
        /* ----------------------------------------------------------------- */
        (internal::Kind::LAST_KIND, Kind::LAST_KIND),
    ])
});

/// Mapping from internal kind to external (API) sort kind.
static s_sort_kinds_internal: LazyLock<HashMap<internal::Kind, SortKind>> = LazyLock::new(|| {
    HashMap::from([
        (
            internal::Kind::UNDEFINED_KIND,
            SortKind::UNDEFINED_SORT_KIND,
        ),
        (internal::Kind::NULL_EXPR, SortKind::NULL_SORT),
        (internal::Kind::ABSTRACT_TYPE, SortKind::ABSTRACT_SORT),
        (internal::Kind::ARRAY_TYPE, SortKind::ARRAY_SORT),
        (internal::Kind::BITVECTOR_TYPE, SortKind::BITVECTOR_SORT),
        (internal::Kind::DATATYPE_TYPE, SortKind::DATATYPE_SORT),
        (internal::Kind::FUNCTION_TYPE, SortKind::FUNCTION_SORT),
        (internal::Kind::SEQUENCE_TYPE, SortKind::SEQUENCE_SORT),
        (internal::Kind::SET_TYPE, SortKind::SET_SORT),
        (internal::Kind::SORT_TYPE, SortKind::UNINTERPRETED_SORT),
        (internal::Kind::TUPLE_TYPE, SortKind::TUPLE_SORT),
    ])
});

/// Set of kinds for indexed operators
static s_indexed_kinds: LazyLock<HashSet<Kind>> = LazyLock::new(|| {
    HashSet::from([
        Kind::DIVISIBLE,
        Kind::BITVECTOR_REPEAT,
        Kind::BITVECTOR_ZERO_EXTEND,
        Kind::BITVECTOR_SIGN_EXTEND,
        Kind::BITVECTOR_ROTATE_LEFT,
        Kind::BITVECTOR_ROTATE_RIGHT,
        Kind::INT_TO_BITVECTOR,
        Kind::BITVECTOR_BIT,
        Kind::BITVECTOR_EXTRACT,
    ])
});

/// Mapping from external (API) kind to the corresponding internal operator kind.
static s_op_kinds: LazyLock<HashMap<Kind, internal::Kind>> = LazyLock::new(|| {
    HashMap::from([
        (Kind::BITVECTOR_BIT, internal::Kind::BITVECTOR_BIT_OP),
        (
            Kind::BITVECTOR_EXTRACT,
            internal::Kind::BITVECTOR_EXTRACT_OP,
        ),
        (Kind::BITVECTOR_REPEAT, internal::Kind::BITVECTOR_REPEAT_OP),
        (
            Kind::BITVECTOR_ROTATE_LEFT,
            internal::Kind::BITVECTOR_ROTATE_LEFT_OP,
        ),
        (
            Kind::BITVECTOR_ROTATE_RIGHT,
            internal::Kind::BITVECTOR_ROTATE_RIGHT_OP,
        ),
        (
            Kind::BITVECTOR_SIGN_EXTEND,
            internal::Kind::BITVECTOR_SIGN_EXTEND_OP,
        ),
        (
            Kind::BITVECTOR_ZERO_EXTEND,
            internal::Kind::BITVECTOR_ZERO_EXTEND_OP,
        ),
        (Kind::DIVISIBLE, internal::Kind::DIVISIBLE_OP),
        (Kind::INT_TO_BITVECTOR, internal::Kind::INT_TO_BITVECTOR_OP),
        (Kind::REGEXP_REPEAT, internal::Kind::REGEXP_REPEAT_OP),
        (Kind::REGEXP_LOOP, internal::Kind::REGEXP_LOOP_OP),
        (Kind::TUPLE_PROJECT, internal::Kind::TUPLE_PROJECT_OP),
    ])
});

/* -------------------------------------------------------------------------- */
/* Helpers                                                                    */
/* -------------------------------------------------------------------------- */

/// Convert a internal::Kind (internal) to a cvc5::Kind (external).
fn intToExtKind(k: internal::Kind) -> Kind {
    match s_kinds_internal.get(&k) {
        None => Kind::INTERNAL_KIND,
        Some(e) => *e,
    }
}

/// Convert a internal::Kind (internal) to a cvc5::Kind (external).
fn intToExtSortKind(k: internal::Kind) -> SortKind {
    match s_sort_kinds_internal.get(&k) {
        None => SortKind::INTERNAL_SORT_KIND,
        Some(e) => *e,
    }
}

/// Convert a cvc5::Kind (external) to a internal::Kind (internal).
fn extToIntKind(k: Kind) -> internal::Kind {
    match s_kinds.get(&k) {
        None => internal::Kind::UNDEFINED_KIND,
        Some(e) => e.0,
    }
}

/// Convert a cvc5::SortKind (external) to a internal::Kind (internal).
#[allow(dead_code)]
fn extToIntSortKind(k: SortKind) -> internal::Kind {
    match s_sort_kinds.get(&k) {
        None => internal::Kind::UNDEFINED_KIND,
        Some(e) => e.0,
    }
}

/// Return true if given kind is a defined external kind.
pub fn isDefinedKind(k: Kind) -> bool {
    k > Kind::UNDEFINED_KIND && k < Kind::LAST_KIND
}

/// Return true if the internal kind is one where the API term structure
/// differs from internal structure. This happens for APPLY_* kinds.
/// The API takes a "higher-order" perspective and treats functions as well
/// as datatype constructors/selectors/testers as terms
/// but interally they are not
fn isApplyKind(k: internal::Kind) -> bool {
    k == internal::Kind::APPLY_UF
        || k == internal::Kind::APPLY_CONSTRUCTOR
        || k == internal::Kind::APPLY_SELECTOR
        || k == internal::Kind::APPLY_TESTER
        || k == internal::Kind::APPLY_UPDATER
}

/// Return true if given kind is a defined internal kind.
///
/// eikon: compiled in every build, as `Assert!` type-checks its condition.
fn isDefinedIntKind(k: internal::Kind) -> bool {
    k != internal::Kind::UNDEFINED_KIND && k != internal::Kind::LAST_KIND
}

/// Return the minimum arity of given kind.
fn minArity(k: Kind) -> u32 {
    Assert!(isDefinedKind(k));
    Assert!(isDefinedIntKind(extToIntKind(k)));
    let mut min = internal::expr::metakind::metakind::getMinArityForKind(extToIntKind(k));

    // At the API level, we treat functions/constructors/selectors/testers as
    // normal terms instead of making them part of the operator
    if isApplyKind(extToIntKind(k)) {
        min += 1;
    }
    min
}

/// Return the maximum arity of given kind.
fn maxArity(k: Kind) -> u32 {
    Assert!(isDefinedKind(k));
    Assert!(isDefinedIntKind(extToIntKind(k)));
    let mut max = internal::expr::metakind::metakind::getMaxArityForKind(extToIntKind(k));

    // At the API level, we treat functions/constructors/selectors/testers as
    // normal terms instead of making them part of the operator
    if isApplyKind(extToIntKind(k)) && max != u32::MAX
    // be careful not to overflow
    {
        max += 1;
    }
    max
}

impl fmt::Display for Kind {
    /// `std::ostream& operator<<(std::ostream& out, Kind k)`, which writes
    /// `std::to_string(k)`:
    ///
    /// Get the string representation of a given kind.
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match s_kinds.get(self) {
            None => out.write_str("UNDEFINED_KIND"),
            Some(e) => out.write_str(e.1),
        }
    }
}

impl fmt::Display for SortKind {
    /// `std::ostream& operator<<(std::ostream& out, SortKind k)`, which
    /// writes `std::to_string(k)`:
    ///
    /// Get the string representation of a given kind.
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match s_sort_kinds.get(self) {
            None => out.write_str("UNDEFINED_SORT_KIND"),
            Some(e) => out.write_str(e.1),
        }
    }
}

internal::histogram_integral!(Kind);

/* -------------------------------------------------------------------------- */
/* Result                                                                     */
/* -------------------------------------------------------------------------- */

impl Result {
    pub(crate) fn new(r: &internal::util::result::Result) -> Result {
        Result {
            d_result: Rc::new(r.clone()),
        }
    }

    /// Return true if Result is empty, i.e., a nullary Result, and not an
    /// actual result returned from a checkSat() (and friends) query.
    pub fn isNull(&self) -> bool {
        self.d_result.getStatus() == internal::util::result::Status::NONE
    }

    /// Return true if query was a satisfiable checkSat() or
    /// checkSatAssuming() query.
    pub fn isSat(&self) -> bool {
        self.d_result.getStatus() == internal::util::result::Status::SAT
    }

    /// Return true if query was an unsatisfiable checkSat() or
    /// checkSatAssuming() query.
    pub fn isUnsat(&self) -> bool {
        self.d_result.getStatus() == internal::util::result::Status::UNSAT
    }

    /// Return true if query was a checkSat() or checkSatAssuming() query and
    /// cvc5 was not able to determine (un)satisfiability.
    pub fn isUnknown(&self) -> bool {
        self.d_result.getStatus() == internal::util::result::Status::UNKNOWN
    }

    /// Get the explanation for an unknown result.
    pub fn getUnknownExplanation(&self) -> internal::UnknownExplanation {
        self.d_result.getUnknownExplanation()
    }

    /// Get the string representation of this result.
    pub fn toString(&self) -> String {
        self.d_result.toString()
    }
}

impl Default for Result {
    /// Constructor.
    fn default() -> Result {
        Result {
            d_result: Rc::new(internal::util::result::Result::default()),
        }
    }
}

impl PartialEq for Result {
    /// Operator overloading for equality of two results.
    fn eq(&self, r: &Result) -> bool {
        *self.d_result == *r.d_result
    }
}

impl fmt::Display for Result {
    /// Output operator.
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        out.write_str(&self.toString())
    }
}

impl ResultHashFunction {
    /// Hashes a Result to a size_t.
    ///
    /// eikon: cvc5 hashes the string with `std::hash<std::string>`; eikon
    /// hashes it with Rust's default hasher, as nothing depends on the value.
    pub fn hash(result: &Result) -> usize {
        let mut h = std::collections::hash_map::DefaultHasher::new();
        result.toString().hash(&mut h);
        h.finish() as usize
    }
}

/* -------------------------------------------------------------------------- */
/* SynthResult */
/* -------------------------------------------------------------------------- */

impl SynthResult {
    pub(crate) fn new(r: &internal::util::synth_result::SynthResult) -> SynthResult {
        SynthResult {
            d_result: Rc::new(r.clone()),
        }
    }

    /// Return true if SynthResult is empty, i.e., a nullary SynthResult, and
    /// not an actual result returned from a synthesis query.
    pub fn isNull(&self) -> bool {
        self.d_result.getStatus() == internal::util::synth_result::SynthResultStatus::NONE
    }

    /// Return true if the synthesis query has a solution.
    pub fn hasSolution(&self) -> bool {
        self.d_result.getStatus() == internal::util::synth_result::SynthResultStatus::SOLUTION
    }

    /// Return true if the synthesis query has no solution. In this case, it
    /// was determined that there was no solution.
    pub fn hasNoSolution(&self) -> bool {
        self.d_result.getStatus() == internal::util::synth_result::SynthResultStatus::NO_SOLUTION
    }

    /// Return true if the result of the synthesis query could not be
    /// determined.
    pub fn isUnknown(&self) -> bool {
        self.d_result.getStatus() == internal::util::synth_result::SynthResultStatus::UNKNOWN
    }

    /// Get the string representation of this result.
    pub fn toString(&self) -> String {
        self.d_result.toString()
    }
}

impl Default for SynthResult {
    /// Constructor.
    fn default() -> SynthResult {
        SynthResult {
            d_result: Rc::new(internal::util::synth_result::SynthResult::default()),
        }
    }
}

impl PartialEq for SynthResult {
    /// Operator overloading for equality of two synthesis results.
    fn eq(&self, r: &SynthResult) -> bool {
        *self.d_result == *r.d_result
    }
}

impl fmt::Display for SynthResult {
    /// Output operator.
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        out.write_str(&self.toString())
    }
}

impl SynthResultHashFunction {
    /// Hashes a SynthResult to a size_t (eikon: as `ResultHashFunction`).
    pub fn hash(result: &SynthResult) -> usize {
        let mut h = std::collections::hash_map::DefaultHasher::new();
        result.toString().hash(&mut h);
        h.finish() as usize
    }
}

/* -------------------------------------------------------------------------- */
/* Sort                                                                       */
/* -------------------------------------------------------------------------- */

impl Sort {
    /// Constructor.
    pub(crate) fn new(nm: NodeManagerSharedPtr, t: &internal::TypeNode) -> Sort {
        Sort {
            d_nm: nm,
            d_type: Rc::new(t.clone()),
        }
    }

    /// Helper to convert a vector of Sorts to internal TypeNodes.
    /// eikon: `pub` for its friend `parser::Cmd`, in another package
    /// (docs/porting.md, "The API's objects").
    #[doc(hidden)]
    pub fn sortVectorToTypeNodes(sorts: &[Sort]) -> Vec<internal::TypeNode> {
        let mut typeNodes = Vec::new();
        for sort in sorts {
            typeNodes.push(sort.getTypeNode().clone());
        }
        typeNodes
    }

    /// Helper to convert a vector of internal TypeNodes to Sorts.
    pub(crate) fn typeNodeVectorToSorts(
        nm: &NodeManagerSharedPtr,
        types: &[internal::TypeNode],
    ) -> Vec<Sort> {
        let mut sorts = Vec::new();
        for t in types {
            sorts.push(Sort::new(nm.clone(), t));
        }
        sorts
    }

    /// Get the kind of this sort.
    pub fn getKind(&self) -> SortKind {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            let tk = self.d_type.getKind();
            // Base types are type constants, which have to be special cased to return
            // the appropriate kind.
            if tk == internal::Kind::TYPE_CONSTANT {
                return match *self.d_type.getConst::<internal::TypeConstant>() {
                    internal::TypeConstant::BOOLEAN_TYPE => SortKind::BOOLEAN_SORT,
                    internal::TypeConstant::REAL_TYPE => SortKind::REAL_SORT,
                    internal::TypeConstant::INTEGER_TYPE => SortKind::INTEGER_SORT,
                    internal::TypeConstant::STRING_TYPE => SortKind::STRING_SORT,
                    internal::TypeConstant::REGEXP_TYPE => SortKind::REGLAN_SORT,
                    _ => SortKind::INTERNAL_SORT_KIND,
                };
            }
            // otherwise we rely on the mapping
            intToExtSortKind(tk)
        })
    }

    /// Determine if this sort has a symbol (a name).
    pub fn hasSymbol(&self) -> bool {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            self.d_type.hasName()
        })
    }

    /// Get the symbol of this Sort.
    pub fn getSymbol(&self) -> String {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            CVC5_API_CHECK!(
                self.d_type.hasName(),
                "invalid call to '",
                internal::function_name!(),
                "', expected the sort to have a symbol."
            );
            self.d_type.getName()
        })
    }

    /// Determine if this is the null sort (Sort::Sort()).
    pub fn isNull(&self) -> bool {
        CVC5_API_TRY_CATCH!({ self.isNullHelper() })
    }

    /// Determine if this is the Boolean sort (SMT-LIB: `Bool`).
    pub fn isBoolean(&self) -> bool {
        CVC5_API_TRY_CATCH!({ self.d_type.isBoolean() })
    }

    /// Determine if this is the integer sort (SMT-LIB: `Int`).
    pub fn isInteger(&self) -> bool {
        CVC5_API_TRY_CATCH!({ self.d_type.isInteger() })
    }

    /// Determine if this is the real sort (SMT-LIB: `Real`).
    pub fn isReal(&self) -> bool {
        CVC5_API_TRY_CATCH!({
            // notice that we do not expose internal subtyping to the user
            self.d_type.isReal() && !self.d_type.isInteger()
        })
    }

    /// Determine if this is the string sort (SMT-LIB: `String`).
    pub fn isString(&self) -> bool {
        CVC5_API_TRY_CATCH!({ self.d_type.isString() })
    }

    /// Determine if this is the regular expression sort (SMT-LIB: `RegLan`).
    pub fn isRegExp(&self) -> bool {
        CVC5_API_TRY_CATCH!({ self.d_type.isRegExp() })
    }

    /// Determine if this is a bit-vector sort (SMT-LIB: `(_ BitVec i)`).
    pub fn isBitVector(&self) -> bool {
        CVC5_API_TRY_CATCH!({ self.d_type.isBitVector() })
    }

    /// Determine if this is a datatype sort.
    pub fn isDatatype(&self) -> bool {
        CVC5_API_TRY_CATCH!({ self.d_type.isDatatype() })
    }

    /// Determine if this is a datatype constructor sort.
    pub fn isDatatypeConstructor(&self) -> bool {
        CVC5_API_TRY_CATCH!({ self.d_type.isDatatypeConstructor() })
    }

    /// Determine if this is a datatype selector sort.
    pub fn isDatatypeSelector(&self) -> bool {
        CVC5_API_TRY_CATCH!({ self.d_type.isDatatypeSelector() })
    }

    /// Determine if this is a datatype tester sort.
    pub fn isDatatypeTester(&self) -> bool {
        CVC5_API_TRY_CATCH!({ self.d_type.isDatatypeTester() })
    }

    /// Determine if this is a datatype updater sort.
    pub fn isDatatypeUpdater(&self) -> bool {
        CVC5_API_TRY_CATCH!({ self.d_type.isDatatypeUpdater() })
    }

    /// Determine if this is a function sort.
    pub fn isFunction(&self) -> bool {
        CVC5_API_TRY_CATCH!({ self.d_type.isFunction() })
    }

    /// Determine if this is a predicate sort.
    pub fn isPredicate(&self) -> bool {
        CVC5_API_TRY_CATCH!({ self.d_type.isPredicate() })
    }

    /// Determine if this is a tuple sort.
    pub fn isTuple(&self) -> bool {
        CVC5_API_TRY_CATCH!({ self.d_type.isTuple() })
    }

    /// Determine if this is a record sort.
    pub fn isRecord(&self) -> bool {
        CVC5_API_TRY_CATCH!({ self.d_type.isRecord() })
    }

    /// Determine if this is an array sort.
    pub fn isArray(&self) -> bool {
        CVC5_API_TRY_CATCH!({ self.d_type.isArray() })
    }

    /// Determine if this is a Set sort.
    pub fn isSet(&self) -> bool {
        CVC5_API_TRY_CATCH!({ self.d_type.isSet() })
    }

    /// Determine if this is a Sequence sort.
    pub fn isSequence(&self) -> bool {
        CVC5_API_TRY_CATCH!({ self.d_type.isSequence() })
    }

    /// Determine if this is an abstract sort.
    pub fn isAbstract(&self) -> bool {
        CVC5_API_TRY_CATCH!({ self.d_type.isAbstract() })
    }

    /// Determine if this is an uninterpreted sort.
    pub fn isUninterpretedSort(&self) -> bool {
        CVC5_API_TRY_CATCH!({ self.d_type.isUninterpretedSort() })
    }

    /// Determine if this is an uninterpreted sort constructor.
    pub fn isUninterpretedSortConstructor(&self) -> bool {
        CVC5_API_TRY_CATCH!({ self.d_type.isUninterpretedSortConstructor() })
    }

    /// Get the associated uninterpreted sort constructor of an instantiated
    /// uninterpreted sort.
    pub fn getUninterpretedSortConstructor(&self) -> Sort {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            CVC5_API_CHECK!(
                self.d_type.isInstantiatedUninterpretedSort(),
                "expected instantiated uninterpreted sort."
            );
            Sort::new(
                self.d_nm.clone(),
                &self.d_type.getUninterpretedSortConstructor(),
            )
        })
    }

    /// Get the underlying datatype of a datatype sort.
    pub fn getDatatype(&self) -> Datatype {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            CVC5_API_CHECK!(self.d_type.isDatatype(), "expected datatype sort.");
            Datatype::new(self.d_nm.clone(), &self.d_type.getDType())
        })
    }

    /// Determine if this is an instantiated (parametric datatype or
    /// uninterpreted sort constructor) sort.
    pub fn isInstantiated(&self) -> bool {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            self.d_type.isInstantiated()
        })
    }

    /// Instantiate a parameterized datatype sort or uninterpreted sort
    /// constructor sort.
    pub fn instantiate(&self, params: &[Sort]) -> Sort {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            CVC5_API_CHECK_DOMAIN_SORTS!(self, params);
            CVC5_API_CHECK!(
                self.d_type.isParametricDatatype() || self.d_type.isUninterpretedSortConstructor(),
                "expected parametric datatype or sort constructor sort."
            );
            CVC5_API_CHECK!(
                !self.d_type.isParametricDatatype()
                    || self.d_type.getNumChildren() == params.len() + 1,
                "arity mismatch for instantiated parametric datatype"
            );
            CVC5_API_CHECK!(
                !self.d_type.isUninterpretedSortConstructor()
                    || self.d_type.getUninterpretedSortConstructorArity() == params.len() as u64,
                "arity mismatch for instantiated sort constructor"
            );
            let tparams = Sort::sortVectorToTypeNodes(params);
            Sort::new(self.d_nm.clone(), &self.d_type.instantiate(&tparams))
        })
    }

    /// Get the sorts used to instantiate the sort parameters of a parametric
    /// sort (parametric datatype or uninterpreted sort constructor sort).
    pub fn getInstantiatedParameters(&self) -> Vec<Sort> {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            CVC5_API_CHECK!(
                self.d_type.isInstantiated(),
                "expected instantiated parametric sort"
            );
            Sort::typeNodeVectorToSorts(&self.d_nm, &self.d_type.getInstantiatedParamTypes())
        })
    }

    /// Substitution of Sorts.
    pub fn substitute(&self, sort: &Sort, replacement: &Sort) -> Sort {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            CVC5_API_CHECK_SORT!(self, sort);
            CVC5_API_CHECK_SORT!(self, replacement);
            Sort::new(
                self.d_nm.clone(),
                &self
                    .d_type
                    .substitute(sort.getTypeNode(), replacement.getTypeNode(), None),
            )
        })
    }

    /// Simultaneous substitution of Sorts.
    pub fn substitute_vec(&self, sorts: &[Sort], replacements: &[Sort]) -> Sort {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            CVC5_API_CHECK_SORTS!(self, sorts);
            CVC5_API_CHECK_SORTS!(self, replacements);
            let tSorts = Sort::sortVectorToTypeNodes(sorts);
            let tReplacements = Sort::sortVectorToTypeNodes(replacements);
            Sort::new(
                self.d_nm.clone(),
                &self.d_type.substitute_iter(&tSorts, &tReplacements, None),
            )
        })
    }

    /// Output a string representation of this sort to a given stream.
    ///
    /// eikon: `toStream` is not defined in cvc5.cpp at the pin; `operator<<`
    /// is `Display`.
    /// Get the string representation of this sort.
    pub fn toString(&self) -> String {
        CVC5_API_TRY_CATCH!({ self.d_type.toString() })
    }

    /// eikon: `pub` for its friend `parser::Cmd`, in another package
    /// (docs/porting.md, "The API's objects").
    #[doc(hidden)]
    pub fn getTypeNode(&self) -> &internal::TypeNode {
        &self.d_type
    }

    /* Constructor sort ------------------------------------------------------- */

    /// Get the arity of a datatype constructor sort.
    pub fn getDatatypeConstructorArity(&self) -> usize {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            CVC5_API_CHECK!(
                self.d_type.isDatatypeConstructor(),
                "not a constructor sort: ",
                self
            );
            self.d_type.getNumChildren() - 1
        })
    }

    /// Get the domain sorts of a datatype constructor sort.
    pub fn getDatatypeConstructorDomainSorts(&self) -> Vec<Sort> {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            CVC5_API_CHECK!(
                self.d_type.isDatatypeConstructor(),
                "not a constructor sort: ",
                self
            );
            Sort::typeNodeVectorToSorts(&self.d_nm, &self.d_type.getArgTypes())
        })
    }

    /// Get the codomain sort of a datatype constructor sort.
    pub fn getDatatypeConstructorCodomainSort(&self) -> Sort {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            CVC5_API_CHECK!(
                self.d_type.isDatatypeConstructor(),
                "not a constructor sort: ",
                self
            );
            Sort::new(
                self.d_nm.clone(),
                &self.d_type.getDatatypeConstructorRangeType(),
            )
        })
    }

    /* Selector sort ------------------------------------------------------- */

    /// Get the domain sort of a datatype selector sort.
    pub fn getDatatypeSelectorDomainSort(&self) -> Sort {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            CVC5_API_CHECK!(
                self.d_type.isDatatypeSelector(),
                "not a selector sort: ",
                self
            );
            Sort::new(
                self.d_nm.clone(),
                &self.d_type.getDatatypeSelectorDomainType(),
            )
        })
    }

    /// Get the codomain sort of a datatype selector sort.
    pub fn getDatatypeSelectorCodomainSort(&self) -> Sort {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            CVC5_API_CHECK!(
                self.d_type.isDatatypeSelector(),
                "not a selector sort: ",
                self
            );
            Sort::new(
                self.d_nm.clone(),
                &self.d_type.getDatatypeSelectorRangeType(),
            )
        })
    }

    /* Tester sort ------------------------------------------------------- */

    /// Get the domain sort of a datatype tester sort.
    pub fn getDatatypeTesterDomainSort(&self) -> Sort {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            CVC5_API_CHECK!(self.d_type.isDatatypeTester(), "not a tester sort: ", self);
            Sort::new(
                self.d_nm.clone(),
                &self.d_type.getDatatypeTesterDomainType(),
            )
        })
    }

    /// Get the codomain sort of a datatype tester sort, which is the Boolean
    /// sort.
    pub fn getDatatypeTesterCodomainSort(&self) -> Sort {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            CVC5_API_CHECK!(self.d_type.isDatatypeTester(), "not a tester sort: ", self);
            Sort::new(
                self.d_nm.clone(),
                &self.d_nm.as_ref().unwrap().booleanType(),
            )
        })
    }

    /* Function sort ------------------------------------------------------- */

    /// Get the arity of a function sort.
    pub fn getFunctionArity(&self) -> usize {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            CVC5_API_CHECK!(self.isFunction(), "not a function sort: ", self);
            self.d_type.getNumChildren() - 1
        })
    }

    /// Get the domain sorts of a function sort.
    pub fn getFunctionDomainSorts(&self) -> Vec<Sort> {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            CVC5_API_CHECK!(self.isFunction(), "not a function sort: ", self);
            Sort::typeNodeVectorToSorts(&self.d_nm, &self.d_type.getArgTypes())
        })
    }

    /// Get the codomain sort of a function sort.
    pub fn getFunctionCodomainSort(&self) -> Sort {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            CVC5_API_CHECK!(self.isFunction(), "not a function sort", self);
            Sort::new(self.d_nm.clone(), &self.d_type.getRangeType())
        })
    }

    /* Array sort ---------------------------------------------------------- */

    /// Get the array index sort of an array sort.
    pub fn getArrayIndexSort(&self) -> Sort {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            CVC5_API_CHECK!(self.isArray(), "not an array sort.");
            Sort::new(self.d_nm.clone(), &self.d_type.getArrayIndexType())
        })
    }

    /// Get the array element sort of an array sort.
    pub fn getArrayElementSort(&self) -> Sort {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            CVC5_API_CHECK!(self.isArray(), "not an array sort.");
            Sort::new(self.d_nm.clone(), &self.d_type.getArrayConstituentType())
        })
    }

    /* Set sort ------------------------------------------------------------ */

    /// Get the element sort of a set sort.
    pub fn getSetElementSort(&self) -> Sort {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            CVC5_API_CHECK!(self.isSet(), "not a set sort.");
            Sort::new(self.d_nm.clone(), &self.d_type.getSetElementType())
        })
    }

    /* Sequence sort ------------------------------------------------------- */

    /// Get the element sort of a sequence sort.
    pub fn getSequenceElementSort(&self) -> Sort {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            CVC5_API_CHECK!(self.isSequence(), "not a sequence sort.");
            Sort::new(self.d_nm.clone(), &self.d_type.getSequenceElementType())
        })
    }

    /* Abstract sort ------------------------------------------------------- */

    /// Get the sort kind of an abstract sort, which denotes the sort kinds
    /// that the abstract sort denotes.
    pub fn getAbstractedKind(&self) -> SortKind {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            CVC5_API_CHECK!(self.isAbstract(), "not an abstract sort.");
            intToExtSortKind(self.d_type.getAbstractedKind())
        })
    }

    /* Sort constructor sort ----------------------------------------------- */

    /// Get the arity of an uninterpreted sort constructor sort.
    pub fn getUninterpretedSortConstructorArity(&self) -> usize {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            CVC5_API_CHECK!(
                self.d_type.isUninterpretedSortConstructor(),
                "not a sort constructor sort."
            );
            self.d_type.getUninterpretedSortConstructorArity() as usize
        })
    }

    /* Bit-vector sort ----------------------------------------------------- */

    /// Get the bit-width of the bit-vector sort.
    pub fn getBitVectorSize(&self) -> u32 {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            CVC5_API_CHECK!(self.isBitVector(), "not a bit-vector sort.");
            self.d_type.getBitVectorSize()
        })
    }

    /* Datatype sort ------------------------------------------------------- */

    /// Get the arity of a datatype sort, which is the number of type
    /// parameters if the datatype is parametric, or 0 otherwise.
    pub fn getDatatypeArity(&self) -> usize {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            CVC5_API_CHECK!(self.d_type.isDatatype(), "not a datatype sort.");
            if self.d_type.isParametricDatatype() {
                self.d_type.getNumChildren() - 1
            } else {
                0
            }
        })
    }

    /* Tuple sort ---------------------------------------------------------- */

    /// Get the length of a tuple sort.
    pub fn getTupleLength(&self) -> usize {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            CVC5_API_CHECK!(self.isTuple(), "not a tuple sort.");
            self.d_type.getTupleLength()
        })
    }

    /// Get the element sorts of a tuple sort.
    pub fn getTupleSorts(&self) -> Vec<Sort> {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            CVC5_API_CHECK!(self.d_type.isTuple(), "not a tuple sort.");
            Sort::typeNodeVectorToSorts(&self.d_nm, &self.d_type.getTupleTypes())
        })
    }

    /* Helpers                                                                    */
    /* -------------------------------------------------------------------------- */

    /* Split out to avoid nested API calls (problematic with API tracing).        */
    /* .......................................................................... */

    /// Helper for isNull checks. This prevents calling an API function with
    /// CVC5_API_CHECK_NOT_NULL
    pub(crate) fn isNullHelper(&self) -> bool {
        self.d_type.isNull()
    }
}

impl Default for Sort {
    /// Constructor.
    fn default() -> Sort {
        Sort {
            d_nm: None,
            d_type: Rc::new(internal::TypeNode::null()),
        }
    }
}

impl Drop for Sort {
    /// Destructor.
    fn drop(&mut self) {
        Assert!(self.isNull() || self.d_nm.is_some());
        self.d_type = Rc::new(internal::TypeNode::null());
    }
}

impl PartialEq for Sort {
    /// Comparison for structural equality.
    fn eq(&self, s: &Sort) -> bool {
        *self.d_type == *s.d_type
    }
}

impl Eq for Sort {}

impl PartialOrd for Sort {
    fn partial_cmp(&self, s: &Sort) -> Option<std::cmp::Ordering> {
        Some(self.cmp(s))
    }
}

impl Ord for Sort {
    /// Comparison for ordering on sorts (`operator<` and the others).
    fn cmp(&self, s: &Sort) -> std::cmp::Ordering {
        (*self.d_type).cmp(&*s.d_type)
    }
}

impl fmt::Display for Sort {
    /// Serialize a sort to given stream.
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        out.write_str(&self.toString())
    }
}

impl fmt::Debug for Sort {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&*self.d_type, out)
    }
}

/* -------------------------------------------------------------------------- */
/* Op                                                                     */
/* -------------------------------------------------------------------------- */

impl Op {
    /// Constructor for a single kind (non-indexed operator).
    pub(crate) fn new(nm: NodeManagerSharedPtr, k: Kind) -> Op {
        Op {
            d_nm: nm,
            d_kind: k,
            d_node: Rc::new(internal::Node::null()),
        }
    }

    /// Constructor.
    pub(crate) fn new_node(nm: NodeManagerSharedPtr, k: Kind, n: &internal::Node) -> Op {
        Op {
            d_nm: nm,
            d_kind: k,
            d_node: Rc::new(n.clone()),
        }
    }

    /// Get the kind of this operator.
    pub fn getKind(&self) -> Kind {
        CVC5_API_CHECK!(self.d_kind != Kind::NULL_TERM, "expected a non-null Kind");
        self.d_kind
    }

    /// Determine if this operator is nullary.
    pub fn isNull(&self) -> bool {
        CVC5_API_TRY_CATCH!({ self.isNullHelper() })
    }

    /// Determine if this operator is indexed.
    pub fn isIndexed(&self) -> bool {
        CVC5_API_TRY_CATCH!({ self.isIndexedHelper() })
    }

    /// Get the number of indices of this operator.
    pub fn getNumIndices(&self) -> usize {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            self.getNumIndicesHelper()
        })
    }

    /// Helper for getNumIndices
    pub(crate) fn getNumIndicesHelper(&self) -> usize {
        if !self.isIndexedHelper() {
            return 0;
        }

        let k = intToExtKind(self.d_node.getKind());
        let mut size = 0;
        match k {
            Kind::DIVISIBLE => size = 1,
            Kind::BITVECTOR_REPEAT => size = 1,
            Kind::BITVECTOR_ZERO_EXTEND => size = 1,
            Kind::BITVECTOR_SIGN_EXTEND => size = 1,
            Kind::BITVECTOR_ROTATE_LEFT => size = 1,
            Kind::BITVECTOR_ROTATE_RIGHT => size = 1,
            Kind::BITVECTOR_BIT => size = 1,
            Kind::INT_TO_BITVECTOR => size = 1,
            Kind::REGEXP_REPEAT => size = 1,
            Kind::BITVECTOR_EXTRACT => size = 2,
            Kind::REGEXP_LOOP => size = 2,
            Kind::TUPLE_PROJECT => {
                size = self
                    .d_node
                    .getConst::<internal::ProjectOp>()
                    .getIndices()
                    .len();
            }
            _ => CVC5_API_CHECK!(false, "Unhandled kind ", k),
        }
        size
    }

    /// Get the index at position `i` of an indexed operator.
    pub fn index(&self, i: usize) -> Term {
        self.getIndexHelper(i)
    }

    /// Helper for operator[](size_t index).
    pub(crate) fn getIndexHelper(&self, index: usize) -> Term {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            CVC5_API_CHECK!(
                !self.d_node.isNull(),
                "expected a non-null internal expression. This Op is not indexed."
            );
            CVC5_API_CHECK!(index < self.getNumIndicesHelper(), "index out of bound");
            let k = intToExtKind(self.d_node.getKind());
            let mut t = Term::default();
            let nm = &self.d_nm;
            match k {
                Kind::DIVISIBLE => {
                    t = TermManager::mkRationalValHelper(
                        nm,
                        &internal::Rational::from(&self.d_node.getConst::<internal::Divisible>().k),
                        true,
                    );
                }
                Kind::BITVECTOR_REPEAT => {
                    t = TermManager::mkRationalValHelper(
                        nm,
                        &internal::Rational::from(
                            self.d_node
                                .getConst::<internal::BitVectorRepeat>()
                                .d_repeatAmount,
                        ),
                        true,
                    );
                }
                Kind::BITVECTOR_ZERO_EXTEND => {
                    t = TermManager::mkRationalValHelper(
                        nm,
                        &internal::Rational::from(
                            self.d_node
                                .getConst::<internal::BitVectorZeroExtend>()
                                .d_zeroExtendAmount,
                        ),
                        true,
                    );
                }
                Kind::BITVECTOR_SIGN_EXTEND => {
                    t = TermManager::mkRationalValHelper(
                        nm,
                        &internal::Rational::from(
                            self.d_node
                                .getConst::<internal::BitVectorSignExtend>()
                                .d_signExtendAmount,
                        ),
                        true,
                    );
                }
                Kind::BITVECTOR_ROTATE_LEFT => {
                    t = TermManager::mkRationalValHelper(
                        nm,
                        &internal::Rational::from(
                            self.d_node
                                .getConst::<internal::BitVectorRotateLeft>()
                                .d_rotateLeftAmount,
                        ),
                        true,
                    );
                }
                Kind::BITVECTOR_ROTATE_RIGHT => {
                    t = TermManager::mkRationalValHelper(
                        nm,
                        &internal::Rational::from(
                            self.d_node
                                .getConst::<internal::BitVectorRotateRight>()
                                .d_rotateRightAmount,
                        ),
                        true,
                    );
                }
                Kind::INT_TO_BITVECTOR => {
                    t = TermManager::mkRationalValHelper(
                        nm,
                        &internal::Rational::from(
                            self.d_node.getConst::<internal::IntToBitVector>().d_size,
                        ),
                        true,
                    );
                }
                Kind::BITVECTOR_BIT => {
                    t = TermManager::mkRationalValHelper(
                        nm,
                        &internal::Rational::from(
                            self.d_node.getConst::<internal::BitVectorBit>().d_bitIndex,
                        ),
                        true,
                    );
                }
                Kind::REGEXP_REPEAT => {
                    t = TermManager::mkRationalValHelper(
                        nm,
                        &internal::Rational::from(
                            self.d_node
                                .getConst::<internal::RegExpRepeat>()
                                .d_repeatAmount,
                        ),
                        true,
                    );
                }
                Kind::BITVECTOR_EXTRACT => {
                    let ext = *self.d_node.getConst::<internal::BitVectorExtract>();
                    t = if index == 0 {
                        TermManager::mkRationalValHelper(
                            nm,
                            &internal::Rational::from(ext.d_high),
                            true,
                        )
                    } else {
                        TermManager::mkRationalValHelper(
                            nm,
                            &internal::Rational::from(ext.d_low),
                            true,
                        )
                    };
                }
                Kind::REGEXP_LOOP => {
                    let ext = *self.d_node.getConst::<internal::RegExpLoop>();
                    t = if index == 0 {
                        TermManager::mkRationalValHelper(
                            nm,
                            &internal::Rational::from(ext.d_loopMinOcc),
                            true,
                        )
                    } else {
                        TermManager::mkRationalValHelper(
                            nm,
                            &internal::Rational::from(ext.d_loopMaxOcc),
                            true,
                        )
                    };
                }
                Kind::TUPLE_PROJECT => {
                    let projectionIndices = self
                        .d_node
                        .getConst::<internal::ProjectOp>()
                        .getIndices()
                        .clone();
                    t = TermManager::mkRationalValHelper(
                        nm,
                        &internal::Rational::from(projectionIndices[index]),
                        true,
                    );
                }
                _ => {
                    CVC5_API_CHECK!(false, "Unhandled kind ", k);
                }
            }
            t
        })
    }

    /// Get the string representation of this operator.
    pub fn toString(&self) -> String {
        CVC5_API_TRY_CATCH!({
            if self.d_node.isNull() {
                self.d_kind.to_string()
            } else {
                CVC5_API_CHECK!(
                    !self.d_node.isNull(),
                    "expected a non-null internal expression"
                );
                Assert!(self.isNull() || self.d_nm.is_some());
                self.d_node.toString()
            }
        })
    }

    /* Helpers                                                                    */
    /* -------------------------------------------------------------------------- */

    /* Split out to avoid nested API calls (problematic with API tracing).        */
    /* .......................................................................... */

    /// Helper for isNull checks. This prevents calling an API function with
    /// CVC5_API_CHECK_NOT_NULL
    pub(crate) fn isNullHelper(&self) -> bool {
        self.d_node.isNull() && (self.d_kind == Kind::NULL_TERM)
    }

    /// Note: An indexed operator has a non-null internal node (`d_node`).
    ///
    /// Note: We use a helper method to avoid having API functions call other
    ///       API functions (we need to call this internally).
    pub(crate) fn isIndexedHelper(&self) -> bool {
        !self.d_node.isNull()
    }
}

impl Default for Op {
    /// Constructor.
    fn default() -> Op {
        Op {
            d_nm: None,
            d_kind: Kind::NULL_TERM,
            d_node: Rc::new(internal::Node::null()),
        }
    }
}

impl Drop for Op {
    /// Destructor.
    fn drop(&mut self) {
        Assert!(self.isNull() || self.d_nm.is_some());
        self.d_node = Rc::new(internal::Node::null());
    }
}

impl PartialEq for Op {
    /// Syntactic equality operator.
    fn eq(&self, t: &Op) -> bool {
        if self.d_node.isNull() && t.d_node.isNull() {
            return self.d_kind == t.d_kind;
        } else if self.d_node.isNull() || t.d_node.isNull() {
            return false;
        }
        (self.d_kind == t.d_kind) && (*self.d_node == *t.d_node)
    }
}

impl Eq for Op {}

impl fmt::Display for Op {
    /// Serialize an operator to given stream.
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        out.write_str(&self.toString())
    }
}

impl fmt::Debug for Op {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        out.write_str(&self.toString())
    }
}

/* -------------------------------------------------------------------------- */
/* Term                                                                       */
/* -------------------------------------------------------------------------- */

impl Term {
    /// Constructor.
    /// eikon: `pub` for its friend `parser::Cmd`, in another package
    /// (docs/porting.md, "The API's objects").
    #[doc(hidden)]
    pub fn new(nm: NodeManagerSharedPtr, n: &internal::Node) -> Term {
        Term {
            d_nm: nm,
            d_node: Rc::new(n.clone()),
        }
    }

    /// Get the number of children of this term.
    pub fn getNumChildren(&self) -> usize {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);

            // special case for apply kinds
            if isApplyKind(self.d_node.getKind()) {
                return self.d_node.getNumChildren() + 1;
            }
            self.d_node.getNumChildren()
        })
    }

    /// Get the child term of this term at a given index.
    pub fn index(&self, index: usize) -> Term {
        CVC5_API_TRY_CATCH!({
            let mut index = index;
            CVC5_API_CHECK_NOT_NULL!(self);
            CVC5_API_CHECK!(index < self.getNumChildren(), "index out of bound");
            CVC5_API_CHECK!(
                !isApplyKind(self.d_node.getKind()) || self.d_node.hasOperator(),
                "expected apply kind to have operator when accessing child of Term"
            );

            // special cases for apply kinds
            if isApplyKind(self.d_node.getKind()) {
                if index == 0 {
                    // return the operator
                    return Term::new(self.d_nm.clone(), &self.d_node.getOperator());
                } else {
                    index -= 1;
                }
            }
            // otherwise we are looking up child at (index-1)
            Term::new(
                self.d_nm.clone(),
                &internal::Node::from(&self.d_node[index]),
            )
        })
    }

    /// Get the id of this term.
    pub fn getId(&self) -> u64 {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            self.d_node.getId()
        })
    }

    /// Get the kind of this term.
    pub fn getKind(&self) -> Kind {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            self.getKindHelper()
        })
    }

    /// Get the sort of this term.
    pub fn getSort(&self) -> Sort {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            Sort::new(self.d_nm.clone(), &self.d_node.getType(None))
        })
    }

    /// Replace `term` with `replacement` in this term.
    pub fn substitute(&self, term: &Term, replacement: &Term) -> Term {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            CVC5_API_CHECK_TERM!(self, term);
            CVC5_API_CHECK_TERM!(self, replacement);
            CVC5_API_CHECK!(
                CVC5_EQUAL!(term.getSort(), replacement.getSort()),
                "expected terms of the same sort in substitute"
            );
            Term::new(
                self.d_nm.clone(),
                &self
                    .d_node
                    .substitute(&term.d_node, &replacement.d_node, None),
            )
        })
    }

    /// Simultaneously replace `terms` with `replacements` in this term.
    pub fn substitute_vec(&self, terms: &[Term], replacements: &[Term]) -> Term {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            CVC5_API_CHECK!(
                terms.len() == replacements.len(),
                "expected vectors of the same arity in substitute"
            );
            CVC5_API_TERM_CHECK_TERMS_WITH_TERMS_SORT_EQUAL_TO!(self, terms, replacements);
            let nodes = Term::termVectorToNodes(terms);
            let nodeReplacements = Term::termVectorToNodes(replacements);
            Term::new(
                self.d_nm.clone(),
                &self.d_node.substitute_iter(&nodes, &nodeReplacements, None),
            )
        })
    }

    /// Determine if this term has an operator.
    pub fn hasOp(&self) -> bool {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            self.d_node.hasOperator()
        })
    }

    /// Get the operator of a term with an operator.
    pub fn getOp(&self) -> Op {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            CVC5_API_CHECK!(
                self.d_node.hasOperator(),
                "expected Term to have an Op when calling getOp()"
            );

            // special cases for parameterized operators that are not indexed operators
            // the API level differs from the internal structure
            // indexed operators are stored in Ops
            // whereas functions and datatype operators are terms, and the Op
            // is one of the APPLY_* kinds
            if isApplyKind(self.d_node.getKind()) {
                return Op::new(self.d_nm.clone(), intToExtKind(self.d_node.getKind()));
            } else if self.d_node.getMetaKind() == internal::expr::metakind::metakind::PARAMETERIZED
            {
                // it's an indexed operator
                // so we should return the indexed op
                let op = self.d_node.getOperator();
                return Op::new_node(self.d_nm.clone(), intToExtKind(self.d_node.getKind()), &op);
            }
            // Notice this is the only case where getKindHelper is used, since the
            // cases above do not have special cases for intToExtKind.
            Op::new(self.d_nm.clone(), self.getKindHelper())
        })
    }

    /// Determine if this term has a symbol (a name).
    pub fn hasSymbol(&self) -> bool {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            self.d_node.hasName()
        })
    }

    /// Get the symbol of this Term.
    pub fn getSymbol(&self) -> String {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            CVC5_API_CHECK!(
                self.d_node.hasName(),
                "invalid call to '",
                internal::function_name!(),
                "', expected the term to have a symbol."
            );
            self.d_node.getName()
        })
    }

    /// Determine if this term is nullary.
    pub fn isNull(&self) -> bool {
        CVC5_API_TRY_CATCH!({ self.isNullHelper() })
    }

    /// Boolean negation.
    pub fn notTerm(&self) -> Term {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            let res = self.d_node.notNode();
            let _ = res.getType(Some(true)); /* kick off type checking */
            Term::new(self.d_nm.clone(), &res)
        })
    }

    /// Boolean and.
    pub fn andTerm(&self, t: &Term) -> Term {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            CVC5_API_CHECK_TERM!(self, t);
            let res = self.d_node.andNode(&t.d_node);
            let _ = res.getType(Some(true)); /* kick off type checking */
            Term::new(self.d_nm.clone(), &res)
        })
    }

    /// Boolean or.
    pub fn orTerm(&self, t: &Term) -> Term {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            CVC5_API_CHECK_TERM!(self, t);
            let res = self.d_node.orNode(&t.d_node);
            let _ = res.getType(Some(true)); /* kick off type checking */
            Term::new(self.d_nm.clone(), &res)
        })
    }

    /// Boolean exclusive or.
    pub fn xorTerm(&self, t: &Term) -> Term {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            CVC5_API_CHECK_TERM!(self, t);
            let res = self.d_node.xorNode(&t.d_node);
            let _ = res.getType(Some(true)); /* kick off type checking */
            Term::new(self.d_nm.clone(), &res)
        })
    }

    /// Equality.
    pub fn eqTerm(&self, t: &Term) -> Term {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            CVC5_API_CHECK_TERM!(self, t);
            let res = self.d_node.eqNode(&t.d_node);
            let _ = res.getType(Some(true)); /* kick off type checking */
            Term::new(self.d_nm.clone(), &res)
        })
    }

    /// Boolean implication.
    pub fn impTerm(&self, t: &Term) -> Term {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            CVC5_API_CHECK_TERM!(self, t);
            let res = self.d_node.impNode(&t.d_node);
            let _ = res.getType(Some(true)); /* kick off type checking */
            Term::new(self.d_nm.clone(), &res)
        })
    }

    /// If-then-else with this term as the Boolean condition.
    pub fn iteTerm(&self, then_t: &Term, else_t: &Term) -> Term {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            CVC5_API_CHECK_TERM!(self, then_t);
            CVC5_API_CHECK_TERM!(self, else_t);
            let res = self.d_node.iteNode(&then_t.d_node, &else_t.d_node);
            let _ = res.getType(Some(true)); /* kick off type checking */
            Term::new(self.d_nm.clone(), &res)
        })
    }

    /// Get a string representation of this term.
    pub fn toString(&self) -> String {
        CVC5_API_TRY_CATCH!({ self.d_node.toString() })
    }

    /// Get an iterator to the beginning of the children of this term.
    pub fn begin(&self) -> Term_const_iterator {
        Term_const_iterator::new(self.d_nm.clone(), &self.d_node, 0)
    }

    /// Get an iterator to the end of the children of this term.
    pub fn end(&self) -> Term_const_iterator {
        let mut endpos = self.d_node.getNumChildren() as u32;
        // special cases for APPLY_*
        // the API differs from the internal structure
        // the API takes a "higher-order" perspective and the applied
        //   function or datatype constructor/selector/tester is a Term
        // which means it needs to be one of the children, even though
        //   internally it is not
        if isApplyKind(self.d_node.getKind()) {
            // one more child if this is a UF application (count the UF as a child)
            endpos += 1;
        }
        Term_const_iterator::new(self.d_nm.clone(), &self.d_node, endpos)
    }

    /// eikon: `pub` for its friend `parser::Cmd`, in another package
    /// (docs/porting.md, "The API's objects").
    #[doc(hidden)]
    pub fn getNode(&self) -> &internal::Node {
        &self.d_node
    }
}

impl Term_const_iterator {
    /// Constructor
    pub fn new(nm: NodeManagerSharedPtr, n: &Rc<internal::Node>, p: u32) -> Self {
        Term_const_iterator {
            d_nm: nm,
            d_origNode: Some(n.clone()),
            d_pos: p,
        }
    }

    /// Increment operator (prefix).
    pub fn inc(&mut self) -> &mut Self {
        Assert!(self.d_origNode.is_some());
        self.d_pos += 1;
        self
    }

    /// Increment operator (postfix).
    pub fn inc_post(&mut self) -> Self {
        Assert!(self.d_origNode.is_some());
        let it = self.clone();
        self.d_pos += 1;
        it
    }

    /// Dereference operator.
    pub fn star(&self) -> Term {
        let origNode = self.d_origNode.as_ref().unwrap();
        // this term has an extra child (mismatch between API and internal structure)
        // the extra child will be the first child
        let extra_child = isApplyKind(origNode.getKind());

        if self.d_pos == 0 && extra_child {
            Term::new(self.d_nm.clone(), &origNode.getOperator())
        } else {
            let mut idx = self.d_pos;
            if extra_child {
                Assert!(idx > 0);
                idx -= 1;
            }
            Term::new(
                self.d_nm.clone(),
                &internal::Node::from(&origNode[idx as usize]),
            )
        }
    }
}

impl PartialEq for Term_const_iterator {
    /// Equality operator.
    fn eq(&self, it: &Term_const_iterator) -> bool {
        let (Some(a), Some(b)) = (&self.d_origNode, &it.d_origNode) else {
            return false;
        };
        (same_nm(&self.d_nm, &it.d_nm) && **a == **b) && (self.d_pos == it.d_pos)
    }
}

impl Iterator for Term_const_iterator {
    type Item = Term;

    /// eikon: `*it` and then `++it`, until `it` is the term's `end()`.
    fn next(&mut self) -> Option<Term> {
        let origNode = self.d_origNode.as_ref()?;
        let mut endpos = origNode.getNumChildren() as u32;
        if isApplyKind(origNode.getKind()) {
            endpos += 1;
        }
        if self.d_pos >= endpos {
            return None;
        }
        let t = self.star();
        self.inc();
        Some(t)
    }
}

impl IntoIterator for &Term {
    type Item = Term;
    type IntoIter = Term_const_iterator;

    /// eikon: `for (const Term& c : t)`.
    fn into_iter(self) -> Term_const_iterator {
        self.begin()
    }
}

pub(crate) mod detail {
    use super::internal;
    use crate::{CVC5_API_CHECK, Integer, Rational};

    /// `std::numeric_limits<T>::min()` and `max()` of the machine integers
    /// that `checkIntegerBounds` is instantiated with.
    pub(crate) trait numeric_limits: Copy {
        const MIN: Self;
        const MAX: Self;
    }

    macro_rules! numeric_limits {
        ($($t:ty),*) => { $(
            impl numeric_limits for $t {
                const MIN: Self = <$t>::MIN;
                const MAX: Self = <$t>::MAX;
            }
        )* };
    }

    numeric_limits!(i32, u32, i64, u64);

    pub(crate) fn getRational(node: &internal::Node) -> Rational {
        match node.getKind() {
            internal::Kind::CONST_INTEGER | internal::Kind::CONST_RATIONAL => {
                node.getConst::<Rational>().clone()
            }
            _ => {
                CVC5_API_CHECK!(false, "Node is not a rational.");
                unreachable!()
            }
        }
    }

    pub(crate) fn getInteger(node: &internal::Node) -> Integer {
        node.getConst::<Rational>().getNumerator()
    }

    pub(crate) fn checkIntegerBounds<T: numeric_limits>(i: &Integer) -> bool
    where
        Integer: PartialOrd<T>,
    {
        *i >= T::MIN && *i <= T::MAX
    }

    pub(crate) fn checkReal32Bounds(r: &Rational) -> bool {
        checkIntegerBounds::<i32>(&r.getNumerator())
            && checkIntegerBounds::<u32>(&r.getDenominator())
    }

    pub(crate) fn checkReal64Bounds(r: &Rational) -> bool {
        checkIntegerBounds::<i64>(&r.getNumerator())
            && checkIntegerBounds::<u64>(&r.getDenominator())
    }

    pub(crate) fn isReal(node: &internal::Node) -> bool {
        node.getKind() == internal::Kind::CONST_RATIONAL
            || node.getKind() == internal::Kind::CONST_INTEGER
    }

    pub(crate) fn isReal32(node: &internal::Node) -> bool {
        isReal(node) && checkReal32Bounds(&getRational(node))
    }

    pub(crate) fn isReal64(node: &internal::Node) -> bool {
        isReal(node) && checkReal64Bounds(&getRational(node))
    }

    pub(crate) fn isInteger(node: &internal::Node) -> bool {
        (node.getKind() == internal::Kind::CONST_RATIONAL
            || node.getKind() == internal::Kind::CONST_INTEGER)
            && node.getConst::<Rational>().isIntegral()
    }

    pub(crate) fn isInt32(node: &internal::Node) -> bool {
        isInteger(node) && checkIntegerBounds::<i32>(&getInteger(node))
    }

    pub(crate) fn isUInt32(node: &internal::Node) -> bool {
        isInteger(node) && checkIntegerBounds::<u32>(&getInteger(node))
    }

    pub(crate) fn isInt64(node: &internal::Node) -> bool {
        isInteger(node) && checkIntegerBounds::<i64>(&getInteger(node))
    }

    pub(crate) fn isUInt64(node: &internal::Node) -> bool {
        isInteger(node) && checkIntegerBounds::<u64>(&getInteger(node))
    }
}

impl Term {
    /// Get the sign of an integer or real value.
    pub fn getRealOrIntegerValueSign(&self) -> i32 {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            let r = detail::getRational(&self.d_node);
            r.sgn()
        })
    }

    /// Determine if this term is an int32 value.
    pub fn isInt32Value(&self) -> bool {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            detail::isInt32(&self.d_node)
        })
    }

    /// Get the `int32_t` representation of this integral value.
    pub fn getInt32Value(&self) -> i32 {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            CVC5_API_ARG_CHECK_EXPECTED!(
                detail::isInt32(&self.d_node),
                *self.d_node,
                "Term to be a 32-bit integer value when calling getInt32Value()"
            );
            detail::getInteger(&self.d_node).getSignedInt()
        })
    }

    /// Determine if this term is an uint32 value.
    pub fn isUInt32Value(&self) -> bool {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            detail::isUInt32(&self.d_node)
        })
    }

    /// Get the `uint32_t` representation of this integral value.
    pub fn getUInt32Value(&self) -> u32 {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            CVC5_API_ARG_CHECK_EXPECTED!(
                detail::isUInt32(&self.d_node),
                *self.d_node,
                "Term to be a unsigned 32-bit integer value when calling getUInt32Value()"
            );
            detail::getInteger(&self.d_node).getUnsignedInt()
        })
    }

    /// Determine if this term is an int64 value.
    pub fn isInt64Value(&self) -> bool {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            detail::isInt64(&self.d_node)
        })
    }

    /// Get the `int64_t` representation of this integral value.
    pub fn getInt64Value(&self) -> i64 {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            CVC5_API_ARG_CHECK_EXPECTED!(
                detail::isInt64(&self.d_node),
                *self.d_node,
                "Term to be a 64-bit integer value when calling getInt64Value()"
            );
            detail::getInteger(&self.d_node).getSigned64()
        })
    }

    /// Determine if this term is an uint64 value.
    pub fn isUInt64Value(&self) -> bool {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            detail::isUInt64(&self.d_node)
        })
    }

    /// Get the `uint64_t` representation of this integral value.
    pub fn getUInt64Value(&self) -> u64 {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            CVC5_API_ARG_CHECK_EXPECTED!(
                detail::isUInt64(&self.d_node),
                *self.d_node,
                "Term to be a unsigned 64-bit integer value when calling getUInt64Value()"
            );
            detail::getInteger(&self.d_node).getUnsigned64()
        })
    }

    /// Determine if this term is an integral value.
    pub fn isIntegerValue(&self) -> bool {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            detail::isInteger(&self.d_node)
        })
    }

    /// Get a string representation of this integral value.
    pub fn getIntegerValue(&self) -> String {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            CVC5_API_ARG_CHECK_EXPECTED!(
                detail::isInteger(&self.d_node),
                *self.d_node,
                "Term to be an integer value when calling getIntegerValue()"
            );
            detail::getInteger(&self.d_node).toString(None)
        })
    }

    /// Determine if this term is a string value.
    pub fn isStringValue(&self) -> bool {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            self.d_node.getKind() == internal::Kind::CONST_STRING
        })
    }

    /// Get the native UTF-32 string representation of a string value.
    ///
    /// eikon: `std::u32string` is a `Vec<u32>`.
    pub fn getU32StringValue(&self) -> Vec<u32> {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            CVC5_API_ARG_CHECK_EXPECTED!(
                self.d_node.getKind() == internal::Kind::CONST_STRING,
                *self.d_node,
                "Term to be a string value when calling getU32StringValue()"
            );
            self.d_node.getConst::<internal::String>().toU32String()
        })
    }

    /// Helper method to collect all elements of a set.
    /// eikon: `pub` for its friend `parser::Cmd`, in another package
    /// (docs/porting.md, "The API's objects").
    #[doc(hidden)]
    pub fn termVectorToNodes(terms: &[Term]) -> Vec<internal::Node> {
        let mut res = Vec::new();
        for t in terms {
            res.push(t.getNode().clone());
        }
        res
    }

    /// Helper function that converts a vector of internal nodes to terms.
    pub(crate) fn nodeVectorToTerms(
        nm: &NodeManagerSharedPtr,
        nodes: &[internal::Node],
    ) -> Vec<Term> {
        let mut res = Vec::new();
        for n in nodes {
            res.push(Term::new(nm.clone(), n));
        }
        res
    }

    /// Determine if this term is a rational value whose numerator fits into
    /// an int32 value and its denominator fits into a uint32 value.
    pub fn isReal32Value(&self) -> bool {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            detail::isReal32(&self.d_node)
        })
    }

    /// Get the 32 bit integer representations of the numerator and
    /// denominator of a rational value.
    pub fn getReal32Value(&self) -> (i32, u32) {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            CVC5_API_ARG_CHECK_EXPECTED!(
                detail::isReal32(&self.d_node),
                *self.d_node,
                "Term to be a 32-bit rational value when calling getReal32Value()"
            );
            let r = detail::getRational(&self.d_node);
            (
                r.getNumerator().getSignedInt(),
                r.getDenominator().getUnsignedInt(),
            )
        })
    }

    /// Determine if this term is a rational value whose numerator fits into
    /// an int64 value and its denominator fits into a uint64 value.
    pub fn isReal64Value(&self) -> bool {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            detail::isReal64(&self.d_node)
        })
    }

    /// Get the 64 bit integer representations of the numerator and
    /// denominator of a rational value.
    pub fn getReal64Value(&self) -> (i64, u64) {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            CVC5_API_ARG_CHECK_EXPECTED!(
                detail::isReal64(&self.d_node),
                *self.d_node,
                "Term to be a 64-bit rational value when calling getReal64Value()"
            );
            let r = detail::getRational(&self.d_node);
            (
                r.getNumerator().getSigned64(),
                r.getDenominator().getUnsigned64(),
            )
        })
    }

    /// Determine if this term is a rational value.
    pub fn isRealValue(&self) -> bool {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            detail::isReal(&self.d_node)
        })
    }

    /// Get a string representation of this rational value.
    pub fn getRealValue(&self) -> String {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            CVC5_API_ARG_CHECK_EXPECTED!(
                detail::isReal(&self.d_node),
                *self.d_node,
                "Term to be a rational value when calling getRealValue()"
            );
            let rat = detail::getRational(&self.d_node);
            let res = rat.toString(None);
            if rat.isIntegral() {
                return res + "/1";
            }
            res
        })
    }

    /// Determine if this term is a constant array.
    pub fn isConstArray(&self) -> bool {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            self.d_node.getKind() == internal::Kind::STORE_ALL
        })
    }

    /// Determine the base (element stored at all indices) of a constant
    /// array.
    pub fn getConstArrayBase(&self) -> Term {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            CVC5_API_ARG_CHECK_EXPECTED!(
                self.d_node.getKind() == internal::Kind::STORE_ALL,
                *self.d_node,
                "Term to be a constant array when calling getConstArrayBase()"
            );
            let ar = self.d_node.getConst::<internal::ArrayStoreAll>();
            Term::new(self.d_nm.clone(), ar.getValue())
        })
    }

    /// Determine if this term is a Boolean value.
    pub fn isBooleanValue(&self) -> bool {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            self.d_node.getKind() == internal::Kind::CONST_BOOLEAN
        })
    }

    /// Get the value of a Boolean term as a native Boolean value.
    pub fn getBooleanValue(&self) -> bool {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            CVC5_API_ARG_CHECK_EXPECTED!(
                self.d_node.getKind() == internal::Kind::CONST_BOOLEAN,
                *self.d_node,
                "Term to be a Boolean value when calling getBooleanValue()"
            );
            *self.d_node.getConst::<bool>()
        })
    }

    /// Determine if this term is a bit-vector value.
    pub fn isBitVectorValue(&self) -> bool {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            self.d_node.getKind() == internal::Kind::CONST_BITVECTOR
        })
    }

    /// Get the string representation of a bit-vector value.
    pub fn getBitVectorValue(&self, base: Option<u32>) -> String {
        let base = base.unwrap_or(2);
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            CVC5_API_ARG_CHECK_EXPECTED!(
                self.d_node.getKind() == internal::Kind::CONST_BITVECTOR,
                *self.d_node,
                "Term to be a bit-vector value when calling getBitVectorValue()"
            );
            self.d_node
                .getConst::<internal::BitVector>()
                .toString(Some(base))
        })
    }

    /// Determine if this term is an uninterpreted sort value.
    pub fn isUninterpretedSortValue(&self) -> bool {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            self.d_node.getKind() == internal::Kind::UNINTERPRETED_SORT_VALUE
        })
    }

    /// Get a string representation of an uninterpreted sort value.
    pub fn getUninterpretedSortValue(&self) -> String {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            CVC5_API_ARG_CHECK_EXPECTED!(
                self.d_node.getKind() == internal::Kind::UNINTERPRETED_SORT_VALUE,
                *self.d_node,
                "Term to be an abstract value when calling getUninterpretedSortValue()"
            );
            self.d_node
                .getConst::<internal::UninterpretedSortValue>()
                .getSymbol()
        })
    }

    /// Determine if this term is a tuple value.
    pub fn isTupleValue(&self) -> bool {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            self.d_node.getKind() == internal::Kind::APPLY_CONSTRUCTOR
                && self.d_node.isConst()
                && self.d_node.getType(None).getDType().isTuple()
        })
    }

    /// Get a tuple value as a vector of terms.
    pub fn getTupleValue(&self) -> Vec<Term> {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            CVC5_API_ARG_CHECK_EXPECTED!(
                self.d_node.getKind() == internal::Kind::APPLY_CONSTRUCTOR
                    && self.d_node.isConst()
                    && self.d_node.getType(None).getDType().isTuple(),
                *self.d_node,
                "Term to be a tuple value when calling getTupleValue()"
            );
            let mut res = Vec::new();
            for i in 0..self.d_node.getNumChildren() {
                res.push(Term::new(
                    self.d_nm.clone(),
                    &internal::Node::from(&self.d_node[i]),
                ));
            }
            res
        })
    }

    /// Determine if a given term is a set value.
    pub fn isSetValue(&self) -> bool {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            self.d_node.getType(None).isSet() && self.d_node.isConst()
        })
    }

    /// Helper method to collect all elements of a set.
    pub(crate) fn collectSet(
        set: &mut BTreeSet<Term>,
        node: &internal::TNode,
        nm: &NodeManagerSharedPtr,
    ) {
        // We asserted that node has a set type, and node.isConst()
        // Thus, node only contains of SET_EMPTY, SET_UNION and SET_SINGLETON.
        match node.getKind() {
            internal::Kind::SET_EMPTY => {}
            internal::Kind::SET_SINGLETON => {
                set.insert(Term::new(nm.clone(), &internal::Node::from(&node[0])));
            }
            internal::Kind::SET_UNION => {
                for sub in node.begin() {
                    Term::collectSet(set, sub, nm);
                }
            }
            _ => {
                CVC5_API_ARG_CHECK_EXPECTED!(
                    false,
                    node,
                    "Term to be a set value when calling getSetValue()"
                );
            }
        }
    }

    /// Get a set value as a set of terms.
    pub fn getSetValue(&self) -> BTreeSet<Term> {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            CVC5_API_ARG_CHECK_EXPECTED!(
                self.d_node.getType(None).isSet() && self.d_node.isConst(),
                *self.d_node,
                "Term to be a set value when calling getSetValue()"
            );
            let mut res = BTreeSet::new();
            Term::collectSet(&mut res, &self.d_node, &self.d_nm);
            res
        })
    }

    /// Determine if this term is a sequence value.
    pub fn isSequenceValue(&self) -> bool {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            self.d_node.getKind() == internal::Kind::CONST_SEQUENCE
        })
    }

    /// Get a sequence value as a vector of terms.
    pub fn getSequenceValue(&self) -> Vec<Term> {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            CVC5_API_ARG_CHECK_EXPECTED!(
                self.d_node.getKind() == internal::Kind::CONST_SEQUENCE,
                *self.d_node,
                "Term to be a sequence value when calling getSequenceValue()"
            );
            let mut res = Vec::new();
            let seq = self.d_node.getConst::<internal::Sequence>();
            for node in seq.getVec() {
                res.push(Term::new(self.d_nm.clone(), node));
            }
            res
        })
    }

    /// Determine if this term is a cardinality constraint.
    pub fn isCardinalityConstraint(&self) -> bool {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            self.d_node.getKind() == internal::Kind::CARDINALITY_CONSTRAINT
        })
    }

    /// Get a cardinality constraint as a pair of its sort and upper bound.
    pub fn getCardinalityConstraint(&self) -> (Sort, u32) {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            CVC5_API_ARG_CHECK_EXPECTED!(
                self.d_node.getKind() == internal::Kind::CARDINALITY_CONSTRAINT,
                *self.d_node,
                "Term to be a cardinality constraint when calling getCardinalityConstraint()"
            );
            // this should never happen since we restrict what the user can create
            CVC5_API_ARG_CHECK_EXPECTED!(
                detail::checkIntegerBounds::<u32>(
                    self.d_node
                        .getOperator()
                        .getConst::<internal::CardinalityConstraint>()
                        .getUpperBound()
                ),
                *self.d_node,
                "Upper bound for cardinality constraint does not fit uint32_t"
            );
            let op = self.d_node.getOperator();
            let cc = op.getConst::<internal::CardinalityConstraint>();
            (
                Sort::new(self.d_nm.clone(), cc.getType()),
                cc.getUpperBound().getUnsignedInt(),
            )
        })
    }

    /// Is this term a skolem?
    pub fn isSkolem(&self) -> bool {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            self.d_node.getKind() == internal::Kind::SKOLEM
        })
    }

    /// Get skolem identifier of this term.
    pub fn getSkolemId(&self) -> internal::SkolemId {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            CVC5_API_ARG_CHECK_EXPECTED!(
                self.d_node.isSkolem(),
                *self.d_node,
                "Term to be a skolem when calling getSkolemId"
            );
            self.d_node.getSkolemId()
        })
    }

    /// Get the skolem indices of this term.
    pub fn getSkolemIndices(&self) -> Vec<Term> {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            CVC5_API_ARG_CHECK_EXPECTED!(
                self.d_node.isSkolem(),
                *self.d_node,
                "Term to be a skolem when calling getSkolemIndices"
            );
            let indices = self.d_node.getSkolemIndices();
            Term::nodeVectorToTerms(&self.d_nm, &indices)
        })
    }

    /* Helpers                                                                    */
    /* -------------------------------------------------------------------------- */

    /* Split out to avoid nested API calls (problematic with API tracing).        */
    /* .......................................................................... */

    /// Helper for isNull checks. This prevents calling an API function with
    /// CVC5_API_CHECK_NOT_NULL
    pub(crate) fn isNullHelper(&self) -> bool {
        /* Split out to avoid nested API calls (problematic with API tracing). */
        self.d_node.isNull()
    }

    /// Helper function that returns the kind of the term, which takes into
    /// account special cases of the conversion for internal to external kinds.
    pub(crate) fn getKindHelper(&self) -> Kind {
        /* Sequence kinds do not exist internally, so we must convert their internal
         * (string) versions back to sequence. All operators where this is
         * necessary are such that their first child is of sequence type, which
         * we check here. */
        if self.d_node.getNumChildren() > 0 && self.d_node[0].getType(None).isSequence() {
            match self.d_node.getKind() {
                internal::Kind::STRING_CONCAT => return Kind::SEQ_CONCAT,
                internal::Kind::STRING_LENGTH => return Kind::SEQ_LENGTH,
                internal::Kind::STRING_SUBSTR => return Kind::SEQ_EXTRACT,
                internal::Kind::STRING_UPDATE => return Kind::SEQ_UPDATE,
                internal::Kind::STRING_CHARAT => return Kind::SEQ_AT,
                internal::Kind::STRING_CONTAINS => return Kind::SEQ_CONTAINS,
                internal::Kind::STRING_INDEXOF => return Kind::SEQ_INDEXOF,
                internal::Kind::STRING_REPLACE => return Kind::SEQ_REPLACE,
                internal::Kind::STRING_REPLACE_ALL => return Kind::SEQ_REPLACE_ALL,
                internal::Kind::STRING_REV => return Kind::SEQ_REV,
                internal::Kind::STRING_PREFIX => return Kind::SEQ_PREFIX,
                internal::Kind::STRING_SUFFIX => return Kind::SEQ_SUFFIX,
                _ => {
                    // fall through to conversion below
                }
            }
        }
        // Notice that kinds like APPLY_TYPE_ASCRIPTION will be converted to
        // INTERNAL_KIND.
        intToExtKind(self.d_node.getKind())
    }
}

impl Default for Term {
    /// Constructor for a null term.
    fn default() -> Term {
        Term {
            d_nm: None,
            d_node: Rc::new(internal::Node::null()),
        }
    }
}

impl Drop for Term {
    /// Destructor.
    fn drop(&mut self) {
        Assert!(self.isNull() || self.d_nm.is_some());
        self.d_node = Rc::new(internal::Node::null());
    }
}

impl PartialEq for Term {
    /// Syntactic equality operator.
    fn eq(&self, t: &Term) -> bool {
        *self.d_node == *t.d_node
    }
}

impl Eq for Term {}

impl PartialOrd for Term {
    fn partial_cmp(&self, t: &Term) -> Option<std::cmp::Ordering> {
        Some(self.cmp(t))
    }
}

impl Ord for Term {
    /// Comparison for ordering on terms by their id (`operator<` and the
    /// others).
    fn cmp(&self, t: &Term) -> std::cmp::Ordering {
        (*self.d_node).cmp(&*t.d_node)
    }
}

impl fmt::Display for Term {
    /// Serialize a term to given stream.
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        // Note that this ignores the options::ioutils properties of `out`.
        out.write_str(&self.toString())
    }
}

impl fmt::Debug for Term {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&*self.d_node, out)
    }
}

/* -------------------------------------------------------------------------- */
/* Datatypes                                                                  */
/* -------------------------------------------------------------------------- */

/* DatatypeConstructorDecl -------------------------------------------------- */

impl DatatypeConstructorDecl {
    /// Constructor.
    pub(crate) fn new(nm: NodeManagerSharedPtr, name: &str) -> DatatypeConstructorDecl {
        DatatypeConstructorDecl {
            d_nm: nm,
            d_ctor: Some(Rc::new(internal::expr::dtype_cons::DTypeConstructor::new(
                name, None,
            ))),
        }
    }

    /// Add datatype selector declaration.
    pub fn addSelector(&self, name: &str, sort: &Sort) {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            CVC5_API_CHECK_SORT!(self, sort);
            CVC5_API_ARG_CHECK_EXPECTED!(
                !sort.isNull(),
                sort,
                "non-null codomain sort for selector"
            );
            self.d_ctor.as_ref().unwrap().addArg(name, &sort.d_type);
        })
    }

    /// Add datatype selector declaration whose codomain type is the datatype
    /// itself.
    pub fn addSelectorSelf(&self, name: &str) {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            self.d_ctor.as_ref().unwrap().addArgSelf(name);
        })
    }

    /// Add datatype selector declaration whose codomain sort is an
    /// unresolved datatype with the given name.
    pub fn addSelectorUnresolved(&self, name: &str, unresDataypeName: &str) {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            // make the unresolved sort with the given name
            let usort = self
                .d_nm
                .as_ref()
                .unwrap()
                .mkUnresolvedDatatypeSort(unresDataypeName, None);
            self.d_ctor.as_ref().unwrap().addArg(name, &usort);
        })
    }

    /// Determine if this DatatypeConstructorDecl is a null declaration.
    pub fn isNull(&self) -> bool {
        CVC5_API_TRY_CATCH!({ self.isNullHelper() })
    }

    /// Get a string representation of this datatype constructor declaration.
    pub fn toString(&self) -> String {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            let mut ss = internal::base::ostream::stringstream::new();
            stream!(&mut ss, &**self.d_ctor.as_ref().unwrap());
            ss.str()
        })
    }

    /// Helper for isNull checks. This prevents calling an API function with
    /// CVC5_API_CHECK_NOT_NULL
    pub(crate) fn isNullHelper(&self) -> bool {
        self.d_ctor.is_none()
    }

    /// Is the underlying constructor resolved (i.e,. has it been used to
    /// declare a datatype already)?
    pub(crate) fn isResolved(&self) -> bool {
        match &self.d_ctor {
            None => true,
            Some(c) => c.isResolved(),
        }
    }
}

impl Default for DatatypeConstructorDecl {
    /// Constructor.
    fn default() -> DatatypeConstructorDecl {
        DatatypeConstructorDecl {
            d_nm: None,
            d_ctor: None,
        }
    }
}

impl PartialEq for DatatypeConstructorDecl {
    /// Equality operator.
    fn eq(&self, decl: &DatatypeConstructorDecl) -> bool {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            match (&self.d_ctor, &decl.d_ctor) {
                (Some(a), Some(b)) => Rc::ptr_eq(a, b),
                _ => false,
            }
        })
    }
}

impl fmt::Display for DatatypeConstructorDecl {
    /// Serialize a datatype constructor declaration to given stream.
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        out.write_str(&self.toString())
    }
}

/* DatatypeDecl ------------------------------------------------------------- */

impl DatatypeDecl {
    /// Constructor.
    ///
    /// eikon: not `isCoDatatype`, as safe mode excludes codatatypes
    /// (src/expr/dtype.rs).
    pub(crate) fn new(nm: NodeManagerSharedPtr, name: &str) -> DatatypeDecl {
        DatatypeDecl {
            d_nm: nm,
            d_dtype: Some(Rc::new(internal::expr::dtype::DType::new(name))),
        }
    }

    /// Constructor for parameterized datatype declaration.
    ///
    /// eikon: not `isCoDatatype` (above).
    pub(crate) fn new_params(
        nm: NodeManagerSharedPtr,
        name: &str,
        params: &[Sort],
    ) -> DatatypeDecl {
        let tparams = Sort::sortVectorToTypeNodes(params);
        DatatypeDecl {
            d_nm: nm,
            d_dtype: Some(Rc::new(internal::expr::dtype::DType::new_params(
                name, &tparams,
            ))),
        }
    }

    /// Helper for isNull checks. This prevents calling an API function with
    /// CVC5_API_CHECK_NOT_NULL
    pub(crate) fn isNullHelper(&self) -> bool {
        self.d_dtype.is_none()
    }

    /// Is this datatype declaration resolved (i.e,. has it been used to
    /// declare a datatype already)?
    pub fn isResolved(&self) -> bool {
        let Some(d_dtype) = &self.d_dtype else {
            return true;
        };
        // We are resolved if a constructor is resolved. Note that since
        // internal::DType objects are copied in TermManager::mkDatatypeSorts, the
        // constructors of d_dtype are passed to NodeManager but not d_type itself.
        // Thus, we must check whether our constructors are resolved.
        // This is a workaround; a clearer implementation would avoid the
        // copying of DType in TermManager::mkDatatypeSorts.
        let cons = d_dtype.getConstructors();
        for c in cons.iter() {
            if c.isResolved() {
                return true;
            }
        }
        Assert!(!d_dtype.isResolved());
        false
    }

    /// Add datatype constructor declaration.
    pub fn addConstructor(&self, ctor: &DatatypeConstructorDecl) {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            CVC5_API_ARG_CHECK_NOT_NULL!(ctor);
            CVC5_API_ARG_CHECK_TM!(self, "datatype constructor declaration", ctor);
            self.d_dtype
                .as_ref()
                .unwrap()
                .addConstructor(ctor.d_ctor.clone().unwrap());
        })
    }

    /// Get the number of constructors (so far) for this Datatype declaration.
    pub fn getNumConstructors(&self) -> usize {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            self.d_dtype.as_ref().unwrap().getNumConstructors()
        })
    }

    /// Determine if this Datatype declaration is parametric.
    pub fn isParametric(&self) -> bool {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            self.d_dtype.as_ref().unwrap().isParametric()
        })
    }

    /// Get a string representation of this datatype declaration.
    pub fn toString(&self) -> String {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            let mut ss = internal::base::ostream::stringstream::new();
            stream!(&mut ss, &**self.d_dtype.as_ref().unwrap());
            ss.str()
        })
    }

    /// Get the name of this datatype declaration.
    pub fn getName(&self) -> String {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            self.d_dtype.as_ref().unwrap().getName()
        })
    }

    /// Determine if this DatatypeDecl is a null object.
    pub fn isNull(&self) -> bool {
        CVC5_API_TRY_CATCH!({ self.isNullHelper() })
    }

    /// Get the datatype being constructed.
    pub(crate) fn getDatatype(&self) -> &internal::expr::dtype::DType {
        self.d_dtype.as_ref().unwrap()
    }
}

impl Default for DatatypeDecl {
    /// Constructor.
    fn default() -> DatatypeDecl {
        DatatypeDecl {
            d_nm: None,
            d_dtype: None,
        }
    }
}

impl PartialEq for DatatypeDecl {
    /// Equality operator.
    fn eq(&self, decl: &DatatypeDecl) -> bool {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            match (&self.d_dtype, &decl.d_dtype) {
                (Some(a), Some(b)) => Rc::ptr_eq(a, b),
                _ => false,
            }
        })
    }
}

impl fmt::Display for DatatypeDecl {
    /// Serialize a datatype declaration to given stream.
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        out.write_str(&self.toString())
    }
}

/* DatatypeSelector --------------------------------------------------------- */

impl DatatypeSelector {
    /// Constructor.
    pub(crate) fn new(
        nm: NodeManagerSharedPtr,
        stor: &internal::expr::dtype_selector::DTypeSelector,
    ) -> DatatypeSelector {
        let s = DatatypeSelector {
            d_nm: nm,
            d_stor: Some(Rc::new(stor.clone())),
        };
        CVC5_API_CHECK!(
            s.d_stor.as_ref().unwrap().isResolved(),
            "expected resolved datatype selector"
        );
        s
    }

    /// Get the name of this datatype selector.
    pub fn getName(&self) -> String {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            self.d_stor.as_ref().unwrap().getName()
        })
    }

    /// Get the selector term of this datatype selector.
    pub fn getTerm(&self) -> Term {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            Term::new(
                self.d_nm.clone(),
                &self.d_stor.as_ref().unwrap().getSelector(),
            )
        })
    }

    /// Get the updater term of this datatype selector.
    pub fn getUpdaterTerm(&self) -> Term {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            Term::new(
                self.d_nm.clone(),
                &self.d_stor.as_ref().unwrap().getUpdater(),
            )
        })
    }

    /// Get the codomain sort of this selector.
    pub fn getCodomainSort(&self) -> Sort {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            Sort::new(
                self.d_nm.clone(),
                &self.d_stor.as_ref().unwrap().getRangeType(),
            )
        })
    }

    /// Determine if this DatatypeSelector is a null object.
    pub fn isNull(&self) -> bool {
        CVC5_API_TRY_CATCH!({ self.isNullHelper() })
    }

    /// Get the string representation of this datatype selector.
    pub fn toString(&self) -> String {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            let mut ss = internal::base::ostream::stringstream::new();
            stream!(&mut ss, &**self.d_stor.as_ref().unwrap());
            ss.str()
        })
    }

    /// Helper for isNull checks. This prevents calling an API function with
    /// CVC5_API_CHECK_NOT_NULL
    pub(crate) fn isNullHelper(&self) -> bool {
        self.d_stor.is_none()
    }
}

impl Default for DatatypeSelector {
    /// Constructor.
    fn default() -> DatatypeSelector {
        DatatypeSelector {
            d_nm: None,
            d_stor: None,
        }
    }
}

impl PartialEq for DatatypeSelector {
    /// Equality operator.
    fn eq(&self, sel: &DatatypeSelector) -> bool {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            match (&self.d_stor, &sel.d_stor) {
                (Some(a), Some(b)) => Rc::ptr_eq(a, b),
                _ => false,
            }
        })
    }
}

impl fmt::Display for DatatypeSelector {
    /// Serialize a datatype selector to given stream.
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        out.write_str(&self.toString())
    }
}

/* DatatypeConstructor ------------------------------------------------------ */

impl DatatypeConstructor {
    /// Constructor.
    pub(crate) fn new(
        nm: NodeManagerSharedPtr,
        ctor: &internal::expr::dtype_cons::DTypeConstructor,
    ) -> DatatypeConstructor {
        let c = DatatypeConstructor {
            d_nm: nm,
            d_ctor: Some(Rc::new(ctor.clone())),
        };
        CVC5_API_CHECK!(
            c.d_ctor.as_ref().unwrap().isResolved(),
            "expected resolved datatype constructor"
        );
        c
    }

    fn ctor(&self) -> &internal::expr::dtype_cons::DTypeConstructor {
        self.d_ctor.as_ref().unwrap()
    }

    /// Get the name of this datatype constructor.
    pub fn getName(&self) -> String {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            self.ctor().getName().to_string()
        })
    }

    /// Get the constructor term of this datatype constructor.
    pub fn getTerm(&self) -> Term {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            Term::new(self.d_nm.clone(), &self.ctor().getConstructor())
        })
    }

    /// Get the constructor term of this datatype constructor whose return
    /// type is `retSort`.
    pub fn getInstantiatedTerm(&self, retSort: &Sort) -> Term {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            CVC5_API_CHECK!(
                self.ctor().isResolved(),
                "expected resolved datatype constructor"
            );
            CVC5_API_CHECK!(
                retSort.isDatatype(),
                "cannot get specialized constructor type for non-datatype type ",
                retSort
            );
            let ret = self.ctor().getInstantiatedConstructor(&retSort.d_type);
            let _ = ret.getType(Some(true)); /* kick off type checking */
            // apply type ascription to the operator
            Term::new(self.d_nm.clone(), &ret)
        })
    }

    /// Get the tester term of this datatype constructor.
    pub fn getTesterTerm(&self) -> Term {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            Term::new(self.d_nm.clone(), &self.ctor().getTester())
        })
    }

    /// Get the number of selectors of this datatype constructor.
    pub fn getNumSelectors(&self) -> usize {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            self.ctor().getNumArgs()
        })
    }

    /// Get the datatype selector at a given index.
    pub fn index(&self, index: usize) -> DatatypeSelector {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            CVC5_API_CHECK!(index < self.ctor().getNumArgs(), "index out of bounds");
            DatatypeSelector::new(self.d_nm.clone(), &self.ctor().index(index))
        })
    }

    /// Get the datatype selector with the given name.
    pub fn index_name(&self, name: &str) -> DatatypeSelector {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            self.getSelectorForName(name)
        })
    }

    /// Get the datatype selector with the given name.
    pub fn getSelector(&self, name: &str) -> DatatypeSelector {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            self.getSelectorForName(name)
        })
    }

    /// Get an iterator to the beginning of the selectors of this constructor.
    pub fn begin(&self) -> DatatypeConstructor_const_iterator {
        DatatypeConstructor_const_iterator::new(
            self.d_nm.clone(),
            self.d_ctor.as_ref().unwrap(),
            true,
        )
    }

    /// Get an iterator to the end of the selectors of this constructor.
    pub fn end(&self) -> DatatypeConstructor_const_iterator {
        DatatypeConstructor_const_iterator::new(
            self.d_nm.clone(),
            self.d_ctor.as_ref().unwrap(),
            false,
        )
    }

    /// Determine if this DatatypeConstructor is a null object.
    pub fn isNull(&self) -> bool {
        CVC5_API_TRY_CATCH!({ self.isNullHelper() })
    }

    /// Get a string representation of this datatype constructor.
    pub fn toString(&self) -> String {
        CVC5_API_TRY_CATCH!({
            let mut ss = internal::base::ostream::stringstream::new();
            stream!(&mut ss, self.ctor());
            ss.str()
        })
    }

    /// Helper for isNull checks. This prevents calling an API function with
    /// CVC5_API_CHECK_NOT_NULL
    pub(crate) fn isNullHelper(&self) -> bool {
        self.d_ctor.is_none()
    }

    /// Return selector for name.
    pub(crate) fn getSelectorForName(&self, name: &str) -> DatatypeSelector {
        let mut foundSel = false;
        let mut index = 0;
        for i in 0..self.getNumSelectors() {
            if self.ctor().index(i).getName() == name {
                index = i;
                foundSel = true;
                break;
            }
        }
        if !foundSel {
            let mut snames = String::new();
            snames.push_str("{ ");
            for i in 0..self.getNumSelectors() {
                snames.push_str(&self.ctor().index(i).getName());
                snames.push(' ');
            }
            snames.push_str("} ");
            CVC5_API_CHECK!(
                foundSel,
                "no selector ",
                name,
                " for constructor ",
                self.getName(),
                " exists among ",
                snames
            );
        }
        DatatypeSelector::new(self.d_nm.clone(), &self.ctor().index(index))
    }
}

impl Default for DatatypeConstructor {
    /// Constructor.
    fn default() -> DatatypeConstructor {
        DatatypeConstructor {
            d_nm: None,
            d_ctor: None,
        }
    }
}

impl PartialEq for DatatypeConstructor {
    /// Equality operator.
    fn eq(&self, cons: &DatatypeConstructor) -> bool {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            match (&self.d_ctor, &cons.d_ctor) {
                (Some(a), Some(b)) => Rc::ptr_eq(a, b),
                _ => false,
            }
        })
    }
}

impl DatatypeConstructor_const_iterator {
    /// Constructor.
    pub(crate) fn new(
        nm: NodeManagerSharedPtr,
        ctor: &Rc<internal::expr::dtype_cons::DTypeConstructor>,
        begin: bool,
    ) -> Self {
        let mut it = DatatypeConstructor_const_iterator {
            d_nm: nm,
            d_int_stors: Some(ctor.clone()),
            d_stors: Vec::new(),
            d_idx: 0,
        };
        let sels = ctor.getArgs();
        for s in sels.iter() {
            /* Can not use emplace_back here since constructor is private. */
            it.d_stors.push(DatatypeSelector::new(it.d_nm.clone(), s));
        }
        it.d_idx = if begin { 0 } else { sels.len() };
        it
    }

    /// Dereference operator.
    pub fn star(&self) -> &DatatypeSelector {
        &self.d_stors[self.d_idx]
    }

    /// Increment operator (prefix).
    pub fn inc(&mut self) -> &mut Self {
        self.d_idx += 1;
        self
    }

    /// Increment operator (postfix).
    pub fn inc_post(&mut self) -> Self {
        let it = self.clone();
        self.d_idx += 1;
        it
    }
}

impl PartialEq for DatatypeConstructor_const_iterator {
    /// Equality operator.
    fn eq(&self, other: &Self) -> bool {
        same_rc(&self.d_int_stors, &other.d_int_stors) && self.d_idx == other.d_idx
    }
}

impl Iterator for DatatypeConstructor_const_iterator {
    type Item = DatatypeSelector;

    /// eikon: `*it` and then `++it`, until `it` is the constructor's
    /// `end()`.
    fn next(&mut self) -> Option<DatatypeSelector> {
        if self.d_idx >= self.d_stors.len() {
            return None;
        }
        let s = self.star().clone();
        self.inc();
        Some(s)
    }
}

/// eikon: whether two pointers that may be null are the same.
fn same_rc<T>(a: &Option<Rc<T>>, b: &Option<Rc<T>>) -> bool {
    match (a, b) {
        (Some(a), Some(b)) => Rc::ptr_eq(a, b),
        (None, None) => true,
        _ => false,
    }
}

impl fmt::Display for DatatypeConstructor {
    /// Serialize a datatype constructor to given stream.
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        out.write_str(&self.toString())
    }
}

/* Datatype ----------------------------------------------------------------- */

impl Datatype {
    /// Constructor.
    pub(crate) fn new(nm: NodeManagerSharedPtr, dtype: &internal::expr::dtype::DType) -> Datatype {
        let d = Datatype {
            d_nm: nm,
            d_dtype: Some(Rc::new(dtype.clone())),
        };
        CVC5_API_CHECK!(
            d.d_dtype.as_ref().unwrap().isResolved(),
            "expected resolved datatype"
        );
        d
    }

    fn dtype(&self) -> &internal::expr::dtype::DType {
        self.d_dtype.as_ref().unwrap()
    }

    /// Get the datatype constructor at a given index.
    pub fn index(&self, idx: usize) -> DatatypeConstructor {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            CVC5_API_CHECK!(idx < self.getNumConstructors(), "index out of bounds.");
            DatatypeConstructor::new(self.d_nm.clone(), &self.dtype().index(idx))
        })
    }

    /// Get the datatype constructor with the given name.
    pub fn index_name(&self, name: &str) -> DatatypeConstructor {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            self.getConstructorForName(name)
        })
    }

    /// Get the datatype constructor with the given name.
    pub fn getConstructor(&self, name: &str) -> DatatypeConstructor {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            self.getConstructorForName(name)
        })
    }

    /// Get the datatype selector with the given name.
    pub fn getSelector(&self, name: &str) -> DatatypeSelector {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            self.getSelectorForName(name)
        })
    }

    /// Get the name of this datatype.
    pub fn getName(&self) -> String {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            self.dtype().getName()
        })
    }

    /// Get the number of constructors of this datatype.
    pub fn getNumConstructors(&self) -> usize {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            self.dtype().getNumConstructors()
        })
    }

    /// Get the parameters of this datatype, if it is parametric.
    pub fn getParameters(&self) -> Vec<Sort> {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            CVC5_API_CHECK!(self.isParametric(), "expected parametric datatype");
            let params = self.dtype().getParameters();
            Sort::typeNodeVectorToSorts(&self.d_nm, &params)
        })
    }

    /// Determine if this datatype is parametric.
    pub fn isParametric(&self) -> bool {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            self.dtype().isParametric()
        })
    }

    /// Determine if this datatype corresponds to a tuple.
    pub fn isTuple(&self) -> bool {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            self.dtype().isTuple()
        })
    }

    /// Determine if this datatype corresponds to a record.
    pub fn isRecord(&self) -> bool {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            self.dtype().isRecord()
        })
    }

    /// Determine if a given datatype is finite.
    pub fn isFinite(&self) -> bool {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            CVC5_API_CHECK!(
                !self.dtype().isParametric(),
                "invalid call to 'isFinite()', expected non-parametric datatype"
            );
            // we assume that finite model finding is disabled by passing false as the
            // second argument
            internal::isCardinalityClassFinite(self.dtype().getCardinalityClass_self(), false)
        })
    }

    /// Determine if this datatype is well-founded.
    pub fn isWellFounded(&self) -> bool {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            self.dtype().isWellFounded()
        })
    }

    /// Determine if this datatype has nested recursion.
    ///
    /// A datatype has nested recursion if, in the sorts of its selectors, it
    /// occurs beneath a sort constructor that is not a datatype, either
    /// directly or through other datatypes. For example, a datatype `D` with a
    /// selector of sort `(Array Int D)` has nested recursion. If this datatype
    /// is parametric, occurrences of its instances are also considered.
    ///
    /// Datatypes with nested recursion are only supported with the expert
    /// option `dt-nested-rec`.
    /// eikon: which safe mode refuses, so eikon refuses such datatypes when
    /// it makes their sorts.
    ///
    /// @return True if this datatype has nested recursion.
    pub fn hasNestedRecursion(&self) -> bool {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            self.dtype().hasNestedRecursion()
        })
    }

    /// Determine if this Datatype is a null object.
    pub fn isNull(&self) -> bool {
        CVC5_API_TRY_CATCH!({ self.isNullHelper() })
    }

    /// Get a string representation of this datatype.
    pub fn toString(&self) -> String {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            self.dtype().getName()
        })
    }

    /// Get an iterator to the beginning of the constructors of this
    /// datatype.
    pub fn begin(&self) -> Datatype_const_iterator {
        Datatype_const_iterator::new(self.d_nm.clone(), self.d_dtype.as_ref().unwrap(), true)
    }

    /// Get an iterator to the end of the constructors of this datatype.
    pub fn end(&self) -> Datatype_const_iterator {
        Datatype_const_iterator::new(self.d_nm.clone(), self.d_dtype.as_ref().unwrap(), false)
    }

    /// Return constructor for name.
    pub(crate) fn getConstructorForName(&self, name: &str) -> DatatypeConstructor {
        let mut foundCons = false;
        let mut index = 0;
        for i in 0..self.getNumConstructors() {
            if self.dtype().index(i).getName() == name {
                index = i;
                foundCons = true;
                break;
            }
        }
        if !foundCons {
            let mut snames = String::new();
            snames.push_str("{ ");
            for i in 0..self.getNumConstructors() {
                snames.push_str(self.dtype().index(i).getName());
                snames.push(' ');
            }
            snames.push('}');
            CVC5_API_CHECK!(
                foundCons,
                "no constructor ",
                name,
                " for datatype ",
                self.getName(),
                " exists, among ",
                snames
            );
        }
        DatatypeConstructor::new(self.d_nm.clone(), &self.dtype().index(index))
    }

    /// Return selector for name.
    pub(crate) fn getSelectorForName(&self, name: &str) -> DatatypeSelector {
        let mut foundSel = false;
        let mut index = 0;
        let mut sindex = 0;
        for i in 0..self.getNumConstructors() {
            let si = self.dtype().index(i).getSelectorIndexForName(name);
            if si >= 0 {
                sindex = si as usize;
                index = i;
                foundSel = true;
                break;
            }
        }
        if !foundSel {
            CVC5_API_CHECK!(
                foundSel,
                "no selector ",
                name,
                " for datatype ",
                self.getName(),
                " exists"
            );
        }
        DatatypeSelector::new(self.d_nm.clone(), &self.dtype().index(index).index(sindex))
    }

    /// Helper for isNull checks. This prevents calling an API function with
    /// CVC5_API_CHECK_NOT_NULL
    pub(crate) fn isNullHelper(&self) -> bool {
        self.d_dtype.is_none()
    }
}

impl Default for Datatype {
    /// Constructor.
    fn default() -> Datatype {
        Datatype {
            d_nm: None,
            d_dtype: None,
        }
    }
}

impl PartialEq for Datatype {
    /// Equality operator.
    fn eq(&self, dt: &Datatype) -> bool {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK_NOT_NULL!(self);
            match (&self.d_dtype, &dt.d_dtype) {
                (Some(a), Some(b)) => Rc::ptr_eq(a, b),
                _ => false,
            }
        })
    }
}

impl Datatype_const_iterator {
    /// Constructor.
    pub(crate) fn new(
        nm: NodeManagerSharedPtr,
        dtype: &Rc<internal::expr::dtype::DType>,
        begin: bool,
    ) -> Self {
        let mut it = Datatype_const_iterator {
            d_nm: nm,
            d_int_ctors: Some(dtype.clone()),
            d_ctors: Vec::new(),
            d_idx: 0,
        };
        let cons = dtype.getConstructors();
        for c in cons.iter() {
            /* Can not use emplace_back here since constructor is private. */
            it.d_ctors
                .push(DatatypeConstructor::new(it.d_nm.clone(), c));
        }
        it.d_idx = if begin { 0 } else { cons.len() };
        it
    }

    /// Dereference operator.
    pub fn star(&self) -> &DatatypeConstructor {
        &self.d_ctors[self.d_idx]
    }

    /// Increment operator (prefix).
    pub fn inc(&mut self) -> &mut Self {
        self.d_idx += 1;
        self
    }

    /// Increment operator (postfix).
    pub fn inc_post(&mut self) -> Self {
        let it = self.clone();
        self.d_idx += 1;
        it
    }
}

impl PartialEq for Datatype_const_iterator {
    /// Equality operator.
    fn eq(&self, other: &Self) -> bool {
        same_rc(&self.d_int_ctors, &other.d_int_ctors) && self.d_idx == other.d_idx
    }
}

impl Iterator for Datatype_const_iterator {
    type Item = DatatypeConstructor;

    /// eikon: `*it` and then `++it`, until `it` is the datatype's `end()`.
    fn next(&mut self) -> Option<DatatypeConstructor> {
        if self.d_idx >= self.d_ctors.len() {
            return None;
        }
        let c = self.star().clone();
        self.inc();
        Some(c)
    }
}

impl fmt::Display for Datatype {
    /// Serialize a datatype to given stream.
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        out.write_str(&self.toString())
    }
}

/* -------------------------------------------------------------------------- */
/* Grammar                                                                    */
/* -------------------------------------------------------------------------- */

impl Grammar {
    /// Constructor.
    pub(crate) fn new(nm: NodeManagerSharedPtr, sygusVars: &[Term], ntSymbols: &[Term]) -> Grammar {
        Grammar {
            d_nm: nm,
            d_grammar: Some(Rc::new(RefCell::new(
                internal::expr::sygus_grammar::SygusGrammar::new(
                    &Term::termVectorToNodes(sygusVars),
                    &Term::termVectorToNodes(ntSymbols),
                ),
            ))),
        }
    }

    /// Determine if this Grammar is a null object.
    pub fn isNull(&self) -> bool {
        self.d_grammar.is_none()
    }

    fn grammar(&self) -> &RefCell<internal::expr::sygus_grammar::SygusGrammar> {
        self.d_grammar.as_ref().unwrap()
    }

    /// Add `rule` to the set of rules corresponding to `ntSymbol`.
    pub fn addRule(&self, ntSymbol: &Term, rule: &Term) {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK!(
                !self.grammar().borrow().isResolved(),
                "Grammar cannot be modified after passing ",
                "it as an argument to synthFun"
            );
            CVC5_API_CHECK_TERM!(self, ntSymbol);
            CVC5_API_CHECK_TERM!(self, rule);
            CVC5_API_ARG_CHECK_EXPECTED!(
                contains(self.grammar().borrow().getNtSyms(), &ntSymbol.d_node),
                ntSymbol,
                "ntSymbol to be one of the non-terminal symbols given in the ",
                "predeclaration"
            );
            CVC5_API_CHECK!(
                ntSymbol
                    .d_node
                    .getType(None)
                    .isInstanceOf(&rule.d_node.getType(None)),
                "expected ntSymbol and rule to have the same sort"
            );
            self.grammar()
                .borrow_mut()
                .addRule(&ntSymbol.d_node, &rule.d_node);
        })
    }

    /// Add `rules` to the set of rules corresponding to `ntSymbol`.
    pub fn addRules(&self, ntSymbol: &Term, rules: &[Term]) {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK!(
                !self.grammar().borrow().isResolved(),
                "Grammar cannot be modified after passing ",
                "it as an argument to synthFun"
            );
            CVC5_API_CHECK_TERM!(self, ntSymbol);
            CVC5_API_CHECK_TERMS_WITH_SORT!(self, rules, ntSymbol.getSort());
            CVC5_API_ARG_CHECK_EXPECTED!(
                contains(self.grammar().borrow().getNtSyms(), &ntSymbol.d_node),
                ntSymbol,
                "ntSymbol to be one of the non-terminal symbols given in the ",
                "predeclaration"
            );
            self.grammar()
                .borrow_mut()
                .addRules(&ntSymbol.d_node, &Term::termVectorToNodes(rules));
        })
    }

    /// Allow `ntSymbol` to be an arbitrary constant.
    pub fn addAnyConstant(&self, ntSymbol: &Term) {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK!(
                !self.grammar().borrow().isResolved(),
                "Grammar cannot be modified after passing ",
                "it as an argument to synthFun"
            );
            CVC5_API_CHECK_TERM!(self, ntSymbol);
            CVC5_API_ARG_CHECK_EXPECTED!(
                contains(self.grammar().borrow().getNtSyms(), &ntSymbol.d_node),
                ntSymbol,
                "ntSymbol to be one of the non-terminal symbols given in the ",
                "predeclaration"
            );
            self.grammar()
                .borrow_mut()
                .addAnyConstant(&ntSymbol.d_node, &ntSymbol.d_node.getType(None));
        })
    }

    /// Allow `ntSymbol` to be any input variable to corresponding
    /// synth-fun/synth-inv with the same sort as `ntSymbol`.
    pub fn addAnyVariable(&self, ntSymbol: &Term) {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK!(
                !self.grammar().borrow().isResolved(),
                "Grammar cannot be modified after passing ",
                "it as an argument to synthFun"
            );
            CVC5_API_CHECK_TERM!(self, ntSymbol);
            CVC5_API_ARG_CHECK_EXPECTED!(
                contains(self.grammar().borrow().getNtSyms(), &ntSymbol.d_node),
                ntSymbol,
                "ntSymbol to be one of the non-terminal symbols given in the ",
                "predeclaration"
            );
            self.grammar().borrow_mut().addAnyVariable(&ntSymbol.d_node);
        })
    }

    /// Get a string representation of this grammar.
    pub fn toString(&self) -> String {
        CVC5_API_TRY_CATCH!({
            match &self.d_grammar {
                Some(g) if g.borrow().hasRules() => g.borrow().toString(),
                _ => String::new(),
            }
        })
    }

    /// Resolve the grammar, returning the sygus datatype it corresponds to.
    /// eikon: `pub` for its friend `parser::Cmd`, in another package
    /// (docs/porting.md, "The API's objects").
    #[doc(hidden)]
    pub fn resolve(&self) -> Sort {
        CVC5_API_TRY_CATCH!({
            let tn = self.grammar().borrow_mut().resolve(None);
            Sort::new(self.d_nm.clone(), &tn)
        })
    }
}

/// Whether `n` is in `ns`.
fn contains(ns: &[internal::Node], n: &internal::Node) -> bool {
    ns.iter().any(|m| m == n)
}

impl Default for Grammar {
    /// Nullary constructor. Needed for the Cython API.
    fn default() -> Grammar {
        Grammar {
            d_nm: None,
            d_grammar: None,
        }
    }
}

impl Drop for Grammar {
    /// Destructor for bookkeeping purposes.
    fn drop(&mut self) {
        self.d_grammar = None;
    }
}

impl fmt::Display for Grammar {
    /// Serialize a grammar to given stream.
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        out.write_str(&self.toString())
    }
}

impl PartialEq for Grammar {
    /// Equality operator.
    fn eq(&self, grammar: &Grammar) -> bool {
        same_rc(&self.d_grammar, &grammar.d_grammar)
    }
}

/* -------------------------------------------------------------------------- */
/* Options                                                                    */
/* -------------------------------------------------------------------------- */

impl<'a> DriverOptions<'a> {
    /// Constructor.
    pub(crate) fn new(solver: &'a Solver) -> DriverOptions<'a> {
        DriverOptions { d_solver: solver }
    }

    // eikon: the streams of the options in, err and out, which are expert,
    // so that they are the standard streams.

    /// Get the input stream to use.
    pub fn r#in(&self) -> Rc<RefCell<internal::base::istream::stdinstream>> {
        internal::base::istream::cin()
    }

    /// Get the error output stream to use.
    pub fn err(&self) -> Rc<RefCell<internal::base::ostream::stdstream>> {
        internal::base::ostream::cerr()
    }

    /// Get the output stream to use.
    pub fn out(&self) -> Rc<RefCell<internal::base::ostream::stdstream>> {
        internal::base::ostream::cout()
    }
}

/* -------------------------------------------------------------------------- */
/* Statistics                                                                 */
/* -------------------------------------------------------------------------- */

impl StatData {
    fn new(data: StatExportData) -> StatData {
        StatData { data }
    }
}

impl Clone for Stat {
    /// Copy constructor.
    fn clone(&self) -> Stat {
        Stat {
            d_internal: self.d_internal,
            d_default: self.d_default,
            d_data: self
                .d_data
                .as_ref()
                .map(|d| Box::new(StatData::new(d.data.clone()))),
        }
    }
}

impl Stat {
    /// Is this value intended for internal use only?
    pub fn isInternal(&self) -> bool {
        self.d_internal
    }

    /// Does this value hold the default value?
    pub fn isDefault(&self) -> bool {
        self.d_default
    }

    /// Is this value an integer?
    pub fn isInt(&self) -> bool {
        matches!(
            self.d_data.as_deref(),
            Some(StatData {
                data: StatExportData::Int(_)
            })
        )
    }

    /// Return the integer value.
    pub fn getInt(&self) -> i64 {
        CVC5_API_TRY_CATCH!({
            CVC5_API_RECOVERABLE_CHECK!(self.d_data.is_some(), "Stat holds no value");
            CVC5_API_RECOVERABLE_CHECK!(self.isInt(), "expected Stat of type int64_t.");
            match &self.d_data.as_ref().unwrap().data {
                StatExportData::Int(v) => *v,
                _ => Unreachable!(),
            }
        })
    }

    /// Is this value a double?
    pub fn isDouble(&self) -> bool {
        matches!(
            self.d_data.as_deref(),
            Some(StatData {
                data: StatExportData::Double(_)
            })
        )
    }

    /// Return the double value.
    pub fn getDouble(&self) -> f64 {
        CVC5_API_TRY_CATCH!({
            CVC5_API_RECOVERABLE_CHECK!(self.d_data.is_some(), "Stat holds no value");
            CVC5_API_RECOVERABLE_CHECK!(self.isDouble(), "expected Stat of type double.");
            match &self.d_data.as_ref().unwrap().data {
                StatExportData::Double(v) => *v,
                _ => Unreachable!(),
            }
        })
    }

    /// Is this value a string?
    pub fn isString(&self) -> bool {
        matches!(
            self.d_data.as_deref(),
            Some(StatData {
                data: StatExportData::String(_)
            })
        )
    }

    /// Return the string value.
    pub fn getString(&self) -> &String {
        CVC5_API_TRY_CATCH!({
            CVC5_API_RECOVERABLE_CHECK!(self.d_data.is_some(), "Stat holds no value");
            CVC5_API_RECOVERABLE_CHECK!(self.isString(), "expected Stat of type std::string.");
            match &self.d_data.as_ref().unwrap().data {
                StatExportData::String(v) => v,
                _ => Unreachable!(),
            }
        })
    }

    /// Is this value a histogram?
    pub fn isHistogram(&self) -> bool {
        matches!(
            self.d_data.as_deref(),
            Some(StatData {
                data: StatExportData::Histogram(_)
            })
        )
    }

    /// Return the histogram value.
    pub fn getHistogram(&self) -> &HistogramData {
        CVC5_API_TRY_CATCH!({
            CVC5_API_RECOVERABLE_CHECK!(self.d_data.is_some(), "Stat holds no value");
            CVC5_API_RECOVERABLE_CHECK!(self.isHistogram(), "expected Stat of type histogram.");
            match &self.d_data.as_ref().unwrap().data {
                StatExportData::Histogram(v) => v,
                _ => Unreachable!(),
            }
        })
    }

    /// Create a Stat with the given value.
    pub(crate) fn new(internal: bool, defaulted: bool, sd: StatData) -> Stat {
        Stat {
            d_internal: internal,
            d_default: defaulted,
            d_data: Some(Box::new(sd)),
        }
    }

    /// Get a string representation of this statistic value.
    pub fn toString(&self) -> String {
        let mut ss = internal::base::ostream::stringstream::new();
        internal::util::statistics_value::detail::print(
            &mut ss,
            &self.d_data.as_ref().unwrap().data,
        );
        ss.str()
    }
}

impl fmt::Display for Stat {
    /// Print a `Stat` object to an `std::ostream`.
    fn fmt(&self, os: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut out = internal::base::ostream::formatter_stream::new(os);
        internal::util::statistics_value::detail::print(
            &mut out,
            &self.d_data.as_ref().unwrap().data,
        );
        Ok(())
    }
}

impl<'a> Statistics_iterator<'a> {
    /// `operator*`: the entry at this position.
    pub fn star(&self) -> (&'a String, &'a Stat) {
        self.d_base.iter().nth(self.d_it).unwrap()
    }

    /// Increment operator (prefix).
    pub fn inc(&mut self) -> &mut Self {
        loop {
            self.d_it += 1;
            if self.isVisible() {
                break;
            }
        }
        self
    }

    /// Increment operator (postfix).
    pub fn inc_post(&mut self) -> Self {
        let tmp = self.clone();
        self.inc();
        tmp
    }

    /// Decrement operator (prefix).
    pub fn dec(&mut self) -> &mut Self {
        loop {
            self.d_it -= 1;
            if self.isVisible() {
                break;
            }
        }
        self
    }

    /// Decrement operator (postfix).
    pub fn dec_post(&mut self) -> Self {
        let tmp = self.clone();
        self.dec();
        tmp
    }

    fn new(it: usize, base: &'a BaseType, internal: bool, defaulted: bool) -> Self {
        let mut i = Statistics_iterator {
            d_it: it,
            d_base: base,
            d_showInternal: internal,
            d_showDefault: defaulted,
        };
        while !i.isVisible() {
            i.d_it += 1;
        }
        i
    }

    /// Whether the iterator points to a visible entry
    fn isVisible(&self) -> bool {
        if self.d_it == self.d_base.len() {
            return true;
        }
        let (_, s) = self.d_base.iter().nth(self.d_it).unwrap();
        if !self.d_showInternal && s.isInternal() {
            return false;
        }
        if !self.d_showDefault && s.isDefault() {
            return false;
        }
        true
    }
}

impl PartialEq for Statistics_iterator<'_> {
    /// Equality operator.
    fn eq(&self, rhs: &Self) -> bool {
        self.d_it == rhs.d_it
    }
}

impl<'a> Iterator for Statistics_iterator<'a> {
    type Item = (&'a String, &'a Stat);

    /// eikon: `*it` and then `++it`, until `it` is `end()`.
    fn next(&mut self) -> Option<Self::Item> {
        if self.d_it >= self.d_base.len() {
            return None;
        }
        let e = self.star();
        self.inc();
        Some(e)
    }
}

impl Statistics {
    /// Retrieve the statistic with the given name.
    pub fn get(&self, name: &str) -> &Stat {
        CVC5_API_TRY_CATCH!({
            let it = self.d_stats.get(name);
            CVC5_API_RECOVERABLE_CHECK!(
                it.is_some(),
                "no statistic with name \"",
                name,
                "\" exists."
            );
            it.unwrap()
        })
    }

    /// Begin iteration over the statistics values.
    pub fn begin(
        &self,
        internal: Option<bool>,
        defaulted: Option<bool>,
    ) -> Statistics_iterator<'_> {
        Statistics_iterator::new(
            0,
            &self.d_stats,
            internal.unwrap_or(false),
            defaulted.unwrap_or(true),
        )
    }

    /// End iteration
    pub fn end(&self) -> Statistics_iterator<'_> {
        Statistics_iterator::new(self.d_stats.len(), &self.d_stats, false, false)
    }

    /// Creates a new statistics object from the internal registry.
    pub(crate) fn new(reg: &internal::util::statistics_registry::StatisticsRegistry) -> Statistics {
        let mut d_stats = BaseType::new();
        reg.for_each(|name, sv| {
            d_stats.insert(
                name.to_string(),
                Stat::new(
                    sv.d_internal().get(),
                    sv.isDefault(),
                    StatData::new(sv.getViewer()),
                ),
            );
        });
        Statistics { d_stats }
    }

    /// Get a string representation of this statistics object.
    pub fn toString(&self) -> String {
        let mut ss = internal::base::ostream::stringstream::new();
        let mut it = self.begin(Some(true), Some(true));
        while it != self.end() {
            let (name, stat) = it.star();
            stream!(&mut ss, name, " = ", stat, "\n");
            it.inc();
        }
        ss.str()
    }
}

impl fmt::Display for Statistics {
    /// Print a `Statistics` object to an `std::ostream`.
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        out.write_str(&self.toString())
    }
}

/*--------------------------------------------------------------------------- */
/* Proof                                                                      */
/* -------------------------------------------------------------------------- */

impl Proof {
    /// Construct a proof from an internal proof node.
    pub(crate) fn new(
        nm: NodeManagerSharedPtr,
        p: Option<Rc<internal::proof::proof_node::ProofNode>>,
    ) -> Proof {
        Proof {
            d_nm: nm,
            d_proofNode: p,
        }
    }

    /// Determine if this proof is null.
    pub fn isNull(&self) -> bool {
        self.d_proofNode.is_none()
    }

    /// Get the proof rule used by the root step of the proof.
    pub fn getRule(&self) -> ProofRule {
        CVC5_API_TRY_CATCH!({
            match &self.d_proofNode {
                Some(p) => p.getRule(),
                None => ProofRule::UNKNOWN,
            }
        })
    }

    /// Get the proof rewrite rule used by the root step of the proof.
    pub fn getRewriteRule(&self) -> ProofRewriteRule {
        CVC5_API_TRY_CATCH!({
            let pn = self.d_proofNode.as_ref().unwrap();
            CVC5_API_CHECK!(
                pn.getRule() == ProofRule::DSL_REWRITE || pn.getRule() == ProofRule::THEORY_REWRITE,
                "expected `getRule()` to return `DSL_REWRITE` or `THEORY_REWRITE`, ",
                "got ",
                pn.getRule(),
                " instead."
            );
            // eikon: an index that names no ported rule ends here, where
            // cvc5's `static_cast` would make a value of no enumerator.
            ProofRewriteRule::ALL
                [detail::getInteger(&pn.getArguments()[0]).getUnsignedInt() as usize]
        })
    }

    /// Get the annotation identifier of the root step of the proof.
    pub fn getAnnotationId(&self) -> AnnotationId {
        CVC5_API_TRY_CATCH!({
            let pn = self.d_proofNode.as_ref().unwrap();
            CVC5_API_CHECK!(
                pn.getRule() == ProofRule::ANNOTATE,
                "expected `getRule()` to return `ANNOTATE`, got ",
                pn.getRule(),
                " instead."
            );
            // eikon: as in getRewriteRule.
            internal::proof::annotation_id::getAnnotationId(&internal::TNode::from(
                &pn.getArguments()[0],
            ))
            .unwrap()
        })
    }

    /// Get the conclusion of the root step of the proof.
    pub fn getResult(&self) -> Term {
        CVC5_API_TRY_CATCH!({
            match &self.d_proofNode {
                Some(p) => Term::new(self.d_nm.clone(), &p.getResult()),
                None => Term::default(),
            }
        })
    }

    /// Get the premises of the root step of the proof.
    pub fn getChildren(&self) -> Vec<Proof> {
        CVC5_API_TRY_CATCH!({
            match &self.d_proofNode {
                Some(p) => p
                    .getChildren()
                    .into_iter()
                    .map(|c| Proof::new(self.d_nm.clone(), Some(c)))
                    .collect(),
                None => Vec::new(),
            }
        })
    }

    /// Get the arguments of the root step of the proof as a vector of terms.
    pub fn getArguments(&self) -> Vec<Term> {
        CVC5_API_TRY_CATCH!({
            match &self.d_proofNode {
                Some(p) => p
                    .getArguments()
                    .iter()
                    .map(|a| Term::new(self.d_nm.clone(), a))
                    .collect(),
                None => Vec::new(),
            }
        })
    }

    /// Get the argument at index `i` of the root step of the proof as a
    /// string, as it is printed in proofs.
    pub fn getArgumentToString(&self, i: usize) -> String {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK!(
                self.d_proofNode
                    .as_ref()
                    .is_some_and(|p| i < p.getArguments().len()),
                "index out of bound"
            );
            use internal::proof::proof_node_to_sexpr::ProofNodeToSExpr;
            let pn = self.d_proofNode.as_ref().unwrap();
            let args = pn.getArguments();
            let mut pnts = ProofNodeToSExpr::new(self.d_nm.as_ref().unwrap());
            let f = ProofNodeToSExpr::getArgumentFormat(pn.getRule(), &args, i);
            pnts.getArgument(&args[i], f).toString()
        })
    }
}

impl PartialEq for Proof {
    /// Equality operator.
    fn eq(&self, p: &Proof) -> bool {
        same_rc(&self.d_proofNode, &p.d_proofNode)
    }
}

/* -------------------------------------------------------------------------- */
/* TermManager                                                                */
/* -------------------------------------------------------------------------- */

impl TermManager {
    /// Constructor.
    pub fn new() -> TermManager {
        let mut tm = TermManager {
            d_nm: internal::NodeManager::new(),
            d_stats: None,
            d_statsReg: None,
        };
        if internal::base::configuration::configuration::isStatisticsBuild() {
            tm.d_statsReg = Some(Rc::new(
                internal::util::statistics_registry::StatisticsRegistry::new(None, None, None),
            ));
            tm.resetStatistics();
        }
        tm
    }

    /// eikon: `d_nm` as the node manager a term, sort or operator of this
    /// term manager holds.
    pub(crate) fn nm(&self) -> NodeManagerSharedPtr {
        Some(self.d_nm.clone())
    }

    /// Get a snapshot of the current state of the statistic values of this
    /// term manager.
    pub fn getStatistics(&self) -> Statistics {
        Statistics::new(self.d_statsReg.as_ref().unwrap())
    }

    // eikon: `printStatisticsSafe` is not ported yet (include/cvc5/cvc5.rs).

    /* Helpers and private functions                                          */
    /* ---------------------------------------------------------------------- */

    /// Increment the term stats counter.
    pub(crate) fn increment_term_stats(&self, kind: Kind) {
        if internal::base::configuration::configuration::isStatisticsBuild() {
            self.d_stats.as_ref().unwrap().d_terms.add(kind);
        }
    }

    /// Increment the vars stats (if 'is_var') or consts stats counter.
    pub(crate) fn increment_vars_consts_stats(&self, r#type: &internal::TypeNode, is_var: bool) {
        if internal::base::configuration::configuration::isStatisticsBuild() {
            let tc = if r#type.getKind() == internal::Kind::TYPE_CONSTANT {
                *r#type.getConst::<internal::TypeConstant>()
            } else {
                internal::TypeConstant::LAST_TYPE
            };
            if is_var {
                self.d_stats.as_ref().unwrap().d_vars.add(tc);
            } else {
                self.d_stats.as_ref().unwrap().d_consts.add(tc);
            }
        }
    }

    /// Reset the API statistics.
    fn resetStatistics(&mut self) {
        let reg = self.d_statsReg.as_ref().unwrap();
        self.d_stats = Some(Rc::new(APIStatistics {
            d_consts: reg.registerHistogram::<internal::TypeConstant>("cvc5::CONSTANT", None),
            d_vars: reg.registerHistogram::<internal::TypeConstant>("cvc5::VARIABLE", None),
            d_terms: reg.registerHistogram::<Kind>("cvc5::TERM", None),
        }));
    }

    /// Check whether `kind` is a kind of an operator-style term with
    /// `nchildren` children.
    pub(crate) fn checkMkTerm(&self, kind: Kind, nchildren: u32) {
        CVC5_API_KIND_CHECK!(kind);
        Assert!(isDefinedIntKind(extToIntKind(kind)));
        let mk = internal::kind::metaKindOf(extToIntKind(kind));
        CVC5_API_KIND_CHECK_EXPECTED!(
            mk == internal::kind::MetaKind::PARAMETERIZED
                || mk == internal::kind::MetaKind::OPERATOR,
            kind,
            "Only operator-style terms are created with mkTerm(), ",
            "to create variables, constants and values see mkVar(), mkConst() ",
            "and the respective theory-specific functions to create values, ",
            "e.g., mkBitVector()."
        );
        CVC5_API_KIND_CHECK_EXPECTED!(
            nchildren >= minArity(kind) && nchildren <= maxArity(kind),
            kind,
            "Terms with kind ",
            kind.to_string(),
            " must have at least ",
            minArity(kind),
            " children and at most ",
            maxArity(kind),
            " children (the one under construction has ",
            nchildren,
            ")"
        );
    }

    /// Check whether string s is a valid decimal integer.
    pub(crate) fn isValidInteger(&self, s: &str) -> bool {
        let s = s.as_bytes();
        if s.is_empty() {
            // string should not be empty
            return false;
        }

        let mut index = 0;
        if s[index] == b'-' {
            if s.len() == 1 {
                // negative integers should contain at least one digit
                return false;
            }
            index = 1;
        }

        if s[index] == b'0' && s.len() > (index + 1) {
            // From SMT-Lib 2.6: A <numeral> is the digit 0 or a non-empty sequence of
            // digits not starting with 0. So integers like 001, 000 are not allowed
            return false;
        }

        // all remaining characters should be decimal digits
        s[index..].iter().all(|c| c.is_ascii_digit())
    }

    // This helpers are split out to avoid nested API calls (problematic with API
    // tracing).

    /// Helper for mk-functions that call d_nm->mkVar().
    pub(crate) fn mkVarHelper(
        &self,
        r#type: &internal::TypeNode,
        symbol: Option<&str>,
    ) -> internal::Node {
        let res = match symbol {
            Some(s) => internal::NodeManager::mkBoundVar(s, r#type),
            None => internal::NodeManager::mkBoundVar_type(r#type),
        };
        let _ = res.getType(Some(true)); /* kick off type checking */
        self.increment_vars_consts_stats(r#type, true);
        res
    }

    /// Helper for mkConst, which also is used by the solver.
    pub(crate) fn mkConstHelper(
        &self,
        r#type: &internal::TypeNode,
        symbol: Option<&str>,
        fresh: Option<bool>,
    ) -> internal::Node {
        let fresh = fresh.unwrap_or(true);
        Assert!(fresh || symbol.is_some());
        let res = match symbol {
            Some(s) => self.d_nm.mkVar(s, r#type, Some(fresh)),
            None => internal::NodeManager::mkVar_type(r#type),
        };
        let _ = res.getType(Some(true)); /* kick off type checking */
        self.increment_vars_consts_stats(r#type, false);
        res
    }

    /// Helper for creating operators.
    fn mkOpHelper<T: internal::expr::node_manager::MkConstKind>(&self, kind: Kind, t: &T) -> Op {
        let res = self.d_nm.mkConst_kind(s_op_kinds[&kind], t);
        let _ = res.getType(Some(true)); /* kick off type checking */
        Op::new_node(self.nm(), kind, &res)
    }

    /// Helper for mk-functions that call d_nm->mkConst().
    pub(crate) fn mkValHelper<T: internal::expr::node_manager::MkConst>(
        nm: &NodeManagerSharedPtr,
        t: &T,
    ) -> Term {
        let res = nm.as_ref().unwrap().mkConst(t);
        let _ = res.getType(Some(true)); /* kick off type checking */
        Term::new(nm.clone(), &res)
    }

    /// Helper for making rational values.
    pub(crate) fn mkRationalValHelper(
        nm: &NodeManagerSharedPtr,
        r: &internal::Rational,
        isInt: bool,
    ) -> Term {
        let m = nm.as_ref().unwrap();
        let res = if isInt {
            m.mkConstInt(r)
        } else {
            m.mkConstReal(r)
        };
        let _ = res.getType(Some(true)); /* kick off type checking */
        Term::new(nm.clone(), &res)
    }

    /// Helper for mkReal functions that take a string as argument.
    pub(crate) fn mkRealOrIntegerFromStrHelper(&self, s: &str, isInt: Option<bool>) -> Term {
        let isInt = isInt.unwrap_or(true);
        let r = catch(|| {
            let r;
            if let Some(spos) = s.find('/') {
                // Ensure the denominator contains a non-zero digit. We catch this here to
                // avoid a floating point exception in GMP. This exception will be caught
                // and given the standard error message below.
                if s[spos + 1..].bytes().all(|c| c == b'0') {
                    throw!(internal::base::stdexcept::invalid_argument::new(
                        "Zero denominator encountered"
                    ));
                }
                r = internal::Rational::new_str(s, None);
            } else {
                r = internal::Rational::fromDecimal(s);
            }
            TermManager::mkRationalValHelper(&self.nm(), &r, isInt)
        });
        match r {
            Ok(t) => t,
            Err(e) if e.is::<internal::base::stdexcept::invalid_argument>() => {
                /* Catch to throw with a more meaningful error message. To be caught in
                 * enclosing CVC5_API_TRY_CATCH_* block to throw CVC5ApiException. */
                let mut message = internal::base::ostream::stringstream::new();
                stream!(
                    &mut message,
                    "cannot construct Real or Int from string argument '",
                    s,
                    "'"
                );
                throw!(internal::base::stdexcept::invalid_argument::new(
                    message.str()
                ))
            }
            Err(e) => rethrow(e),
        }
    }

    /// Helper for mkBitVector functions that take a string and a size as
    /// arguments.
    ///
    /// eikon: cvc5 also declares `mkBVFromStrHelper(const std::string& s,
    /// uint32_t base)` and `mkCharFromStrHelper`, which it defines nowhere.
    pub(crate) fn mkBVFromStrHelper(&self, size: u32, s: &str, base: u32) -> Term {
        CVC5_API_ARG_CHECK_EXPECTED!(size > 0, size, "a bit-width > 0");
        CVC5_API_ARG_CHECK_EXPECTED!(!s.is_empty(), s, "a non-empty string");
        CVC5_API_ARG_CHECK_EXPECTED!(
            base == 2 || base == 10 || base == 16,
            base,
            "base 2, 10, or 16"
        );

        let val = internal::Integer::new_str(s, Some(base));

        if val.strictlyNegative() {
            CVC5_API_CHECK!(
                val >= -internal::Integer::new(2).pow(size - 1),
                "overflow in bit-vector construction (specified bit-vector size ",
                size,
                " too small to hold value ",
                s,
                ")"
            );
        } else {
            CVC5_API_CHECK!(
                val.modByPow2(size) == val,
                "overflow in bit-vector construction (specified bit-vector size ",
                size,
                " too small to hold value ",
                s,
                ")"
            );
        }
        TermManager::mkValHelper(&self.nm(), &internal::BitVector::new(size, val))
    }

    /// Helper for mkBitVector functions that take an integer as argument.
    pub(crate) fn mkBVFromIntHelper(&self, size: u32, val: u64) -> Term {
        CVC5_API_ARG_CHECK_EXPECTED!(size > 0, size, "a bit-width > 0");
        TermManager::mkValHelper(&self.nm(), &internal::BitVector::new(size, val))
    }

    /// Helper for functions that create tuple sorts.
    pub(crate) fn mkTupleSortHelper(&self, sorts: &[Sort]) -> Sort {
        // Note: Sorts are checked in the caller to avoid double checks
        let typeNodes = Sort::sortVectorToTypeNodes(sorts);
        Sort::new(self.nm(), &self.d_nm.mkTupleType(&typeNodes))
    }

    /// Create a term of kind `kind` without children.
    ///
    /// eikon: `PI` and `SEP_EMP` are kinds safe mode excludes
    /// (src/api/cpp/cvc5_kind.rs).
    pub(crate) fn mkTermFromKind(&self, kind: Kind) -> Term {
        CVC5_API_KIND_CHECK_EXPECTED!(
            kind == Kind::REGEXP_NONE || kind == Kind::REGEXP_ALL || kind == Kind::REGEXP_ALLCHAR,
            kind,
            "REGEXP_NONE, REGEXP_ALL or REGEXP_ALLCHAR"
        );
        let k = extToIntKind(kind);
        Assert!(isDefinedIntKind(k));
        let res = self.d_nm.mkNode(k, Vec::<internal::Node>::new());
        let _ = res.getType(Some(true)); /* kick off type checking */
        Term::new(self.nm(), &res)
    }

    /// Create n-ary term of given kind.
    pub(crate) fn mkTermHelper(&self, kind: Kind, children: &[Term]) -> Term {
        // Note: Kind and children are checked in the caller to avoid double checks
        if children.is_empty() {
            return self.mkTermFromKind(kind);
        }
        let echildren = Term::termVectorToNodes(children);
        let k = extToIntKind(kind);
        let res;
        if echildren.len() > 2 {
            if kind == Kind::INTS_DIVISION
                || kind == Kind::XOR
                || kind == Kind::SUB
                || kind == Kind::DIVISION
                || kind == Kind::HO_APPLY
                || kind == Kind::REGEXP_DIFF
                || kind == Kind::SET_UNION
                || kind == Kind::SET_INTER
                || kind == Kind::SET_MINUS
            {
                // left-associative, but cvc5 internally only supports 2 args
                res = self.d_nm.mkLeftAssociative(k, &echildren);
            } else if kind == Kind::IMPLIES || kind == Kind::SET_INSERT {
                // right-associative, but cvc5 internally only supports 2 args
                res = self.d_nm.mkRightAssociative(k, &echildren);
            } else if kind == Kind::EQUAL
                || kind == Kind::LT
                || kind == Kind::GT
                || kind == Kind::LEQ
                || kind == Kind::GEQ
            {
                // "chainable", but cvc5 internally only supports 2 args
                res = self.d_nm.mkChain(k, &echildren);
            } else if internal::kind::isAssociative(k) {
                // mkAssociative has special treatment for associative operators with lots
                // of children
                res = self.d_nm.mkAssociative(k, &echildren);
            } else {
                // default case, must check kind
                self.checkMkTerm(kind, children.len() as u32);
                res = self.d_nm.mkNode(k, &echildren);
            }
        } else if internal::kind::isAssociative(k) {
            // associative case, same as above
            self.checkMkTerm(kind, children.len() as u32);
            res = self.d_nm.mkAssociative(k, &echildren);
        } else {
            // default case, same as above
            self.checkMkTerm(kind, children.len() as u32);
            // make the term
            res = self.d_nm.mkNode(k, &echildren);
        }

        let _ = res.getType(Some(true)); /* kick off type checking */
        Term::new(self.nm(), &res)
    }

    /// Create n-ary term of given kind from a given operator.
    pub(crate) fn mkTermHelper_op(&self, op: &Op, children: &[Term]) -> Term {
        if !op.isIndexedHelper() {
            return self.mkTermHelper(op.d_kind, children);
        }

        // Note: Op and children are checked in the caller to avoid double checks
        self.checkMkTerm(op.d_kind, children.len() as u32);

        let int_kind = extToIntKind(op.d_kind);
        let echildren = Term::termVectorToNodes(children);

        let mut nb = internal::NodeBuilder::new(&self.d_nm, Some(int_kind));
        nb.append(&*op.d_node);
        nb.append(&echildren);
        let res = nb.constructNode();

        let _ = res.getType(Some(true)); /* kick off type checking */
        Term::new(self.nm(), &res)
    }

    /* Sorts ---------------------------------------------------------------- */

    /// Get the Boolean sort.
    pub fn getBooleanSort(&self) -> Sort {
        CVC5_API_TRY_CATCH!({ Sort::new(self.nm(), &self.d_nm.booleanType()) })
    }

    /// Get the Integer sort.
    pub fn getIntegerSort(&self) -> Sort {
        CVC5_API_TRY_CATCH!({ Sort::new(self.nm(), &self.d_nm.integerType()) })
    }

    /// Get the Real sort.
    pub fn getRealSort(&self) -> Sort {
        CVC5_API_TRY_CATCH!({ Sort::new(self.nm(), &self.d_nm.realType()) })
    }

    /// Get the regular expression sort.
    pub fn getRegExpSort(&self) -> Sort {
        CVC5_API_TRY_CATCH!({ Sort::new(self.nm(), &self.d_nm.regExpType()) })
    }

    /// Get the string sort.
    pub fn getStringSort(&self) -> Sort {
        CVC5_API_TRY_CATCH!({ Sort::new(self.nm(), &self.d_nm.stringType()) })
    }

    /// Create an array sort.
    pub fn mkArraySort(&self, indexSort: &Sort, elemSort: &Sort) -> Sort {
        CVC5_API_TRY_CATCH!({
            CVC5_API_TM_CHECK_SORT!(self, indexSort);
            CVC5_API_TM_CHECK_SORT!(self, elemSort);
            Sort::new(
                self.nm(),
                &internal::NodeManager::mkArrayType(&indexSort.d_type, &elemSort.d_type),
            )
        })
    }

    /// Create a bit-vector sort.
    pub fn mkBitVectorSort(&self, size: u32) -> Sort {
        CVC5_API_TRY_CATCH!({
            CVC5_API_ARG_CHECK_EXPECTED!(size > 0, size, "size > 0");
            Sort::new(self.nm(), &self.d_nm.mkBitVectorType(size))
        })
    }

    /// Create a datatype sort.
    pub fn mkDatatypeSort(&self, dtypedecl: &DatatypeDecl) -> Sort {
        CVC5_API_TRY_CATCH!({
            CVC5_API_TM_CHECK_DTDECL!(self, dtypedecl);
            let res = Sort::new(
                self.nm(),
                &self.d_nm.mkDatatypeType(dtypedecl.getDatatype()),
            );
            let dt = res.getDatatype();
            // eikon: no codatatypes (DatatypeDecl::new).
            CVC5_API_CHECK!(
                dt.dtype().isWellFounded(),
                "Datatype sort ",
                dt.dtype().getName() + " is not well-founded"
            );
            CVC5_API_CHECK!(
                dt.dtype().isRegular(),
                "Datatype sort ",
                dt.dtype().getName() + " is not regular"
            );
            // eikon: refuses a nested-recursive datatype here, where cvc5
            // refuses one only when a term of it reaches the datatypes solver
            // (docs/cvc5-changes.md, "Nested-recursive datatypes get past safe
            // mode"); `--dt-nested-rec` is expert, so false in safe mode.
            CVC5_API_CHECK!(
                !dt.dtype().hasNestedRecursion(),
                "Cannot handle nested-recursive datatype ",
                dt.dtype().getName()
            );
            res
        })
    }

    /// Create a vector of datatype sorts.
    pub fn mkDatatypeSorts(&self, dtypedecls: &[DatatypeDecl]) -> Vec<Sort> {
        CVC5_API_TM_CHECK_DTDECLS!(self, dtypedecls);
        CVC5_API_TRY_CATCH!({
            let datatypes: Vec<internal::expr::dtype::DType> =
                dtypedecls.iter().map(|d| d.getDatatype().clone()).collect();
            let dtypes = self.d_nm.mkMutualDatatypeTypes(&datatypes);
            let res = Sort::typeNodeVectorToSorts(&self.nm(), &dtypes);
            for r in res.iter() {
                let dt = r.getDatatype();
                // eikon: no codatatypes (DatatypeDecl::new).
                CVC5_API_CHECK!(
                    dt.dtype().isWellFounded(),
                    "Datatype sort ",
                    dt.dtype().getName() + " is not well-founded"
                );
                CVC5_API_CHECK!(
                    dt.dtype().isRegular(),
                    "Datatype sort ",
                    dt.dtype().getName() + " is not regular"
                );
                // eikon: as in mkDatatypeSort.
                CVC5_API_CHECK!(
                    !dt.dtype().hasNestedRecursion(),
                    "Cannot handle nested-recursive datatype ",
                    dt.dtype().getName()
                );
            }
            res
        })
    }

    /// Create function sort.
    pub fn mkFunctionSort(&self, sorts: &[Sort], codomain: &Sort) -> Sort {
        CVC5_API_TRY_CATCH!({
            CVC5_API_ARG_SIZE_CHECK_EXPECTED!(
                !sorts.is_empty(),
                sorts,
                "at least one parameter sort for function sort"
            );
            CVC5_API_TM_CHECK_DOMAIN_SORTS!(self, sorts);
            CVC5_API_TM_CHECK_CODOMAIN_SORT!(self, codomain);
            let argTypes = Sort::sortVectorToTypeNodes(sorts);
            Sort::new(
                self.nm(),
                &self.d_nm.mkFunctionType_args(&argTypes, &codomain.d_type),
            )
        })
    }

    /// Create a skolem.
    pub fn mkSkolem(&self, id: SkolemId, indices: &[Term]) -> Term {
        CVC5_API_TRY_CATCH!({
            let sm = self.d_nm.getSkolemManager();
            CVC5_API_CHECK!(
                indices.len() == sm.getNumIndicesForSkolemId(id),
                "invalid number of indices, expected ",
                sm.getNumIndicesForSkolemId(id),
                " got ",
                indices.len()
            );
            // iterate over indices and convert the Terms to Nodes
            let mut nodeIndices = Term::termVectorToNodes(indices);
            // automatically sort if a commutative skolem
            if internal::expr::skolem_manager::SkolemManager::isCommutativeSkolemId(id) {
                nodeIndices.sort();
            }
            let res = sm.mkSkolemFunction_cacheVals(id, &nodeIndices);
            Term::new(self.nm(), &res)
        })
    }

    /// Get the number of indices for a skolem id.
    pub fn getNumIndicesForSkolemId(&self, id: SkolemId) -> usize {
        CVC5_API_TRY_CATCH!({ self.d_nm.getSkolemManager().getNumIndicesForSkolemId(id) })
    }

    /// Create a sort parameter.
    pub fn mkParamSort(&self, symbol: Option<&str>) -> Sort {
        CVC5_API_TRY_CATCH!({
            let tn = match symbol {
                Some(s) => self.d_nm.mkSort_name(s, None),
                None => self.d_nm.mkSort(),
            };
            Sort::new(self.nm(), &tn)
        })
    }

    /// Create a predicate sort.
    pub fn mkPredicateSort(&self, sorts: &[Sort]) -> Sort {
        CVC5_API_TRY_CATCH!({
            CVC5_API_ARG_SIZE_CHECK_EXPECTED!(
                !sorts.is_empty(),
                sorts,
                "at least one parameter sort for predicate sort"
            );
            CVC5_API_TM_CHECK_DOMAIN_SORTS!(self, sorts);
            Sort::new(
                self.nm(),
                &self
                    .d_nm
                    .mkPredicateType(&Sort::sortVectorToTypeNodes(sorts)),
            )
        })
    }

    /// Create a record sort
    pub fn mkRecordSort(&self, fields: &[(std::string::String, Sort)]) -> Sort {
        CVC5_API_TRY_CATCH!({
            let mut f = Vec::new();
            for (i, p) in fields.iter().enumerate() {
                CVC5_API_TM_CHECK_SORT_AT_INDEX!(self, p.1, fields, i);
                f.push((p.0.clone(), (*p.1.d_type).clone()));
            }
            Sort::new(self.nm(), &self.d_nm.mkRecordType(&f))
        })
    }

    /// Create a set sort.
    pub fn mkSetSort(&self, elemSort: &Sort) -> Sort {
        CVC5_API_TRY_CATCH!({
            CVC5_API_TM_CHECK_SORT!(self, elemSort);
            Sort::new(self.nm(), &self.d_nm.mkSetType(&elemSort.d_type))
        })
    }

    /// Create a sequence sort.
    pub fn mkSequenceSort(&self, elemSort: &Sort) -> Sort {
        CVC5_API_TRY_CATCH!({
            CVC5_API_TM_CHECK_SORT!(self, elemSort);
            Sort::new(self.nm(), &self.d_nm.mkSequenceType(&elemSort.d_type))
        })
    }

    /// Create an abstract sort. An abstract sort represents a sort for a given
    /// kind whose parameters and arguments are unspecified.
    pub fn mkAbstractSort(&self, k: SortKind) -> Sort {
        CVC5_API_TRY_CATCH!({
            let ik = extToIntSortKind(k);
            CVC5_API_CHECK!(
                internal::NodeManager::isSortKindAbstractable(ik),
                "cannot construct abstract type for kind ",
                k
            );
            Sort::new(self.nm(), &self.d_nm.mkAbstractType(ik))
        })
    }

    /// Create an uninterpreted sort.
    pub fn mkUninterpretedSort(&self, symbol: Option<&str>) -> Sort {
        CVC5_API_TRY_CATCH!({
            let tn = match symbol {
                Some(s) => self.d_nm.mkSort_name(s, None),
                None => self.d_nm.mkSort(),
            };
            Sort::new(self.nm(), &tn)
        })
    }

    /// Create an unresolved datatype sort.
    pub fn mkUnresolvedDatatypeSort(&self, symbol: &str, arity: Option<usize>) -> Sort {
        CVC5_API_TRY_CATCH!({
            Sort::new(
                self.nm(),
                &self
                    .d_nm
                    .mkUnresolvedDatatypeSort(symbol, Some(arity.unwrap_or(0))),
            )
        })
    }

    /// Create an uninterpreted sort constructor sort.
    pub fn mkUninterpretedSortConstructorSort(&self, arity: usize, symbol: Option<&str>) -> Sort {
        CVC5_API_TRY_CATCH!({
            CVC5_API_ARG_CHECK_EXPECTED!(arity > 0, arity, "an arity > 0");
            Sort::new(
                self.nm(),
                &self
                    .d_nm
                    .mkSortConstructor(symbol.unwrap_or(""), arity, None),
            )
        })
    }

    /// Create a tuple sort.
    pub fn mkTupleSort(&self, sorts: &[Sort]) -> Sort {
        CVC5_API_TRY_CATCH!({
            CVC5_API_TM_CHECK_DOMAIN_SORTS!(self, sorts);
            self.mkTupleSortHelper(sorts)
        })
    }

    /* Terms ---------------------------------------------------------------- */

    /// Create n-ary term of given kind.
    pub fn mkTerm(&self, kind: Kind, children: &[Term]) -> Term {
        CVC5_API_TRY_CATCH!({
            CVC5_API_KIND_CHECK!(kind);
            CVC5_API_TM_CHECK_TERMS!(self, children);
            let res = self.mkTermHelper(kind, children);
            self.increment_term_stats(kind);
            res
        })
    }

    /// Create n-ary term of given kind from a given operator.
    pub fn mkTerm_op(&self, op: &Op, children: &[Term]) -> Term {
        CVC5_API_TRY_CATCH!({
            CVC5_API_TM_CHECK_OP!(self, op);
            CVC5_API_TM_CHECK_TERMS!(self, children);
            let res = self.mkTermHelper_op(op, children);
            self.increment_term_stats(op.getKind());
            res
        })
    }

    /* Operators ------------------------------------------------------------ */

    /// Create operator of Kind:
    /// - BITVECTOR_EXTRACT
    /// - BITVECTOR_REPEAT
    /// - BITVECTOR_ROTATE_LEFT
    /// - BITVECTOR_ROTATE_RIGHT
    /// - BITVECTOR_SIGN_EXTEND
    /// - BITVECTOR_ZERO_EXTEND
    /// - DIVISIBLE
    /// - INT_TO_BITVECTOR
    /// - REGEXP_LOOP
    /// - REGEXP_REPEAT
    /// - TUPLE_PROJECT
    ///
    /// eikon: also `mkOp(Kind, const std::initializer_list<uint32_t>&)`.
    pub fn mkOp(&self, kind: Kind, args: &[u32]) -> Op {
        CVC5_API_TRY_CATCH!({
            CVC5_API_KIND_CHECK!(kind);
            let nargs = args.len();

            let res = match kind {
                Kind::BITVECTOR_EXTRACT => {
                    CVC5_API_OP_CHECK_ARITY!(nargs, 2, kind);
                    self.mkOpHelper(kind, &internal::BitVectorExtract::new(args[0], args[1]))
                }
                Kind::BITVECTOR_REPEAT => {
                    CVC5_API_OP_CHECK_ARITY!(nargs, 1, kind);
                    self.mkOpHelper(kind, &internal::BitVectorRepeat::new(args[0]))
                }
                Kind::BITVECTOR_ROTATE_LEFT => {
                    CVC5_API_OP_CHECK_ARITY!(nargs, 1, kind);
                    self.mkOpHelper(kind, &internal::BitVectorRotateLeft::new(args[0]))
                }
                Kind::BITVECTOR_ROTATE_RIGHT => {
                    CVC5_API_OP_CHECK_ARITY!(nargs, 1, kind);
                    self.mkOpHelper(kind, &internal::BitVectorRotateRight::new(args[0]))
                }
                Kind::BITVECTOR_SIGN_EXTEND => {
                    CVC5_API_OP_CHECK_ARITY!(nargs, 1, kind);
                    self.mkOpHelper(kind, &internal::BitVectorSignExtend::new(args[0]))
                }
                Kind::BITVECTOR_ZERO_EXTEND => {
                    CVC5_API_OP_CHECK_ARITY!(nargs, 1, kind);
                    self.mkOpHelper(kind, &internal::BitVectorZeroExtend::new(args[0]))
                }
                Kind::BITVECTOR_BIT => {
                    CVC5_API_OP_CHECK_ARITY!(nargs, 1, kind);
                    self.mkOpHelper(kind, &internal::BitVectorBit::new(args[0]))
                }
                Kind::DIVISIBLE => {
                    CVC5_API_OP_CHECK_ARITY!(nargs, 1, kind);
                    CVC5_API_CHECK_OP_INDEX!(args[0] != 0, args, 0, "a value != 0");
                    self.mkOpHelper(
                        kind,
                        &internal::Divisible::new(&internal::Integer::from(args[0])),
                    )
                }
                Kind::INT_TO_BITVECTOR => {
                    CVC5_API_OP_CHECK_ARITY!(nargs, 1, kind);
                    self.mkOpHelper(kind, &internal::IntToBitVector::new(args[0]))
                }
                Kind::REGEXP_REPEAT => {
                    CVC5_API_OP_CHECK_ARITY!(nargs, 1, kind);
                    self.mkOpHelper(kind, &internal::RegExpRepeat::new(args[0]))
                }
                Kind::REGEXP_LOOP => {
                    CVC5_API_OP_CHECK_ARITY!(nargs, 2, kind);
                    self.mkOpHelper(kind, &internal::RegExpLoop::new(args[0], args[1]))
                }
                Kind::TUPLE_PROJECT => {
                    self.mkOpHelper(kind, &internal::ProjectOp::new(args.to_vec()))
                }
                _ => {
                    if nargs == 0 {
                        CVC5_API_CHECK!(
                            !s_indexed_kinds.contains(&kind),
                            "expected a kind for a non-indexed operator."
                        );
                        return Op::new(self.nm(), kind);
                    } else {
                        CVC5_API_KIND_CHECK_EXPECTED!(
                            false,
                            kind,
                            "operator kind with ",
                            nargs,
                            " uint32_t arguments"
                        );
                        Unreachable!()
                    }
                }
            };
            Assert!(!res.isNull());
            res
        })
    }

    /// Create operator of kind:
    /// - DIVISIBLE (to support arbitrary precision integers)
    pub fn mkOp_str(&self, kind: Kind, arg: &str) -> Op {
        CVC5_API_TRY_CATCH!({
            CVC5_API_KIND_CHECK!(kind);
            CVC5_API_KIND_CHECK_EXPECTED!(kind == Kind::DIVISIBLE, kind, "DIVISIBLE");
            self.mkOpHelper(
                kind,
                &internal::Divisible::new(&internal::Integer::new_str(arg, None)),
            )
        })
    }

    /* Constants, Values and Special Terms ---------------------------------- */

    /// Create a Boolean true constant.
    pub fn mkTrue(&self) -> Term {
        CVC5_API_TRY_CATCH!({ Term::new(self.nm(), &self.d_nm.mkConst(&true)) })
    }

    /// Create a Boolean false constant.
    pub fn mkFalse(&self) -> Term {
        CVC5_API_TRY_CATCH!({ Term::new(self.nm(), &self.d_nm.mkConst(&false)) })
    }

    /// Create a Boolean constant.
    pub fn mkBoolean(&self, val: bool) -> Term {
        CVC5_API_TRY_CATCH!({ Term::new(self.nm(), &self.d_nm.mkConst(&val)) })
    }

    /// Create an integer constant from a string.
    pub fn mkInteger(&self, s: &str) -> Term {
        CVC5_API_TRY_CATCH!({
            CVC5_API_ARG_CHECK_EXPECTED!(self.isValidInteger(s), s, "an integer ");
            let res = self.mkRealOrIntegerFromStrHelper(s, None);
            CVC5_API_ARG_CHECK_EXPECTED!(
                CVC5_EQUAL!(res.getSort(), self.getIntegerSort()),
                s,
                "a string representing an integer"
            );
            res
        })
    }

    /// Create an integer constant from a c++ int.
    pub fn mkInteger_i64(&self, val: i64) -> Term {
        CVC5_API_TRY_CATCH!({
            let res =
                TermManager::mkRationalValHelper(&self.nm(), &internal::Rational::from(val), true);
            AssertEqual!(res.getSort(), self.getIntegerSort());
            res
        })
    }

    /// Create a real constant from a string.
    pub fn mkReal(&self, s: &str) -> Term {
        CVC5_API_TRY_CATCH!({ self.mkRealOrIntegerFromStrHelper(s, Some(false)) })
    }

    /// Create a real constant from an integer.
    pub fn mkReal_i64(&self, val: i64) -> Term {
        CVC5_API_TRY_CATCH!({
            TermManager::mkRationalValHelper(&self.nm(), &internal::Rational::from(val), false)
        })
    }

    /// Create a real constant from a rational.
    pub fn mkReal_frac(&self, num: i64, den: i64) -> Term {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK!(den != 0, "invalid denominator '", den, "'");
            TermManager::mkRationalValHelper(
                &self.nm(),
                &internal::Rational::new_frac(num, den),
                false,
            )
        })
    }

    /// Create a regular expression all (re.all) term.
    pub fn mkRegexpAll(&self) -> Term {
        CVC5_API_TRY_CATCH!({
            let res = self
                .d_nm
                .mkNode(internal::Kind::REGEXP_ALL, Vec::<internal::Node>::new());
            let _ = res.getType(Some(true)); /* kick off type checking */
            Term::new(self.nm(), &res)
        })
    }

    /// Create a regular expression none (re.none) term.
    pub fn mkRegexpNone(&self) -> Term {
        CVC5_API_TRY_CATCH!({
            let res = self
                .d_nm
                .mkNode(internal::Kind::REGEXP_NONE, Vec::<internal::Node>::new());
            let _ = res.getType(Some(true)); /* kick off type checking */
            Term::new(self.nm(), &res)
        })
    }

    /// Create a regular expression allchar (re.allchar) term.
    pub fn mkRegexpAllchar(&self) -> Term {
        CVC5_API_TRY_CATCH!({
            let res = self
                .d_nm
                .mkNode(internal::Kind::REGEXP_ALLCHAR, Vec::<internal::Node>::new());
            let _ = res.getType(Some(true)); /* kick off type checking */
            Term::new(self.nm(), &res)
        })
    }

    /// Create a constant representing an empty set of the given sort.
    pub fn mkEmptySet(&self, sort: &Sort) -> Term {
        CVC5_API_TRY_CATCH!({
            CVC5_API_TM_CHECK_SORT!(self, sort);
            CVC5_API_ARG_CHECK_EXPECTED!(sort.isSet(), sort, "null sort or set sort");
            TermManager::mkValHelper(&self.nm(), &internal::EmptySet::new(&sort.d_type))
        })
    }

    /// Create a String constant from a `std::string` which may contain
    /// SMT-LIB compatible escape sequences like `ሴ` to encode unicode
    /// characters.
    pub fn mkString(&self, s: &str, useEscSequences: Option<bool>) -> Term {
        CVC5_API_TRY_CATCH!({
            TermManager::mkValHelper(
                &self.nm(),
                &internal::String::new_str(s, Some(useEscSequences.unwrap_or(false))),
            )
        })
    }

    /// Create a String constant from a `std::u32string`.
    pub fn mkString_u32(&self, s: &[u32]) -> Term {
        CVC5_API_TRY_CATCH!({
            for c in s.iter() {
                // we do not know the alphabet of the solver this constant is used in, hence
                // we only permit the characters of the SMT-LIB alphabet
                CVC5_API_CHECK!(
                    *c < internal::String::smtlibNumCodes(),
                    "Expected unicode string whose characters are less than code point ",
                    internal::String::smtlibNumCodes()
                );
            }
            TermManager::mkValHelper(&self.nm(), &internal::String::new_u32string(s))
        })
    }

    /// Create an empty sequence of the given element sort.
    pub fn mkEmptySequence(&self, sort: &Sort) -> Term {
        CVC5_API_TRY_CATCH!({
            CVC5_API_TM_CHECK_SORT!(self, sort);
            let res = self
                .d_nm
                .mkConst(&internal::Sequence::new(&sort.d_type, &[]));
            Term::new(self.nm(), &res)
        })
    }

    /// Create a bit-vector constant of given size and value.
    pub fn mkBitVector(&self, size: u32, val: Option<u64>) -> Term {
        CVC5_API_TRY_CATCH!({ self.mkBVFromIntHelper(size, val.unwrap_or(0)) })
    }

    /// Create a bit-vector constant of a given bit-width from a given string
    /// of base 2, 10 or 16.
    pub fn mkBitVector_str(&self, size: u32, s: &str, base: u32) -> Term {
        CVC5_API_TRY_CATCH!({ self.mkBVFromStrHelper(size, s, base) })
    }

    /// Create a constant array with the provided constant value stored at
    /// every index.
    pub fn mkConstArray(&self, sort: &Sort, val: &Term) -> Term {
        CVC5_API_TRY_CATCH!({
            CVC5_API_TM_CHECK_SORT!(self, sort);
            CVC5_API_TM_CHECK_TERM!(self, val);
            CVC5_API_ARG_CHECK_EXPECTED!(sort.isArray(), sort, "an array sort");
            CVC5_API_CHECK!(
                val.getSort() == sort.getArrayElementSort(),
                "value does not match element sort"
            );
            let n = (*val.d_node).clone();
            CVC5_API_ARG_CHECK_EXPECTED!(n.isConst(), val, "a value");
            TermManager::mkValHelper(&self.nm(), &internal::ArrayStoreAll::new(&sort.d_type, &n))
        })
    }

    /// Create a cardinality constraint for an uninterpreted sort.
    pub fn mkCardinalityConstraint(&self, sort: &Sort, upperBound: u32) -> Term {
        CVC5_API_TRY_CATCH!({
            CVC5_API_TM_CHECK_SORT!(self, sort);
            CVC5_API_ARG_CHECK_EXPECTED!(sort.isUninterpretedSort(), sort, "an uninterpreted sort");
            CVC5_API_ARG_CHECK_EXPECTED!(upperBound > 0, upperBound, "a value > 0");
            let cco = self.d_nm.mkConst(&internal::CardinalityConstraint::new(
                &sort.d_type,
                &internal::Integer::from(upperBound),
            ));
            let res = self
                .d_nm
                .mkNode(internal::Kind::CARDINALITY_CONSTRAINT, cco);
            Term::new(self.nm(), &res)
        })
    }

    /* Constants and Variables ---------------------------------------------- */

    /// Create a free constant.
    pub fn mkConst(&self, sort: &Sort, symbol: Option<&str>) -> Term {
        CVC5_API_TRY_CATCH!({
            CVC5_API_TM_CHECK_SORT!(self, sort);
            Term::new(self.nm(), &self.mkConstHelper(&sort.d_type, symbol, None))
        })
    }

    /// Create a bound variable to be used in a binder (i.e., a quantifier, a
    /// lambda, or a witness binder).
    pub fn mkVar(&self, sort: &Sort, symbol: Option<&str>) -> Term {
        CVC5_API_TRY_CATCH!({
            CVC5_API_TM_CHECK_SORT!(self, sort);
            Term::new(self.nm(), &self.mkVarHelper(&sort.d_type, symbol))
        })
    }

    /// Create a tuple term.
    pub fn mkTuple(&self, terms: &[Term]) -> Term {
        CVC5_API_TRY_CATCH!({
            CVC5_API_TM_CHECK_TERMS!(self, terms);
            let mut args = Vec::new();
            let mut typeNodes = Vec::new();
            for t in terms {
                let n = (*t.d_node).clone();
                typeNodes.push(n.getType(None));
                args.push(n);
            }
            let tn = self.d_nm.mkTupleType(&typeNodes);
            let dt = tn.getDType();
            let mut nb =
                internal::NodeBuilder::new(&self.d_nm, Some(extToIntKind(Kind::APPLY_CONSTRUCTOR)));
            nb.append(dt.index(0).getConstructor());
            nb.append(&args);
            let res = nb.constructNode();
            let _ = res.getType(Some(true)); /* kick off type checking */
            Term::new(self.nm(), &res)
        })
    }

    /* Datatype Constructor Declaration ------------------------------------- */

    /// Create a datatype constructor declaration.
    pub fn mkDatatypeConstructorDecl(&self, name: &str) -> DatatypeConstructorDecl {
        CVC5_API_TRY_CATCH!({ DatatypeConstructorDecl::new(self.nm(), name) })
    }

    /* Datatype Declaration ------------------------------------------------- */

    /// Create a datatype declaration.
    ///
    /// eikon: not `isCoDatatype` (DatatypeDecl::new).
    pub fn mkDatatypeDecl(&self, name: &str) -> DatatypeDecl {
        CVC5_API_TRY_CATCH!({ DatatypeDecl::new(self.nm(), name) })
    }

    /// Create a datatype declaration. Create sorts parameter with
    /// `TermManager::mkParamSort()`.
    ///
    /// eikon: not `isCoDatatype` (DatatypeDecl::new).
    pub fn mkDatatypeDecl_params(&self, name: &str, params: &[Sort]) -> DatatypeDecl {
        CVC5_API_TRY_CATCH!({
            CVC5_API_TM_CHECK_SORTS!(self, params);
            DatatypeDecl::new_params(self.nm(), name, params)
        })
    }

    /* SyGuS Grammar -------------------------------------------------------- */

    /// Create a grammar.
    pub fn mkGrammar(&self, boundVars: &[Term], ntSymbols: &[Term]) -> Grammar {
        CVC5_API_TRY_CATCH!({
            CVC5_API_ARG_SIZE_CHECK_EXPECTED!(
                !ntSymbols.is_empty(),
                ntSymbols,
                "a non-empty vector"
            );
            CVC5_API_TM_CHECK_BOUND_VARS!(self, boundVars);
            CVC5_API_TM_CHECK_BOUND_VARS!(self, ntSymbols);
            Grammar::new(self.nm(), boundVars, ntSymbols)
        })
    }
}

impl Default for TermManager {
    /// Constructor.
    fn default() -> TermManager {
        TermManager::new()
    }
}

/* -------------------------------------------------------------------------- */
/* Solver                                                                     */
/* -------------------------------------------------------------------------- */

impl Solver {
    /// Constructor with the given original options.
    fn new_options(tm: &TermManager, original: Box<internal::Options>) -> Solver {
        let s = Solver {
            d_tm: tm.clone(),
            d_originalOptions: RefCell::new(original),
            d_slv: RefCell::new(None),
            d_rng: RefCell::new(None),
            d_terminator: RefCell::new(None),
        };
        s.resetInternal();
        s
    }

    /// Reset the API statistics and the internal solver engine.
    /// eikon: `pub` for its friend `parser::Cmd`, in another package
    /// (docs/porting.md, "The API's objects").
    #[doc(hidden)]
    pub fn resetInternal(&self) {
        // Release the previous engine, if any, before constructing the new one so
        // that two engines are never alive at the same time.
        *self.d_slv.borrow_mut() = None;
        let slv = internal::smt::solver_engine::SolverEngine::new(
            &self.d_tm.d_nm,
            Some(&self.d_originalOptions.borrow()),
        );
        *self.d_slv.borrow_mut() = Some(slv.clone());
        let seed = slv.getOptions().borrow().driver().seed;
        *self.d_rng.borrow_mut() = Some(Rc::new(internal::util::random::Random::new(seed)));
        // connect the terminator to the new engine
        let terminator = self.d_terminator.borrow().clone();
        if terminator.is_some() {
            self.setTerminator(terminator);
        }
    }

    /// Constructor.
    pub fn new(tm: &TermManager) -> Solver {
        Solver::new_options(tm, Box::default())
    }

    /// eikon: `d_slv`, the engine, which the solver always has.
    /// eikon: `pub` for its friend `main::CommandExecutor`, in another package
    /// (docs/porting.md, "The API's objects").
    #[doc(hidden)]
    pub fn slv(&self) -> Rc<internal::smt::solver_engine::SolverEngine> {
        self.d_slv.borrow().clone().unwrap()
    }

    /// eikon: `d_tm.d_nm` as the node manager of a term or sort.
    fn nm(&self) -> NodeManagerSharedPtr {
        self.d_tm.nm()
    }

    /* Helpers and private functions                                          */
    /* ---------------------------------------------------------------------- */

    /// Helper for synthFun.
    fn synthFunHelper(
        &self,
        symbol: &str,
        boundVars: &[Term],
        sort: &Sort,
        grammar: Option<&Grammar>,
    ) -> Term {
        // Note: boundVars, sort and grammar are checked in the caller to avoid
        //       double checks.
        let mut varTypes = Vec::new();
        for bv in boundVars {
            if let Some(grammar) = grammar {
                let g = grammar.d_grammar.as_ref().unwrap().borrow();
                CVC5_API_CHECK!(
                    g.getNtSyms()[0].getType(None) == *sort.d_type,
                    "invalid Start symbol for grammar, expected Start's sort to be ",
                    *sort.d_type,
                    " but found ",
                    g.getNtSyms()[0].getType(None)
                );
            }
            varTypes.push(bv.d_node.getType(None));
        }
        if let Some(grammar) = grammar {
            let g = grammar.d_grammar.as_ref().unwrap().borrow();
            for sym in g.getNtSyms() {
                CVC5_API_CHECK!(
                    !g.getRulesFor(sym).is_empty(),
                    "invalid grammar, must have at least one rule for each ",
                    "non-terminal symbol"
                );
            }
        }

        let funType = if varTypes.is_empty() {
            (*sort.d_type).clone()
        } else {
            self.d_tm.d_nm.mkFunctionType_args(&varTypes, &sort.d_type)
        };

        let fun = self.d_tm.mkVarHelper(&funType, Some(symbol));

        let bvns = Term::termVectorToNodes(boundVars);

        let sygusType = match grammar {
            None => funType,
            Some(g) => (*g.resolve().d_type).clone(),
        };
        self.slv().declareSynthFun(&fun, &sygusType, &bvns);

        Term::new(self.nm(), &fun)
    }

    /// Check whether the given term is well-formed, that is, it has no free
    /// variables (when the option wf-checking is on).
    fn ensureWellFormedTerm(&self, t: &Term) {
        // only check if option is set
        if self.slv().getOptions().borrow().expr().wellFormedChecking {
            // Call isWellFormedTerm of the underlying solver, which checks if the
            // given node has free variables. We do not check for variable shadowing,
            // since this can be handled by our rewriter.
            if !self.slv().isWellFormedTerm(&t.d_node) {
                let mut se = internal::base::ostream::stringstream::new();
                stream!(
                    &mut se,
                    "cannot process term ",
                    *t.d_node,
                    " with free variables",
                    "\n"
                );
                throw!(CVC5ApiException::new(se.str()));
            }
        }
    }

    /// Check whether the given terms are well-formed (see above).
    fn ensureWellFormedTerms(&self, ts: &[Term]) {
        // only check if option is set
        if self.slv().getOptions().borrow().expr().wellFormedChecking {
            for t in ts {
                self.ensureWellFormedTerm(t);
            }
        }
    }

    /// Check that the given term is a valid body of a function definition
    /// whose formal arguments are the given bound variables, that is, that
    /// every free variable of the body is one of these bound variables, a
    /// declared sygus variable or a function to synthesize.
    ///
    /// @param bound_vars The formal arguments of the function.
    /// @param body The body of the function.
    fn ensureWellFormedFunctionBody(&self, bound_vars: &[Term], body: &Term) {
        // only check if option is set
        if self.slv().getOptions().borrow().expr().wellFormedChecking {
            let mut fvs = internal::util::hash::HashSet::default();
            internal::expr::node_algorithm::getFreeVariables(&body.d_node, &mut fvs);
            let mut names = std::collections::HashSet::new();
            for v in bound_vars {
                fvs.remove(&*v.d_node);
                names.insert(v.d_node.toString());
            }
            if !fvs.is_empty() {
                // Variables declared via declareSygusVar and functions to
                // synthesize may occur in the body, e.g., in SyGuS input files
                // where define-fun refers to a declare-var or a synth-fun.
                for v in self.slv().getSygusSymbols() {
                    fvs.remove(&v);
                }
            }
            if !fvs.is_empty() {
                let mut se = internal::base::ostream::stringstream::new();
                stream!(
                    &mut se,
                    "cannot process function body ",
                    *body.d_node,
                    " with free variables that are not arguments of the function:"
                );
                let mut sameName = false;
                for v in &fvs {
                    stream!(&mut se, " ", v);
                    sameName = sameName || names.contains(&v.toString());
                }
                if sameName {
                    stream!(
                        &mut se,
                        " (note that a variable created with the same name as an argument is a different variable)"
                    );
                }
                throw!(CVC5ApiException::new(se.str()));
            }
        }
    }

    /* Non-SMT-LIB commands                                                   */
    /* ---------------------------------------------------------------------- */

    /// Simplify a term or formula based on rewriting and (optionally) applying
    /// substitutions for solved variables.
    pub fn simplify(&self, term: &Term, applySubs: Option<bool>) -> Term {
        CVC5_API_TRY_CATCH!({
            CVC5_API_SOLVER_CHECK_TERM!(self, term);
            let res = Term::new(
                self.nm(),
                &self
                    .slv()
                    .simplify(&term.d_node, applySubs.unwrap_or(false)),
            );
            AssertEqual!(*res.getSort().d_type, *term.getSort().d_type);
            res
        })
    }

    /* SMT-LIB commands                                                       */
    /* ---------------------------------------------------------------------- */

    /// Assert a formula.
    pub fn assertFormula(&self, term: &Term) {
        CVC5_API_TRY_CATCH!({
            CVC5_API_SOLVER_CHECK_TERM!(self, term);
            CVC5_API_SOLVER_CHECK_TERM_WITH_SORT!(self, term, self.d_tm.getBooleanSort());
            self.ensureWellFormedTerm(term);
            self.slv().assertFormula(&term.d_node);
        })
    }

    /// Check satisfiability.
    pub fn checkSat(&self) -> Result {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK!(
                !self.slv().isQueryMade()
                    || self.slv().getOptions().borrow().base().incrementalSolving,
                "cannot make multiple queries unless incremental solving is enabled ",
                "(try --",
                internal::options::base::longName::incrementalSolving,
                ")"
            );
            Result::new(&self.slv().checkSat())
        })
    }

    /// Check satisfiability assuming the given formula.
    pub fn checkSatAssuming(&self, assumption: &Term) -> Result {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK!(
                !self.slv().isQueryMade()
                    || self.slv().getOptions().borrow().base().incrementalSolving,
                "cannot make multiple queries unless incremental solving is enabled ",
                "(try --",
                internal::options::base::longName::incrementalSolving,
                ")"
            );
            CVC5_API_SOLVER_CHECK_TERM_WITH_SORT!(self, assumption, self.d_tm.getBooleanSort());
            self.ensureWellFormedTerm(assumption);
            Result::new(&self.slv().checkSat_assumption(&assumption.d_node))
        })
    }

    /// Check satisfiability assuming the given formulas.
    pub fn checkSatAssuming_vec(&self, assumptions: &[Term]) -> Result {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK!(
                !self.slv().isQueryMade()
                    || assumptions.is_empty()
                    || self.slv().getOptions().borrow().base().incrementalSolving,
                "cannot make multiple queries unless incremental solving is enabled ",
                "(try --",
                internal::options::base::longName::incrementalSolving,
                ")"
            );
            CVC5_API_SOLVER_CHECK_TERMS_WITH_SORT!(self, assumptions, self.d_tm.getBooleanSort());
            self.ensureWellFormedTerms(assumptions);
            for term in assumptions {
                CVC5_API_SOLVER_CHECK_TERM!(self, term);
            }
            let eassumptions = Term::termVectorToNodes(assumptions);
            Result::new(&self.slv().checkSat_assumptions(&eassumptions))
        })
    }

    /// Create datatype sort.
    pub fn declareDatatype(&self, symbol: &str, ctors: &[DatatypeConstructorDecl]) -> Sort {
        CVC5_API_TRY_CATCH!({
            // eikon: `CVC5_API_ARG_CHECK_EXPECTED(ctors.size() > 0, ctors)`,
            // which prints the empty vector.
            CVC5_API_CHECK!(
                !ctors.is_empty(),
                "invalid argument '[]' for 'ctors', expected ",
                "a datatype declaration with at least one constructor"
            );
            for (i, ctor) in ctors.iter().enumerate() {
                // eikon: cvc5 names the declarations `ctorsr` here
                // (docs/cvc5-changes.md, "A misspelt argument name in an
                // error message").
                CVC5_API_SOLVER_CHECK_DTCTORDECL_AT_INDEX!(self, ctor, ctors, i);
                CVC5_API_CHECK!(
                    !ctor.isResolved(),
                    "cannot use a constructor for multiple datatypes"
                );
            }
            let dtdecl = DatatypeDecl::new(self.nm(), symbol);
            for c in ctors {
                dtdecl.addConstructor(c);
            }
            Sort::new(
                self.nm(),
                &self.d_tm.d_nm.mkDatatypeType(dtdecl.getDatatype()),
            )
        })
    }

    /// Declare n-ary function symbol.
    pub fn declareFun(
        &self,
        symbol: &str,
        sorts: &[Sort],
        sort: &Sort,
        fresh: Option<bool>,
    ) -> Term {
        CVC5_API_TRY_CATCH!({
            CVC5_API_SOLVER_CHECK_DOMAIN_SORTS!(self, sorts);
            CVC5_API_SOLVER_CHECK_CODOMAIN_SORT!(self, sort);

            let mut r#type = (*sort.d_type).clone();
            if !sorts.is_empty() {
                let types = Sort::sortVectorToTypeNodes(sorts);
                r#type = self.d_tm.d_nm.mkFunctionType_args(&types, &r#type);
            }
            let res = self
                .d_tm
                .mkConstHelper(&r#type, Some(symbol), Some(fresh.unwrap_or(true)));
            // notify the solver engine of the declaration
            self.slv().declareConst(&res);
            Term::new(self.nm(), &res)
        })
    }

    /// Declare uninterpreted sort.
    pub fn declareSort(&self, symbol: &str, arity: u32, fresh: Option<bool>) -> Sort {
        CVC5_API_TRY_CATCH!({
            let r#type = self.d_tm.d_nm.mkSortConstructor(
                symbol,
                arity as usize,
                Some(fresh.unwrap_or(true)),
            );
            // notify the solver engine of the declaration
            self.slv().declareSort(&r#type);
            Sort::new(self.nm(), &r#type)
        })
    }

    /// Define n-ary function.
    pub fn defineFun(
        &self,
        symbol: &str,
        bound_vars: &[Term],
        sort: &Sort,
        term: &Term,
        global: Option<bool>,
    ) -> Term {
        CVC5_API_TRY_CATCH!({
            CVC5_API_SOLVER_CHECK_CODOMAIN_SORT!(self, sort);
            CVC5_API_SOLVER_CHECK_TERM!(self, term);
            // the sort of the body must match the return sort
            CVC5_API_CHECK!(
                term.d_node.getType(None) == *sort.d_type,
                "invalid sort of function body '",
                term,
                "', expected '",
                sort,
                "', found '",
                term.getSort(),
                "'"
            );

            let mut domain_sorts = Vec::new();
            for (i, bv) in bound_vars.iter().enumerate() {
                CVC5_API_SOLVER_CHECK_BOUND_VAR_AT_INDEX!(self, bv, bound_vars, i);
                domain_sorts.push(bv.getSort());
            }
            let fun_sort = if domain_sorts.is_empty() {
                sort.clone()
            } else {
                Sort::new(
                    self.nm(),
                    &self.d_tm.d_nm.mkFunctionType_args(
                        &Sort::sortVectorToTypeNodes(&domain_sorts),
                        &sort.d_type,
                    ),
                )
            };
            let fun = self.d_tm.mkConst(&fun_sort, Some(symbol));
            CVC5_API_SOLVER_CHECK_BOUND_VARS_DEF_FUN_SORTS!(bound_vars, domain_sorts);
            self.ensureWellFormedFunctionBody(bound_vars, term);

            self.slv().defineFunction(
                &fun.d_node,
                &Term::termVectorToNodes(bound_vars),
                &term.d_node,
                Some(global.unwrap_or(false)),
            );
            fun
        })
    }

    /// Define recursive function.
    pub fn defineFunRec(
        &self,
        symbol: &str,
        bound_vars: &[Term],
        sort: &Sort,
        term: &Term,
        global: Option<bool>,
    ) -> Term {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK!(
                self.slv().getUserLogicInfo().isQuantified(),
                "recursive function definitions require a logic with quantifiers"
            );
            CVC5_API_CHECK!(
                self.slv()
                    .getUserLogicInfo()
                    .isTheoryEnabled(internal::theory::theory_id::THEORY_UF),
                "recursive function definitions require a logic with uninterpreted ",
                "functions"
            );

            CVC5_API_SOLVER_CHECK_TERM!(self, term);
            CVC5_API_SOLVER_CHECK_CODOMAIN_SORT!(self, sort);
            CVC5_API_CHECK!(
                term.d_node.getType(None) == *sort.d_type,
                "invalid sort of function body '",
                term,
                "', expected '",
                sort,
                "'"
            );

            let mut domain_sorts = Vec::new();
            for (i, bv) in bound_vars.iter().enumerate() {
                CVC5_API_SOLVER_CHECK_BOUND_VAR_AT_INDEX!(self, bv, bound_vars, i);
                domain_sorts.push(bv.getSort());
            }
            let fun_sort = if domain_sorts.is_empty() {
                sort.clone()
            } else {
                Sort::new(
                    self.nm(),
                    &self.d_tm.d_nm.mkFunctionType_args(
                        &Sort::sortVectorToTypeNodes(&domain_sorts),
                        &sort.d_type,
                    ),
                )
            };
            let fun = self.d_tm.mkConst(&fun_sort, Some(symbol));
            CVC5_API_SOLVER_CHECK_BOUND_VARS_DEF_FUN_SORTS!(bound_vars, domain_sorts);
            self.ensureWellFormedFunctionBody(bound_vars, term);

            self.slv().defineFunctionRec(
                &fun.d_node,
                &Term::termVectorToNodes(bound_vars),
                &term.d_node,
                Some(global.unwrap_or(false)),
            );

            fun
        })
    }

    /// Define recursive function.
    pub fn defineFunRec_fun(
        &self,
        fun: &Term,
        bound_vars: &[Term],
        term: &Term,
        global: Option<bool>,
    ) -> Term {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK!(
                self.slv().getUserLogicInfo().isQuantified(),
                "recursive function definitions require a logic with quantifiers"
            );
            CVC5_API_CHECK!(
                self.slv()
                    .getUserLogicInfo()
                    .isTheoryEnabled(internal::theory::theory_id::THEORY_UF),
                "recursive function definitions require a logic with uninterpreted ",
                "functions"
            );

            CVC5_API_SOLVER_CHECK_TERM!(self, fun);
            CVC5_API_SOLVER_CHECK_TERM!(self, term);
            if fun.getSort().isFunction() {
                let domain_sorts = fun.getSort().getFunctionDomainSorts();
                CVC5_API_SOLVER_CHECK_BOUND_VARS_DEF_FUN_SORTS!(bound_vars, domain_sorts);
                let codomain = fun.getSort().getFunctionCodomainSort();
                CVC5_API_CHECK!(
                    *codomain.d_type == term.d_node.getType(None),
                    "invalid sort of function body '",
                    term,
                    "', expected '",
                    codomain,
                    "'"
                );
            } else {
                CVC5_API_SOLVER_CHECK_BOUND_VARS!(self, bound_vars);
                CVC5_API_ARG_CHECK_EXPECTED!(
                    bound_vars.is_empty(),
                    fun,
                    "function or nullary symbol"
                );
            }
            self.ensureWellFormedFunctionBody(bound_vars, term);

            let ebound_vars = Term::termVectorToNodes(bound_vars);
            self.slv().defineFunctionRec(
                &fun.d_node,
                &ebound_vars,
                &term.d_node,
                Some(global.unwrap_or(false)),
            );
            fun.clone()
        })
    }

    /// Define recursive functions.
    pub fn defineFunsRec(
        &self,
        funs: &[Term],
        bound_vars: &[Vec<Term>],
        terms: &[Term],
        global: Option<bool>,
    ) {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK!(
                self.slv().getUserLogicInfo().isQuantified(),
                "recursive function definitions require a logic with quantifiers"
            );
            CVC5_API_CHECK!(
                self.slv()
                    .getUserLogicInfo()
                    .isTheoryEnabled(internal::theory::theory_id::THEORY_UF),
                "recursive function definitions require a logic with uninterpreted ",
                "functions"
            );
            CVC5_API_SOLVER_CHECK_TERMS!(self, funs);
            CVC5_API_SOLVER_CHECK_TERMS!(self, terms);

            let funs_size = funs.len();
            CVC5_API_ARG_SIZE_CHECK_EXPECTED!(
                funs_size == bound_vars.len(),
                bound_vars,
                "'",
                funs_size,
                "'"
            );
            CVC5_API_ARG_SIZE_CHECK_EXPECTED!(funs_size == terms.len(), terms, "'", funs_size, "'");

            for j in 0..funs_size {
                let fun = &funs[j];
                let bvars = &bound_vars[j];
                let term = &terms[j];

                CVC5_API_ARG_AT_INDEX_CHECK_EXPECTED!(
                    same_nm_tm(&self.d_tm.d_nm, &fun.d_nm),
                    "function",
                    funs,
                    j,
                    "function associated with the node manager of this solver object"
                );
                CVC5_API_ARG_AT_INDEX_CHECK_EXPECTED!(
                    same_nm_tm(&self.d_tm.d_nm, &term.d_nm),
                    "term",
                    terms,
                    j,
                    "term associated with the node manager of this solver object"
                );

                if fun.getSort().isFunction() {
                    let domain_sorts = fun.getSort().getFunctionDomainSorts();
                    CVC5_API_SOLVER_CHECK_BOUND_VARS!(self, bvars);
                    CVC5_API_SOLVER_CHECK_BOUND_VARS_DEF_FUN_SORTS!(bvars, domain_sorts);
                    let codomain = fun.getSort().getFunctionCodomainSort();
                    CVC5_API_ARG_AT_INDEX_CHECK_EXPECTED!(
                        codomain == term.getSort(),
                        "sort of function body",
                        terms,
                        j,
                        "'",
                        codomain,
                        "'"
                    );
                } else {
                    CVC5_API_SOLVER_CHECK_BOUND_VARS!(self, bvars);
                    CVC5_API_ARG_CHECK_EXPECTED!(
                        bvars.is_empty(),
                        fun,
                        "function or nullary symbol"
                    );
                }
                self.ensureWellFormedFunctionBody(bvars, term);
            }
            let efuns = Term::termVectorToNodes(funs);
            let ebound_vars: Vec<Vec<internal::Node>> = bound_vars
                .iter()
                .map(|v| Term::termVectorToNodes(v))
                .collect();
            let nodes = Term::termVectorToNodes(terms);
            self.slv().defineFunctionsRec(
                &efuns,
                &ebound_vars,
                &nodes,
                Some(global.unwrap_or(false)),
            );
        })
    }

    /// Get the list of asserted formulas.
    pub fn getAssertions(&self) -> Vec<Term> {
        CVC5_API_TRY_CATCH!({
            let assertions = self.slv().getAssertions();
            /* Can not use
             *   return std::vector<Term>(assertions.begin(), assertions.end());
             * here since constructor is private */
            Term::nodeVectorToTerms(&self.nm(), &assertions)
        })
    }

    /// Get info from the solver.
    pub fn getInfo(&self, flag: &str) -> String {
        CVC5_API_TRY_CATCH!({
            CVC5_API_UNSUPPORTED_CHECK!(
                self.slv().isValidGetInfoFlag(flag),
                "unrecognized flag: ",
                flag,
                "."
            );
            self.slv().getInfo(flag)
        })
    }

    /// Get the value of a given option.
    pub fn getOption(&self, option: &str) -> String {
        match catch(|| self.slv().getOption(option)) {
            Ok(s) => s,
            Err(e) if e.is::<internal::options::option_exception::OptionException>() => {
                let msg = e
                    .get::<internal::options::option_exception::OptionException>()
                    .unwrap()
                    .base
                    .getMessage()
                    .to_string();
                throw!(CVC5ApiUnsupportedException::new(&msg))
            }
            Err(e) => rethrow(e),
        }
    }
}

impl OptionInfo {
    /// Obtain the current value as a bool. Asserts that valueInfo holds a bool.
    pub fn boolValue(&self) -> bool {
        CVC5_API_TRY_CATCH!({
            match &self.valueInfo {
                OptionInfoVariant::ValueInfo_bool(vi) => vi.currentValue,
                _ => {
                    CVC5_API_RECOVERABLE_CHECK!(false, &self.name, " is not a bool option");
                    Unreachable!()
                }
            }
        })
    }

    /// Obtain the current value as a string. Asserts that valueInfo holds a
    /// string.
    pub fn stringValue(&self) -> String {
        CVC5_API_TRY_CATCH!({
            match &self.valueInfo {
                OptionInfoVariant::ValueInfo_string(vi) => vi.currentValue.clone(),
                _ => {
                    CVC5_API_RECOVERABLE_CHECK!(false, &self.name, " is not a string option");
                    Unreachable!()
                }
            }
        })
    }

    /// Obtain the current value as as int. Asserts that valueInfo holds an int.
    pub fn intValue(&self) -> i64 {
        CVC5_API_TRY_CATCH!({
            match &self.valueInfo {
                OptionInfoVariant::NumberInfo_i64(vi) => vi.currentValue,
                _ => {
                    CVC5_API_RECOVERABLE_CHECK!(false, &self.name, " is not an int option");
                    Unreachable!()
                }
            }
        })
    }

    /// Obtain the current value as a `uint64_t`. Asserts that valueInfo holds
    /// a `uint64_t`.
    pub fn uintValue(&self) -> u64 {
        CVC5_API_TRY_CATCH!({
            match &self.valueInfo {
                OptionInfoVariant::NumberInfo_u64(vi) => vi.currentValue,
                _ => {
                    CVC5_API_RECOVERABLE_CHECK!(false, &self.name, " is not a uint option");
                    Unreachable!()
                }
            }
        })
    }

    /// Obtain the current value as a double. Asserts that valueInfo holds a
    /// double.
    pub fn doubleValue(&self) -> f64 {
        CVC5_API_TRY_CATCH!({
            match &self.valueInfo {
                OptionInfoVariant::NumberInfo_f64(vi) => vi.currentValue,
                _ => {
                    CVC5_API_RECOVERABLE_CHECK!(false, &self.name, " is not a double option");
                    Unreachable!()
                }
            }
        })
    }

    /// Get a string representation of an option info.
    pub fn toString(&self) -> String {
        let mut os = internal::base::ostream::stringstream::new();
        stream!(&mut os, "OptionInfo{ ", &self.name);
        if self.setByUser {
            stream!(&mut os, " | set by user");
        }
        if !self.aliases.is_empty() {
            internal::util::utility::container_to_stream(
                &mut os,
                self.aliases.iter(),
                Some(", "),
                Some(""),
                Some(", "),
            );
        }
        if !self.noSupports.is_empty() {
            internal::util::utility::container_to_stream(
                &mut os,
                self.noSupports.iter(),
                Some(", "),
                Some(""),
                Some(", "),
            );
        }
        // eikon: `show` prints a number as the stream does.
        fn printNum<T: Copy>(
            os: &mut dyn internal::base::ostream::ostream,
            r#type: &str,
            vi: &NumberInfo<T>,
            show: fn(T) -> String,
        ) {
            stream!(
                os,
                " | ",
                r#type,
                " | ",
                show(vi.currentValue),
                " | default ",
                show(vi.defaultValue)
            );
            if vi.minimum.is_some() || vi.maximum.is_some() {
                stream!(os, " |");
                if let Some(m) = vi.minimum {
                    stream!(os, " ", show(m), " <=");
                }
                stream!(os, " x");
                if let Some(m) = vi.maximum {
                    stream!(os, " <= ", show(m));
                }
            }
        }
        match &self.valueInfo {
            OptionInfoVariant::VoidInfo(_) => stream!(&mut os, " | void"),
            OptionInfoVariant::ValueInfo_bool(vi) => {
                stream!(
                    &mut os,
                    " | bool | ",
                    vi.currentValue,
                    " | default ",
                    vi.defaultValue
                )
            }
            OptionInfoVariant::ValueInfo_string(vi) => stream!(
                &mut os,
                " | string | \"",
                &vi.currentValue,
                "\" | default \"",
                &vi.defaultValue,
                "\""
            ),
            OptionInfoVariant::NumberInfo_i64(vi) => {
                printNum(&mut os, "int64_t", vi, |v| v.to_string())
            }
            OptionInfoVariant::NumberInfo_u64(vi) => {
                printNum(&mut os, "uint64_t", vi, |v| v.to_string())
            }
            OptionInfoVariant::NumberInfo_f64(vi) => printNum(
                &mut os,
                "double",
                vi,
                internal::base::std_string::double_out,
            ),
            OptionInfoVariant::ModeInfo(vi) => {
                stream!(
                    &mut os,
                    " | mode | ",
                    &vi.currentValue,
                    " | default ",
                    &vi.defaultValue,
                    " | modes: "
                );
                internal::util::utility::container_to_stream(
                    &mut os,
                    vi.modes.iter(),
                    Some(""),
                    Some(""),
                    Some(", "),
                );
            }
        }
        stream!(&mut os, " }");
        os.str()
    }
}

impl fmt::Display for OptionInfo {
    /// Print an `OptionInfo` object to an output stream.
    fn fmt(&self, os: &mut fmt::Formatter<'_>) -> fmt::Result {
        os.write_str(&self.toString())
    }
}

/// Helper function to convert internal category to external enum
fn convertOptionCategory(internalCategory: internal::options::Category) -> modes::OptionCategory {
    match internalCategory {
        internal::options::Category::REGULAR => modes::OptionCategory::REGULAR,
        internal::options::Category::COMMON => modes::OptionCategory::COMMON,
        internal::options::Category::UNDOCUMENTED => modes::OptionCategory::UNDOCUMENTED,
    }
}

impl Solver {
    /// Get all option names that can be used with
    /// `Solver::setOption()`, `Solver::getOption()` and
    /// `Solver::getOptionInfo()`.
    pub fn getOptionNames(&self) -> Vec<String> {
        CVC5_API_TRY_CATCH!({ internal::options::getNames() })
    }

    /// Get some information about the given option.
    pub fn getOptionInfo(&self, option: &str) -> OptionInfo {
        CVC5_API_TRY_CATCH!({
            let info = internal::options::getInfo(&self.slv().getOptions().borrow(), option);
            CVC5_API_CHECK!(
                !info.name.is_empty(),
                "Querying invalid or unknown option ",
                option
            );
            use internal::options::ValueInfoVariant as V;
            let valueInfo = match &info.valueInfo {
                V::VoidInfo(_) => OptionInfoVariant::VoidInfo(VoidInfo {}),
                V::ValueInfo_bool(vi) => OptionInfoVariant::ValueInfo_bool(ValueInfo {
                    defaultValue: vi.defaultValue,
                    currentValue: vi.currentValue,
                }),
                V::ValueInfo_String(vi) => OptionInfoVariant::ValueInfo_string(ValueInfo {
                    defaultValue: vi.defaultValue.clone(),
                    currentValue: vi.currentValue.clone(),
                }),
                V::NumberInfo_i64(vi) => OptionInfoVariant::NumberInfo_i64(NumberInfo {
                    defaultValue: vi.defaultValue,
                    currentValue: vi.currentValue,
                    minimum: vi.minimum,
                    maximum: vi.maximum,
                }),
                V::NumberInfo_u64(vi) => OptionInfoVariant::NumberInfo_u64(NumberInfo {
                    defaultValue: vi.defaultValue,
                    currentValue: vi.currentValue,
                    minimum: vi.minimum,
                    maximum: vi.maximum,
                }),
                V::NumberInfo_f64(vi) => OptionInfoVariant::NumberInfo_f64(NumberInfo {
                    defaultValue: vi.defaultValue,
                    currentValue: vi.currentValue,
                    minimum: vi.minimum,
                    maximum: vi.maximum,
                }),
                V::ModeInfo(vi) => OptionInfoVariant::ModeInfo(ModeInfo {
                    defaultValue: vi.defaultValue.clone(),
                    currentValue: vi.currentValue.clone(),
                    modes: vi.modes.clone(),
                }),
            };
            OptionInfo {
                name: info.name.clone(),
                aliases: info.aliases.clone(),
                noSupports: info.noSupports.clone(),
                setByUser: info.setByUser,
                category: convertOptionCategory(info.category),
                valueInfo,
            }
        })
    }

    /// Get a set of driver options.
    pub fn getDriverOptions(&self) -> DriverOptions<'_> {
        DriverOptions::new(self)
    }

    /// Get the set of unsat ("failed") assumptions.
    pub fn getUnsatAssumptions(&self) -> Vec<Term> {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK!(
                self.slv().getOptions().borrow().smt().unsatAssumptions,
                "cannot get unsat assumptions unless explicitly enabled ",
                "(try --",
                internal::options::smt::longName::unsatAssumptions,
                ")"
            );
            CVC5_API_CHECK!(
                self.slv().getSmtMode() == internal::smt::smt_mode::SmtMode::UNSAT,
                "cannot get unsat assumptions unless in unsat mode."
            );

            let uassumptions = self.slv().getUnsatAssumptions();
            /* Cannot use
             *   return std::vector<Term>(uassumptions.begin(), uassumptions.end());
             * here since constructor is private */
            uassumptions
                .iter()
                .map(|n| Term::new(self.nm(), n))
                .collect()
        })
    }

    /// Get the unsatisfiable core.
    pub fn getUnsatCore(&self) -> Vec<Term> {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK!(
                self.slv().getOptions().borrow().smt().produceUnsatCores,
                "cannot get unsat core unless explicitly enabled ",
                "(try --",
                internal::options::smt::longName::produceUnsatCores,
                ")"
            );
            CVC5_API_RECOVERABLE_CHECK!(
                self.slv().getSmtMode() == internal::smt::smt_mode::SmtMode::UNSAT,
                "cannot get unsat core unless in unsat mode."
            );
            let core = self.slv().getUnsatCore();
            /* Can not use
             *   return std::vector<Term>(core.begin(), core.end());
             * here since constructor is private */
            core.iter().map(|e| Term::new(self.nm(), e)).collect()
        })
    }

    /// Get the lemmas used to derive unsatisfiability.
    pub fn getUnsatCoreLemmas(&self) -> Vec<Term> {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK!(
                self.slv().getOptions().borrow().smt().produceUnsatCores,
                "cannot get unsat core lemmas unless explicitly enabled ",
                "(try --",
                internal::options::smt::longName::produceUnsatCores,
                ")"
            );
            CVC5_API_CHECK!(
                self.slv().getOptions().borrow().smt().unsatCoresMode
                    == internal::options::UnsatCoresMode::SAT_PROOF,
                "cannot get unsat core lemmas unless SAT proofs are enabled"
            );
            CVC5_API_RECOVERABLE_CHECK!(
                self.slv().getSmtMode() == internal::smt::smt_mode::SmtMode::UNSAT,
                "cannot get unsat core unless in unsat mode."
            );
            let lemmas = self.slv().getUnsatCoreLemmas();
            /* Can not use
             *   return std::vector<Term>(assertions.begin(), assertions.end());
             * here since constructor is private */
            Term::nodeVectorToTerms(&self.nm(), &lemmas)
        })
    }

    /// Get a difficulty estimate for an asserted formula.
    pub fn getDifficulty(&self) -> BTreeMap<Term, Term> {
        CVC5_API_TRY_CATCH!({
            let mode = self.slv().getSmtMode();
            CVC5_API_RECOVERABLE_CHECK!(
                mode == internal::smt::smt_mode::SmtMode::UNSAT
                    || mode == internal::smt::smt_mode::SmtMode::SAT
                    || mode == internal::smt::smt_mode::SmtMode::SAT_UNKNOWN,
                "cannot get difficulty unless after a UNSAT, SAT or UNKNOWN response."
            );
            let mut res = BTreeMap::new();
            let mut dmap = BTreeMap::new();
            self.slv().getDifficultyMap(&mut dmap);
            for (k, v) in dmap.iter() {
                res.insert(Term::new(self.nm(), k), Term::new(self.nm(), v));
            }
            res
        })
    }

    /// Get a timeout core.
    pub fn getTimeoutCore(&self) -> (Result, Vec<Term>) {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK!(
                self.slv().getOptions().borrow().smt().produceUnsatCores,
                "cannot get timeout core unless unsat cores are enabled ",
                "(try --",
                internal::options::smt::longName::produceUnsatCores,
                ")"
            );
            self.getTimeoutCoreHelper(&[])
        })
    }

    /// Get a timeout core of the given assumptions.
    pub fn getTimeoutCoreAssuming(&self, assumptions: &[Term]) -> (Result, Vec<Term>) {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK!(
                !assumptions.is_empty(),
                "cannot get timeout core assuming an empty set of assumptions"
            );
            CVC5_API_CHECK!(
                self.slv().getOptions().borrow().smt().produceUnsatCores,
                "cannot get timeout core unless unsat cores are enabled ",
                "(try --",
                internal::options::smt::longName::produceUnsatCores,
                ")"
            );
            self.getTimeoutCoreHelper(assumptions)
        })
    }

    /// Helper for getTimeoutCore and getTimeoutCoreAssuming.
    fn getTimeoutCoreHelper(&self, assumptions: &[Term]) -> (Result, Vec<Term>) {
        let resi = self
            .slv()
            .getTimeoutCore(&Term::termVectorToNodes(assumptions));
        let res = resi.1.iter().map(|c| Term::new(self.nm(), c)).collect();
        (Result::new(&resi.0), res)
    }

    /// Get a proof associated with the most recent call to checkSat.
    pub fn getProof(&self, c: Option<modes::ProofComponent>) -> Vec<Proof> {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK!(
                self.slv().getOptions().borrow().smt().produceProofs,
                "cannot get proof unless proofs are enabled (try --",
                internal::options::smt::longName::produceProofs,
                ")"
            );
            CVC5_API_RECOVERABLE_CHECK!(
                self.slv().getSmtMode() == internal::smt::smt_mode::SmtMode::UNSAT,
                "cannot get proof unless in unsat mode."
            );
            let proof_nodes = self
                .slv()
                .getProof(c.unwrap_or(modes::ProofComponent::FULL));
            proof_nodes
                .into_iter()
                .map(|p| Proof::new(self.nm(), Some(p)))
                .collect()
        })
    }

    /// Prints a proof as a string in a selected proof format mode.
    pub fn proofToString(
        &self,
        proof: Proof,
        format: Option<modes::ProofFormat>,
        assertionNames: Option<&BTreeMap<Term, String>>,
    ) -> String {
        CVC5_API_TRY_CATCH!({
            let mut ss = internal::base::ostream::stringstream::new();
            // convert the map's domain to use nodes rather than terms
            let mut nodeAssertionNames = BTreeMap::new();
            if let Some(names) = assertionNames {
                for (t, n) in names.iter() {
                    nodeAssertionNames.insert(t.getNode().clone(), n.clone());
                }
            }
            self.slv().printProof(
                &mut ss,
                proof.d_proofNode.as_ref().unwrap(),
                format.unwrap_or(modes::ProofFormat::DEFAULT),
                &nodeAssertionNames,
            );
            ss.str()
        })
    }

    /// Get a list of literals that are entailed by the current set of assertions.
    pub fn getLearnedLiterals(&self, t: Option<modes::LearnedLitType>) -> Vec<Term> {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK!(
                self.slv()
                    .getOptions()
                    .borrow()
                    .smt()
                    .produceLearnedLiterals,
                "cannot get learned literals unless enabled (try ",
                "--",
                internal::options::smt::longName::produceLearnedLiterals,
                ")"
            );
            let mode = self.slv().getSmtMode();
            CVC5_API_RECOVERABLE_CHECK!(
                mode == internal::smt::smt_mode::SmtMode::UNSAT
                    || mode == internal::smt::smt_mode::SmtMode::SAT
                    || mode == internal::smt::smt_mode::SmtMode::SAT_UNKNOWN,
                "cannot get learned literals unless after a UNSAT, SAT or UNKNOWN ",
                "response."
            );
            let lits = self
                .slv()
                .getLearnedLiterals(t.unwrap_or(modes::LearnedLitType::INPUT));
            Term::nodeVectorToTerms(&self.nm(), &lits)
        })
    }

    /// Helper for getValue.
    fn getValueHelper(&self, term: &Term) -> Term {
        // Note: Term is checked in the caller to avoid double checks
        let mut wasShadow = false;
        let freeOrShadowedVar = internal::expr::node_algorithm::hasFreeOrShadowedVar(
            &internal::TNode::from(term.getNode()),
            &mut wasShadow,
        );
        CVC5_API_RECOVERABLE_CHECK!(
            !freeOrShadowedVar,
            "cannot get value of term containing ",
            if wasShadow { "shadowed" } else { "free" },
            " variables"
        );
        let value = self.slv().getValue(&term.d_node, Some(true));
        let res = Term::new(self.nm(), &value);
        AssertEqual!(res.getSort(), term.getSort());
        res
    }

    /// Get the value of the given term in the current model.
    pub fn getValue(&self, term: &Term) -> Term {
        CVC5_API_TRY_CATCH!({
            CVC5_API_RECOVERABLE_CHECK!(
                self.slv().getOptions().borrow().smt().produceModels,
                "cannot get value unless model generation is enabled ",
                "(try --",
                internal::options::smt::longName::produceModels,
                ")"
            );
            CVC5_API_RECOVERABLE_CHECK!(
                self.slv().isSmtModeSat(),
                "cannot get value unless after a SAT or UNKNOWN response."
            );
            CVC5_API_SOLVER_CHECK_TERM!(self, term);
            CVC5_API_RECOVERABLE_CHECK!(
                self.slv()
                    .getEnv()
                    .isFirstClassType(term.getSort().getTypeNode()),
                "cannot get value of a term that is not first class."
            );
            CVC5_API_RECOVERABLE_CHECK!(
                !term.getSort().isDatatype() || term.getSort().getDatatype().isWellFounded(),
                "cannot get value of a term of non-well-founded datatype sort."
            );
            self.ensureWellFormedTerm(term);
            self.getValueHelper(term)
        })
    }

    /// Get the values of the given terms in the current model.
    pub fn getValue_vec(&self, terms: &[Term]) -> Vec<Term> {
        CVC5_API_TRY_CATCH!({
            CVC5_API_RECOVERABLE_CHECK!(
                self.slv().getOptions().borrow().smt().produceModels,
                "cannot get value unless model generation is enabled ",
                "(try --",
                internal::options::smt::longName::produceModels,
                ")"
            );
            CVC5_API_RECOVERABLE_CHECK!(
                self.slv().isSmtModeSat(),
                "cannot get value unless after a SAT or UNKNOWN response."
            );
            for t in terms {
                CVC5_API_RECOVERABLE_CHECK!(
                    self.slv()
                        .getEnv()
                        .isFirstClassType(t.getSort().getTypeNode()),
                    "cannot get value of a term that is not first class."
                );
                CVC5_API_RECOVERABLE_CHECK!(
                    !t.getSort().isDatatype() || t.getSort().getDatatype().isWellFounded(),
                    "cannot get value of a term of non-well-founded datatype sort."
                );
            }
            CVC5_API_SOLVER_CHECK_TERMS!(self, terms);
            self.ensureWellFormedTerms(terms);

            /* Can not use emplace_back here since constructor is private. */
            terms.iter().map(|t| self.getValueHelper(t)).collect()
        })
    }

    /// Get the domain elements of uninterpreted sort s in the current model.
    pub fn getModelDomainElements(&self, s: &Sort) -> Vec<Term> {
        CVC5_API_TRY_CATCH!({
            CVC5_API_RECOVERABLE_CHECK!(
                self.slv().getOptions().borrow().smt().produceModels,
                "cannot get domain elements unless model generation is enabled ",
                "(try --",
                internal::options::smt::longName::produceModels,
                ")"
            );
            CVC5_API_RECOVERABLE_CHECK!(
                self.slv().isSmtModeSat(),
                "cannot get domain elements unless after a SAT or UNKNOWN response."
            );
            CVC5_API_SOLVER_CHECK_SORT!(self, s);
            CVC5_API_RECOVERABLE_CHECK!(
                s.isUninterpretedSort(),
                "expected an uninterpreted sort as argument to ",
                "getModelDomainElements."
            );
            let elements = self.slv().getModelDomainElements(s.getTypeNode());
            elements.iter().map(|n| Term::new(self.nm(), n)).collect()
        })
    }

    /// Determine if the model value of the given free constant was essential
    /// for showing satisfiability of the last `checkSat()` query based on the
    /// current model.
    pub fn isModelCoreSymbol(&self, v: &Term) -> bool {
        CVC5_API_TRY_CATCH!({
            CVC5_API_RECOVERABLE_CHECK!(
                self.slv().getOptions().borrow().smt().produceModels,
                "cannot check if model core symbol unless model generation is enabled ",
                "(try --",
                internal::options::smt::longName::produceModels,
                ")"
            );
            CVC5_API_RECOVERABLE_CHECK!(
                self.slv().isSmtModeSat(),
                "cannot check if model core symbol unless after a SAT or UNKNOWN ",
                "response."
            );
            CVC5_API_SOLVER_CHECK_TERM!(self, v);
            CVC5_API_RECOVERABLE_CHECK!(
                v.getKind() == Kind::CONSTANT,
                "expected a free constant as argument to isModelCoreSymbol."
            );
            self.slv().isModelCoreSymbol(v.getNode())
        })
    }

    /// Get the model
    pub fn getModel(&self, sorts: &[Sort], vars: &[Term]) -> String {
        CVC5_API_TRY_CATCH!({
            CVC5_API_RECOVERABLE_CHECK!(
                self.slv().getOptions().borrow().smt().produceModels,
                "cannot get model unless model generation is enabled ",
                "(try --",
                internal::options::smt::longName::produceModels,
                ")"
            );
            CVC5_API_RECOVERABLE_CHECK!(
                self.slv().isSmtModeSat(),
                "cannot get model unless after a SAT or UNKNOWN response."
            );
            CVC5_API_SOLVER_CHECK_SORTS!(self, sorts);
            for s in sorts {
                CVC5_API_RECOVERABLE_CHECK!(
                    s.isUninterpretedSort(),
                    "expected an uninterpreted sort as argument to ",
                    "getModel."
                );
            }
            CVC5_API_SOLVER_CHECK_TERMS!(self, vars);
            for v in vars {
                CVC5_API_RECOVERABLE_CHECK!(
                    v.getKind() == Kind::CONSTANT,
                    "expected a free constant as argument to getModel."
                );
            }
            self.slv().getModel(
                &Sort::sortVectorToTypeNodes(sorts),
                &Term::termVectorToNodes(vars),
            )
        })
    }

    /// Do quantifier elimination.
    pub fn getQuantifierElimination(&self, q: &Term) -> Term {
        CVC5_API_TRY_CATCH!({
            // eikon: cvc5 does not check this, and a query made here stays
            // asserted (docs/cvc5-changes.md, "A get-qe query stays asserted
            // without `--incremental`").
            CVC5_API_CHECK!(
                !self.slv().isQueryMade()
                    || self.slv().getOptions().borrow().base().incrementalSolving,
                "cannot make multiple queries unless incremental solving is enabled ",
                "(try --",
                internal::options::base::longName::incrementalSolving,
                ")"
            );
            CVC5_API_SOLVER_CHECK_TERM!(self, q);
            self.ensureWellFormedTerm(q);
            Term::new(
                self.nm(),
                &self.slv().getQuantifierElimination(q.getNode(), true),
            )
        })
    }

    /// Do partial quantifier elimination, which can be used for incrementally
    /// computing the result of a quantifier elimination.
    pub fn getQuantifierEliminationDisjunct(&self, q: &Term) -> Term {
        CVC5_API_TRY_CATCH!({
            // eikon: cvc5 does not check this, and a query made here stays
            // asserted (docs/cvc5-changes.md, "A get-qe query stays asserted
            // without `--incremental`").
            CVC5_API_CHECK!(
                !self.slv().isQueryMade()
                    || self.slv().getOptions().borrow().base().incrementalSolving,
                "cannot make multiple queries unless incremental solving is enabled ",
                "(try --",
                internal::options::base::longName::incrementalSolving,
                ")"
            );
            CVC5_API_SOLVER_CHECK_TERM!(self, q);
            self.ensureWellFormedTerm(q);
            Term::new(
                self.nm(),
                &self.slv().getQuantifierElimination(q.getNode(), false),
            )
        })
    }

    /// Declare a symbolic pool of terms with the given initial value.
    ///
    /// The returned pool has sort (Set S), where S is the given sort, but it
    /// can only be used in quantifier annotations: as a child of #INST_POOL,
    /// or as the second child of #INST_ADD_TO_POOL or #SKOLEM_ADD_TO_POOL.
    /// Using it as a set is an error.
    pub fn declarePool(&self, symbol: &str, sort: &Sort, initValue: &[Term]) -> Term {
        CVC5_API_TRY_CATCH!({
            CVC5_API_SOLVER_CHECK_SORT!(self, sort);
            CVC5_API_SOLVER_CHECK_TERMS!(self, initValue);
            let setType = self.d_tm.d_nm.mkSetType(&sort.d_type);
            // Pools are global symbols, so we use a constant rather than a
            // variable.
            let pool = self.d_tm.mkConstHelper(&setType, Some(symbol), Some(true));
            let initv = Term::termVectorToNodes(initValue);
            self.slv().declarePool(&pool, &initv);
            Term::new(self.nm(), &pool)
        })
    }

    /// Set a function terminator.
    ///
    /// eikon: the solver shares the terminator, where cvc5 keeps a pointer
    /// to the caller's (docs/porting.md, "The API's objects").
    pub fn setTerminator(&self, terminator: Option<Rc<dyn Terminator>>) {
        CVC5_API_TRY_CATCH!({
            *self.d_terminator.borrow_mut() = terminator.clone();
            match terminator {
                None => self.slv().setTerminator(None),
                Some(t) => self
                    .slv()
                    .setTerminator(Some(Rc::new(move || t.terminate()))),
            }
        })
    }

    /// Pop (a) level(s) from the assertion stack.
    pub fn pop(&self, nscopes: Option<u32>) {
        CVC5_API_TRY_CATCH!({
            let nscopes = nscopes.unwrap_or(1);
            CVC5_API_CHECK!(
                self.slv().getOptions().borrow().base().incrementalSolving,
                "cannot pop when not solving incrementally (use --",
                internal::options::base::longName::incrementalSolving,
                ")"
            );
            CVC5_API_CHECK!(
                nscopes as usize <= self.slv().getNumUserLevels(),
                "cannot pop beyond first pushed context"
            );
            for _ in 0..nscopes {
                self.slv().pop();
            }
        })
    }

    /// Get an interpolant.
    pub fn getInterpolant(&self, conj: &Term) -> Term {
        CVC5_API_TRY_CATCH!({
            CVC5_API_SOLVER_CHECK_TERM!(self, conj);
            self.ensureWellFormedTerm(conj);
            CVC5_API_CHECK!(
                self.slv().getOptions().borrow().smt().produceInterpolants,
                "cannot get interpolant unless interpolants are enabled (try ",
                "--",
                internal::options::smt::longName::produceInterpolants,
                ")"
            );
            let nullType = internal::TypeNode::null();
            let result = self.slv().getInterpolant(&conj.d_node, &nullType);
            Term::new(self.nm(), &result)
        })
    }

    /// Get an interpolant.
    pub fn getInterpolant_grammar(&self, conj: &Term, grammar: &Grammar) -> Term {
        CVC5_API_TRY_CATCH!({
            CVC5_API_SOLVER_CHECK_TERM!(self, conj);
            self.ensureWellFormedTerm(conj);
            CVC5_API_SOLVER_CHECK_GRAMMAR!(self, grammar);
            CVC5_API_CHECK!(
                self.slv().getOptions().borrow().smt().produceInterpolants,
                "cannot get interpolant unless interpolants are enabled (try ",
                "--",
                internal::options::smt::longName::produceInterpolants,
                ")"
            );
            {
                let g = grammar.d_grammar.as_ref().unwrap().borrow();
                for sym in g.getNtSyms() {
                    CVC5_API_CHECK!(
                        !g.getRulesFor(sym).is_empty(),
                        "invalid grammar, must have at least one rule for each ",
                        "non-terminal symbol"
                    );
                }
            }
            let result = self
                .slv()
                .getInterpolant(&conj.d_node, &grammar.resolve().d_type);
            Term::new(self.nm(), &result)
        })
    }

    /// Get the next interpolant.
    pub fn getInterpolantNext(&self) -> Term {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK!(
                self.slv().getOptions().borrow().smt().produceInterpolants,
                "cannot get interpolant unless interpolants are enabled (try ",
                "--",
                internal::options::smt::longName::produceInterpolants,
                ")"
            );
            CVC5_API_CHECK!(
                self.slv().getOptions().borrow().base().incrementalSolving,
                "cannot get next interpolant when not solving incrementally (try ",
                "--",
                internal::options::base::longName::incrementalSolving,
                ")"
            );
            let result = self.slv().getInterpolantNext();
            Term::new(self.nm(), &result)
        })
    }

    /// Get an abduct.
    pub fn getAbduct(&self, conj: &Term) -> Term {
        CVC5_API_TRY_CATCH!({
            CVC5_API_SOLVER_CHECK_TERM!(self, conj);
            self.ensureWellFormedTerm(conj);
            CVC5_API_CHECK!(
                self.slv().getOptions().borrow().smt().produceAbducts,
                "cannot get abduct unless abducts are enabled (try --",
                internal::options::smt::longName::produceAbducts,
                ")"
            );
            let nullType = internal::TypeNode::null();
            let result = self.slv().getAbduct(&conj.d_node, &nullType);
            Term::new(self.nm(), &result)
        })
    }

    /// Get an abduct.
    pub fn getAbduct_grammar(&self, conj: &Term, grammar: &Grammar) -> Term {
        CVC5_API_TRY_CATCH!({
            CVC5_API_SOLVER_CHECK_TERM!(self, conj);
            self.ensureWellFormedTerm(conj);
            CVC5_API_SOLVER_CHECK_GRAMMAR!(self, grammar);
            CVC5_API_CHECK!(
                self.slv().getOptions().borrow().smt().produceAbducts,
                "cannot get abduct unless abducts are enabled (try --",
                internal::options::smt::longName::produceAbducts,
                ")"
            );
            {
                let g = grammar.d_grammar.as_ref().unwrap().borrow();
                for sym in g.getNtSyms() {
                    CVC5_API_CHECK!(
                        !g.getRulesFor(sym).is_empty(),
                        "invalid grammar, must have at least one rule for each ",
                        "non-terminal symbol"
                    );
                }
            }
            let result = self
                .slv()
                .getAbduct(&conj.d_node, &grammar.resolve().d_type);
            Term::new(self.nm(), &result)
        })
    }

    /// Get the next abduct.
    pub fn getAbductNext(&self) -> Term {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK!(
                self.slv().getOptions().borrow().smt().produceAbducts,
                "cannot get next abduct unless abducts are enabled (try ",
                "--",
                internal::options::smt::longName::produceAbducts,
                ")"
            );
            CVC5_API_CHECK!(
                self.slv().getOptions().borrow().base().incrementalSolving,
                "cannot get next abduct when not solving incrementally (try ",
                "--",
                internal::options::base::longName::incrementalSolving,
                ")"
            );
            let result = self.slv().getAbductNext();
            Term::new(self.nm(), &result)
        })
    }

    /// Block the current model.
    pub fn blockModel(&self, mode: modes::BlockModelsMode) {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK!(
                self.slv().getOptions().borrow().smt().produceModels,
                "cannot get value unless model generation is enabled ",
                "(try --",
                internal::options::smt::longName::produceModels,
                ")"
            );
            CVC5_API_RECOVERABLE_CHECK!(
                self.slv().isSmtModeSat(),
                "can only block model after SAT or UNKNOWN response."
            );
            self.slv().blockModel(mode);
        })
    }

    /// Block the current model values of (at least) the values in terms.
    pub fn blockModelValues(&self, terms: &[Term]) {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK!(
                self.slv().getOptions().borrow().smt().produceModels,
                "cannot get value unless model generation is enabled ",
                "(try --",
                internal::options::smt::longName::produceModels,
                ")"
            );
            CVC5_API_RECOVERABLE_CHECK!(
                self.slv().isSmtModeSat(),
                "can only block model values after SAT or UNKNOWN response."
            );
            CVC5_API_ARG_SIZE_CHECK_EXPECTED!(!terms.is_empty(), terms, "a non-empty set of terms");
            CVC5_API_SOLVER_CHECK_TERMS!(self, terms);
            self.ensureWellFormedTerms(terms);
            self.slv().blockModelValues(&Term::termVectorToNodes(terms));
        })
    }

    /// Return a string that contains information about all instantiations
    /// made by the quantifiers module.
    pub fn getInstantiations(&self) -> String {
        CVC5_API_TRY_CATCH!({
            let mode = self.slv().getSmtMode();
            CVC5_API_RECOVERABLE_CHECK!(
                mode == internal::smt::smt_mode::SmtMode::UNSAT
                    || mode == internal::smt::smt_mode::SmtMode::SAT
                    || mode == internal::smt::smt_mode::SmtMode::SAT_UNKNOWN,
                "cannot get instantiations unless after a UNSAT, SAT or UNKNOWN ",
                "response."
            );
            let mut ss = internal::base::ostream::stringstream::new();
            self.slv().printInstantiations(&mut ss);
            ss.str()
        })
    }

    /// Push (a) level(s) to the assertion stack.
    pub fn push(&self, nscopes: Option<u32>) {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK!(
                self.slv().getOptions().borrow().base().incrementalSolving,
                "cannot push when not solving incrementally (use --",
                internal::options::base::longName::incrementalSolving,
                ")"
            );
            for _ in 0..nscopes.unwrap_or(1) {
                self.slv().push();
            }
        })
    }

    /// Remove all assertions.
    pub fn resetAssertions(&self) {
        CVC5_API_TRY_CATCH!({ self.slv().resetAssertions() })
    }

    /// Set info.
    pub fn setInfo(&self, keyword: &str, value: &str) {
        CVC5_API_TRY_CATCH!({
            CVC5_API_UNSUPPORTED_CHECK!(
                keyword == "source"
                    || keyword == "category"
                    || keyword == "difficulty"
                    || keyword == "filename"
                    || keyword == "license"
                    || keyword == "name"
                    || keyword == "notes"
                    || keyword == "smt-lib-version"
                    || keyword == "status",
                "unrecognized keyword: ",
                keyword,
                ", expected 'source', 'category', 'difficulty', ",
                "'filename', 'license', 'name', ",
                "'notes', 'smt-lib-version' or 'status'"
            );
            CVC5_API_RECOVERABLE_ARG_CHECK_EXPECTED!(
                keyword != "smt-lib-version"
                    || value == "2"
                    || value == "2.0"
                    || value == "2.5"
                    || value == "2.6"
                    || value == "2.7",
                value,
                "'2.0', '2.5', '2.6', '2.7'"
            );
            CVC5_API_ARG_CHECK_EXPECTED!(
                keyword != "status" || value == "sat" || value == "unsat" || value == "unknown",
                value,
                "'sat', 'unsat' or 'unknown'"
            );
            if keyword == "filename" {
                // only the Solver object has non-const access to the original options
                self.d_originalOptions.borrow_mut().write_driver().filename = value.to_string();
            }
            self.slv().setInfo(keyword, value);
        })
    }

    /// Set logic.
    pub fn setLogic(&self, logic: &str) {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK!(
                !self.slv().isLogicSet(),
                "invalid call to 'setLogic', logic is already set"
            );
            CVC5_API_CHECK!(
                !self.slv().isFullyInited(),
                "invalid call to 'setLogic', solver is already fully initialized"
            );
            let linfo = internal::theory::logic_info::LogicInfo::fromLogicString(logic);
            self.slv().setLogic(&linfo);
        })
    }

    /// Determine if `setLogic()` has been called.
    pub fn isLogicSet(&self) -> bool {
        CVC5_API_TRY_CATCH!({ self.slv().isLogicSet() })
    }

    /// Get the logic set the solver.
    pub fn getLogic(&self) -> String {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK!(
                self.slv().isLogicSet(),
                "invalid call to 'getLogic', logic has not yet been set"
            );
            self.slv().getUserLogicInfo().getLogicString()
        })
    }

    /// Set option.
    pub fn setOption(&self, option: &str, value: &str) {
        CVC5_API_TRY_CATCH!({
            let options = internal::options::getNames();
            CVC5_API_UNSUPPORTED_CHECK!(
                option.contains("command-verbosity") || options.iter().any(|o| o == option),
                "unrecognized option: ",
                option,
                '.'
            );
            // this list includes options that are prescribed to be changable in any
            // context based on the SMT-LIB standard, as well as options (e.g. tlimit-per)
            // that have no impact on solver initialization or imply other options.
            const mutableOpts: [&str; 6] = [
                "diagnostic-output-channel",
                "print-success",
                "regular-output-channel",
                "reproducible-resource-limit",
                "verbosity",
                "tlimit-per",
            ];
            if !mutableOpts.contains(&option) {
                CVC5_API_CHECK!(
                    !self.slv().isFullyInited(),
                    "invalid call to 'setOption' for option '",
                    option,
                    "', solver is already fully initialized"
                );
            }
            // mark that the option originated from the user here
            self.slv().setOption(option, value, Some(true));
        })
    }

    /// Append `symbol` to the current list of universal variables.
    pub fn declareSygusVar(&self, symbol: &str, sort: &Sort) -> Term {
        CVC5_API_TRY_CATCH!({
            CVC5_API_SOLVER_CHECK_SORT!(self, sort);
            CVC5_API_CHECK!(
                self.slv().getOptions().borrow().quantifiers().sygus,
                "cannot call declareSygusVar unless sygus is enabled (use --",
                internal::options::quantifiers::longName::sygus,
                ")"
            );
            let res = self.d_tm.mkVarHelper(&sort.d_type, Some(symbol));
            self.slv().declareSygusVar(&res);
            Term::new(self.nm(), &res)
        })
    }

    /// Synthesize n-ary function.
    pub fn synthFun(&self, symbol: &str, boundVars: &[Term], sort: &Sort) -> Term {
        CVC5_API_TRY_CATCH!({
            CVC5_API_SOLVER_CHECK_BOUND_VARS!(self, boundVars);
            CVC5_API_SOLVER_CHECK_SORT!(self, sort);
            CVC5_API_CHECK!(
                self.slv().getOptions().borrow().quantifiers().sygus,
                "cannot call synthFun unless sygus is enabled (use --",
                internal::options::quantifiers::longName::sygus,
                ")"
            );
            self.synthFunHelper(symbol, boundVars, sort, None)
        })
    }

    /// Synthesize n-ary function following specified syntactic constraints.
    pub fn synthFun_grammar(
        &self,
        symbol: &str,
        boundVars: &[Term],
        sort: Sort,
        grammar: &Grammar,
    ) -> Term {
        CVC5_API_TRY_CATCH!({
            CVC5_API_SOLVER_CHECK_BOUND_VARS!(self, boundVars);
            CVC5_API_SOLVER_CHECK_SORT!(self, sort);
            CVC5_API_SOLVER_CHECK_GRAMMAR!(self, grammar);
            CVC5_API_CHECK!(
                self.slv().getOptions().borrow().quantifiers().sygus,
                "cannot call synthFun unless sygus is enabled (use --",
                internal::options::quantifiers::longName::sygus,
                ")"
            );
            self.synthFunHelper(symbol, boundVars, &sort, Some(grammar))
        })
    }

    /// Add a forumla to the set of Sygus constraints.
    pub fn addSygusConstraint(&self, term: &Term) {
        CVC5_API_TRY_CATCH!({
            CVC5_API_SOLVER_CHECK_TERM!(self, term);
            CVC5_API_ARG_CHECK_EXPECTED!(
                CVC5_EQUAL!(term.d_node.getType(None), self.d_tm.d_nm.booleanType()),
                term,
                "boolean term"
            );
            CVC5_API_CHECK!(
                self.slv().getOptions().borrow().quantifiers().sygus,
                "cannot addSygusConstraint unless sygus is enabled (use --",
                internal::options::quantifiers::longName::sygus,
                ")"
            );
            self.slv().assertSygusConstraint(&term.d_node, Some(false));
        })
    }

    /// Get the list of sygus constraints.
    pub fn getSygusConstraints(&self) -> Vec<Term> {
        CVC5_API_TRY_CATCH!({
            let constraints = self.slv().getSygusConstraints();
            Term::nodeVectorToTerms(&self.nm(), &constraints)
        })
    }

    /// Add a forumla to the set of Sygus assumptions.
    pub fn addSygusAssume(&self, term: &Term) {
        CVC5_API_TRY_CATCH!({
            CVC5_API_SOLVER_CHECK_TERM!(self, term);
            CVC5_API_ARG_CHECK_EXPECTED!(
                CVC5_EQUAL!(term.d_node.getType(None), self.d_tm.d_nm.booleanType()),
                term,
                "boolean term"
            );
            CVC5_API_CHECK!(
                self.slv().getOptions().borrow().quantifiers().sygus,
                "cannot addSygusAssume unless sygus is enabled (use --",
                internal::options::quantifiers::longName::sygus,
                ")"
            );
            self.slv().assertSygusConstraint(&term.d_node, Some(true));
        })
    }

    /// Get the list of sygus assumptions.
    pub fn getSygusAssumptions(&self) -> Vec<Term> {
        CVC5_API_TRY_CATCH!({
            let assumptions = self.slv().getSygusAssumptions();
            Term::nodeVectorToTerms(&self.nm(), &assumptions)
        })
    }

    /// Add a set of Sygus constraints to the current state that correspond to
    /// an invariant synthesis problem.
    pub fn addSygusInvConstraint(&self, inv: &Term, pre: &Term, trans: &Term, post: &Term) {
        CVC5_API_TRY_CATCH!({
            CVC5_API_SOLVER_CHECK_TERM!(self, inv);
            CVC5_API_SOLVER_CHECK_TERM!(self, pre);
            CVC5_API_SOLVER_CHECK_TERM!(self, trans);
            CVC5_API_SOLVER_CHECK_TERM!(self, post);

            CVC5_API_ARG_CHECK_EXPECTED!(inv.d_node.getType(None).isFunction(), inv, "a function");

            let invType = inv.d_node.getType(None);

            CVC5_API_ARG_CHECK_EXPECTED!(invType.getRangeType().isBoolean(), inv, "boolean range");

            CVC5_API_CHECK!(
                pre.d_node.getType(None) == invType,
                "expected inv and pre to have the same sort"
            );

            CVC5_API_CHECK!(
                post.d_node.getType(None) == invType,
                "expected inv and post to have the same sort"
            );
            CVC5_API_CHECK!(
                self.slv().getOptions().borrow().quantifiers().sygus,
                "cannot addSygusInvConstraint unless sygus is enabled (use --",
                internal::options::quantifiers::longName::sygus,
                ")"
            );

            let invArgTypes = invType.getArgTypes();

            let n = invArgTypes.len();
            let mut expectedTypes = Vec::with_capacity(2 * n + 1);

            let mut i = 0;
            while i < 2 * n {
                expectedTypes.push(invArgTypes[i % n].clone());
                expectedTypes.push(invArgTypes[(i + 1) % n].clone());
                i += 2;
            }

            expectedTypes.push(invType.getRangeType());
            let expectedTransType = self.d_tm.d_nm.mkFunctionType_sorts(&expectedTypes);

            CVC5_API_CHECK!(
                trans.d_node.getType(None) == expectedTransType,
                "expected the sort of trans sort to be ",
                invType
            );

            self.slv().assertSygusInvConstraint(
                &inv.d_node,
                &pre.d_node,
                &trans.d_node,
                &post.d_node,
            );
        })
    }

    /// Try to find a solution for the synthesis conjecture corresponding to
    /// the current list of functions-to-synthesize, universal variables and
    /// constraints.
    pub fn checkSynth(&self) -> SynthResult {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK!(
                self.slv().getOptions().borrow().quantifiers().sygus,
                "cannot check for a synthesis solution unless sygus is enabled (use --",
                internal::options::quantifiers::longName::sygus,
                ")"
            );
            CVC5_API_CHECK!(
                !self.slv().isQueryMade()
                    || self.slv().getOptions().borrow().base().incrementalSolving,
                "cannot make multiple check synthesis solution calls unless ",
                "incremental solving is ",
                "enabled (try --",
                internal::options::base::longName::incrementalSolving,
                ")"
            );
            SynthResult::new(&self.slv().checkSynth(None))
        })
    }

    /// Try to find a next solution for the synthesis conjecture corresponding
    /// to the current list of functions-to-synthesize, universal variables and
    /// constraints.
    pub fn checkSynthNext(&self) -> SynthResult {
        CVC5_API_TRY_CATCH!({
            CVC5_API_CHECK!(
                self.slv().getOptions().borrow().quantifiers().sygus,
                "cannot check for a next synth solution unless sygus is enabled (use ",
                "--",
                internal::options::quantifiers::longName::sygus,
                ")"
            );
            CVC5_API_CHECK!(
                self.slv().getOptions().borrow().base().incrementalSolving,
                "cannot check for a next synthesis solution when not solving ",
                "incrementally (use ",
                "--",
                internal::options::base::longName::incrementalSolving,
                ")"
            );
            SynthResult::new(&self.slv().checkSynth(Some(true)))
        })
    }

    /// Get the synthesis solution of the given term.
    pub fn getSynthSolution(&self, term: &Term) -> Term {
        CVC5_API_TRY_CATCH!({
            CVC5_API_SOLVER_CHECK_TERM!(self, term);

            let mut map = BTreeMap::new();
            CVC5_API_CHECK!(
                self.slv().getSynthSolutions(&mut map),
                "solver is not in a state immediately preceded by a ",
                "successful call to checkSynth"
            );

            let it = map.get(&*term.d_node);

            CVC5_API_CHECK!(it.is_some(), "synthesis solution not found for given term");
            Term::new(self.nm(), it.unwrap())
        })
    }

    /// Get the synthesis solutions of the given terms.
    pub fn getSynthSolutions(&self, terms: &[Term]) -> Vec<Term> {
        CVC5_API_TRY_CATCH!({
            CVC5_API_ARG_SIZE_CHECK_EXPECTED!(!terms.is_empty(), terms, "non-empty vector");
            CVC5_API_SOLVER_CHECK_TERMS!(self, terms);

            let mut map = BTreeMap::new();
            CVC5_API_CHECK!(
                self.slv().getSynthSolutions(&mut map),
                "solver is not in a state immediately preceded by a ",
                "successful call to checkSynth"
            );

            let mut synthSolution = Vec::with_capacity(terms.len());

            for (i, t) in terms.iter().enumerate() {
                let it = map.get(&*t.d_node);

                CVC5_API_CHECK!(
                    it.is_some(),
                    "synthesis solution not found for term at index ",
                    i
                );

                synthSolution.push(Term::new(self.nm(), it.unwrap()));
            }

            synthSolution
        })
    }

    /// Find a target term of interest using sygus enumeration, with no
    /// provided grammar.
    pub fn findSynth(&self, fst: modes::FindSynthTarget) -> Term {
        CVC5_API_TRY_CATCH!({
            Term::new(
                self.nm(),
                &self.slv().findSynth(fst, &internal::TypeNode::null()),
            )
        })
    }

    /// Find a target term of interest using sygus enumeration with a provided
    /// grammar.
    pub fn findSynth_grammar(&self, fst: modes::FindSynthTarget, grammar: &Grammar) -> Term {
        CVC5_API_TRY_CATCH!({
            CVC5_API_SOLVER_CHECK_GRAMMAR!(self, grammar);
            {
                let g = grammar.d_grammar.as_ref().unwrap().borrow();
                for sym in g.getNtSyms() {
                    CVC5_API_CHECK!(
                        !g.getRulesFor(sym).is_empty(),
                        "invalid grammar, must have at least one rule for each ",
                        "non-terminal symbol"
                    );
                }
            }
            Term::new(
                self.nm(),
                &self.slv().findSynth(fst, &grammar.resolve().d_type),
            )
        })
    }

    /// Try to find a next target term of interest using sygus enumeration.
    pub fn findSynthNext(&self) -> Term {
        CVC5_API_TRY_CATCH!({ Term::new(self.nm(), &self.slv().findSynthNext()) })
    }

    /// Get a snapshot of the current state of the statistic values of this
    /// solver.
    pub fn getStatistics(&self) -> Statistics {
        Statistics::new(&self.slv().getStatisticsRegistry())
    }

    /// Determines if the output stream for the given tag is enabled.
    pub fn isOutputOn(&self, tag: &str) -> bool {
        // `isOutputOn(tag)` may raise an `OptionException`, which we do not want to
        // forward as such. We thus do not use the standard exception handling macros
        // here but roll our own.
        match catch(|| self.slv().getEnv().isOutputOn_name(tag)) {
            Ok(b) => b,
            Err(e) if e.is::<internal::base::exception::Exception>() => {
                throw!(CVC5ApiException::new(format!("invalid output tag {tag}")))
            }
            Err(e) => rethrow(e),
        }
    }

    /// Get an output stream for the given tag.
    pub fn getOutput(&self, tag: &str) -> Rc<RefCell<dyn internal::base::ostream::ostream>> {
        // `output(tag)` may raise an `OptionException`, which we do not want to
        // forward as such. We thus do not use the standard exception handling macros
        // here but roll our own.
        match catch(|| self.slv().getEnv().output_name(tag)) {
            Ok(o) => o,
            Err(e) if e.is::<internal::base::exception::Exception>() => {
                throw!(CVC5ApiException::new(format!("invalid output tag {tag}")))
            }
            Err(e) => rethrow(e),
        }
    }

    /// Get a string representation of the version of this solver.
    pub fn getVersion(&self) -> String {
        CVC5_API_TRY_CATCH!({ internal::base::configuration::Configuration::getVersionString() })
    }

    /// Get the associated term manager instance
    pub fn getTermManager(&self) -> &TermManager {
        &self.d_tm
    }
}

/* -------------------------------------------------------------------------- */
/* std::hash                                                                  */
/* -------------------------------------------------------------------------- */

impl KindHashFunction {
    /// Hashes a Kind to a size_t.
    pub fn hash(k: Kind) -> usize {
        k as usize
    }
}

impl SortKindHashFunction {
    /// Hashes a SortKind to a size_t.
    pub fn hash(k: SortKind) -> usize {
        k as usize
    }
}

impl OpHashFunction {
    /// Hashes a Op to a size_t.
    pub fn hash(t: &Op) -> usize {
        if t.isIndexedHelper() {
            internal::expr::node::NodeHashFunction::hash(&internal::TNode::from(&*t.d_node))
        } else {
            KindHashFunction::hash(t.d_kind)
        }
    }
}

impl SortHashFunction {
    /// Hashes a Sort to a size_t.
    pub fn hash(s: &Sort) -> usize {
        internal::expr::type_node::TypeNodeHashFunction::hash(&s.d_type)
    }
}

impl TermHashFunction {
    /// Hashes a Term to a size_t.
    pub fn hash(t: &Term) -> usize {
        internal::expr::node::NodeHashFunction::hash(&internal::TNode::from(&*t.d_node))
    }
}

impl DatatypeConstructorDeclHashFunction {
    /// Hashes a DatatypeConstructorDecl to a size_t.
    pub fn hash(decl: &DatatypeConstructorDecl) -> usize {
        if decl.isNull() {
            return 0;
        }
        internal::expr::dtype_cons::DTypeConstructorHashFunction::hash(
            decl.d_ctor.as_ref().unwrap(),
        )
    }
}

impl DatatypeDeclHashFunction {
    /// Hashes a DatatypeDecl to a size_t.
    pub fn hash(decl: &DatatypeDecl) -> usize {
        if decl.isNull() {
            return 0;
        }
        internal::expr::dtype::DTypeHashFunction::hash(decl.d_dtype.as_ref().unwrap())
    }
}

impl DatatypeSelectorHashFunction {
    /// Hashes a DatatypeSelector to a size_t.
    pub fn hash(sel: &DatatypeSelector) -> usize {
        if sel.isNull() {
            return 0;
        }
        internal::expr::dtype_selector::DTypeSelectorHashFunction::hash(
            sel.d_stor.as_ref().unwrap(),
        )
    }
}

impl DatatypeConstructorHashFunction {
    /// Hashes a DatatypeConstructor to a size_t.
    pub fn hash(cons: &DatatypeConstructor) -> usize {
        if cons.isNull() {
            return 0;
        }
        internal::expr::dtype_cons::DTypeConstructorHashFunction::hash(
            cons.d_ctor.as_ref().unwrap(),
        )
    }
}

impl DatatypeHashFunction {
    /// Hashes a Datatype to a size_t.
    pub fn hash(dt: &Datatype) -> usize {
        if dt.isNull() {
            return 0;
        }
        internal::expr::dtype::DTypeHashFunction::hash(dt.d_dtype.as_ref().unwrap())
    }
}

impl ProofHashFunction {
    /// Hashes a Proof to a size_t.
    pub fn hash(proof: &Proof) -> usize {
        if proof.isNull() {
            return 0;
        }
        internal::proof::proof_node::ProofNodeHashFunction::hash_node(
            proof.d_proofNode.as_ref().unwrap(),
        )
    }
}

impl GrammarHashFunction {
    /// Hashes a Grammar to a size_t.
    pub fn hash(grammar: &Grammar) -> usize {
        if grammar.isNull() {
            return 0;
        }
        internal::expr::sygus_grammar::SygusGrammarHashFunction::hash(
            &grammar.d_grammar.as_ref().unwrap().borrow(),
        )
    }
}

/// eikon: `Hash` calls the class's `std::hash`, so that the classes are keys
/// of `HashMap`s as they are of `std::unordered_map`s.
macro_rules! hash_by_function {
    ($($t:ty => $f:ident),* $(,)?) => {$(
        impl Hash for $t {
            fn hash<H: Hasher>(&self, state: &mut H) {
                state.write_usize($f::hash(self));
            }
        }
    )*};
}

hash_by_function!(
    Result => ResultHashFunction,
    SynthResult => SynthResultHashFunction,
    Op => OpHashFunction,
    Sort => SortHashFunction,
    Term => TermHashFunction,
    DatatypeConstructorDecl => DatatypeConstructorDeclHashFunction,
    DatatypeDecl => DatatypeDeclHashFunction,
    DatatypeSelector => DatatypeSelectorHashFunction,
    DatatypeConstructor => DatatypeConstructorHashFunction,
    Datatype => DatatypeHashFunction,
    Proof => ProofHashFunction,
    Grammar => GrammarHashFunction,
);
