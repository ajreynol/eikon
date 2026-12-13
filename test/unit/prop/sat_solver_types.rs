//! SAT representation regressions for src/prop/sat_solver_types.rs.

use eikon::proof::clause_id::{ClauseIdEmpty, ClauseIdError, ClauseIdUndef};
use eikon::prop::sat_solver_types::{
    SAT_VALUE_FALSE, SAT_VALUE_TRUE, SAT_VALUE_UNKNOWN, SatClause, SatLiteral,
    SatLiteralHashFunction, SatValue, invertValue, undefSatLiteral, undefSatVariable,
};
use eikon::util::hash::HashSet;

#[test]
fn sat_literal_preserves_polarity_and_the_undefined_variable() {
    let positive = SatLiteral::new(21, false);
    let negative = !positive;
    assert_eq!(negative, SatLiteral::new(21, true));
    assert_eq!(!negative, positive);
    assert_eq!(negative.toInt(), 43);
    assert_eq!(negative.getSatVariable(), 21);
    assert_eq!(SatLiteralHashFunction::hash(&negative), 43);
    assert!(negative.isNegated());
    assert!(!negative.isNull());

    assert_eq!(SatLiteral::default(), undefSatLiteral);
    let negated_undef = !undefSatLiteral;
    assert_ne!(negated_undef, undefSatLiteral);
    assert_eq!(negated_undef.toInt(), u64::MAX);
    assert_eq!(negated_undef.getSatVariable(), undefSatVariable);
    assert!(undefSatLiteral.isNull() && negated_undef.isNull());
    assert_eq!(!negated_undef, undefSatLiteral);

    let mut set = HashSet::default();
    assert!(set.insert(positive));
    assert!(set.insert(negative));
    assert!(!set.insert(!negative));
}

#[test]
fn sat_clauses_order_literals_and_print_in_stored_order() {
    let a = SatLiteral::new(3, false);
    let b = SatLiteral::new(5, false);
    assert!(a < !a && !a < b && b < undefSatLiteral);
    let empty = SatClause::default();
    let unit = SatClause(vec![a]);
    let mut clause = SatClause(vec![a, !b]);
    assert!(empty < unit && unit < clause);
    clause.push(a);
    assert_eq!(clause.to_string(), "clause: 3 ~5 3;");
    assert_eq!(empty.to_string(), "clause:;");
    assert_eq!((!b).toString(), "~5");
}

#[test]
fn sat_truth_values_and_reserved_clause_ids_match_the_reference() {
    assert_eq!(SatValue::default(), SAT_VALUE_UNKNOWN);
    assert_eq!(!SAT_VALUE_UNKNOWN, SAT_VALUE_UNKNOWN);
    assert_eq!(!SAT_VALUE_TRUE, SAT_VALUE_FALSE);
    assert_eq!(invertValue(SAT_VALUE_FALSE), SAT_VALUE_TRUE);
    assert_eq!(
        format!("{SAT_VALUE_UNKNOWN} {SAT_VALUE_TRUE} {SAT_VALUE_FALSE}"),
        "_ 1 0"
    );
    assert_eq!(
        [ClauseIdEmpty, ClauseIdUndef, ClauseIdError],
        [0xffff_ffff, 0xffff_fffe, 0xffff_fffd]
    );
}
