//! Port of src/theory/step.{h,cpp}.
//!
//! The steps of the theories that implement a strategy (theory/strategy).
//! Left out, as safe mode never reaches them (docs/porting.md, "Safe mode
//! decides the scope"): the steps of bags, which safe mode disables, and those
//! of the sets solver that run only with what safe mode excludes, whose
//! methods do nothing without it (see theory/sets/strategy):
//! SETS_CHECK_CARDINALITY (set cardinality), SETS_CHECK_RELATIONS and
//! SETS_CHECK_TRANSITIVE_CLOSURE_DOWN and _UP (relations), SETS_CHECK_FILTER,
//! SETS_CHECK_MAP and SETS_CHECK_GROUP (operators that take a function or
//! relations) and SETS_CHECK_COMPREHENSION (the extended set operators). The
//! enumeration is numbered without them.

use std::fmt;

/// inference steps
///
/// Corresponds to a step in the overall strategy of a theory solver.
/// This enums contains steps for all theory solvers that implement a
/// strategy.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum Step {
    // placeholder specfying no inference step
    NONE,

    // indicates that the strategy should break if lemmas or facts are added
    BREAK,
    // reset the per-pass full-effort state
    SETS_CHECK_RESET,
    // check basic sets operations
    SETS_CHECK_BASIC,
    // check disequalities
    SETS_CHECK_DISEQUALITY,
    // unknown inference step
    UNKNOWN,
}

impl fmt::Display for Step {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        out.write_str(match self {
            Step::NONE => "NONE",
            Step::BREAK => "BREAK",
            Step::SETS_CHECK_RESET => "SETS_CHECK_RESET",
            Step::SETS_CHECK_BASIC => "SETS_CHECK_BASIC",
            Step::SETS_CHECK_DISEQUALITY => "SETS_CHECK_DISEQUALITY",
            Step::UNKNOWN => "?",
        })
    }
}
