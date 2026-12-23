//! eikon: no counterpart in cvc5. Tests src/smt/set_defaults.rs against the
//! reference binary: for each logic, the values that `get-option` prints
//! after `(set-logic L) (check-sat)` (the check-sat makes the solver run
//! SetDefaults), with cvc5's defaults and with `--check-proofs`. eikon's
//! defaults check proofs (docs/porting.md, "The rule for `unsat`"), so they
//! are compared with cvc5 given `--check-proofs`, and eikon given
//! `--no-check-proofs` with cvc5 as it is. The rows were printed by the safe
//! binary at the pin with this script:
//!
//! ```sh
//! for L in QF_UF QF_LIA ...; do
//!   printf "(set-logic $L)\n(check-sat)\n" > p.smt2
//!   for o in $OPTS; do printf "(get-option :$o)\n" >> p.smt2; done
//!   for m in "" "--check-proofs"; do deps/cvc5/build/bin/cvc5 $m p.smt2; done
//! done
//! ```
//!
//! The binary's driver runs without incremental solving, as the test does.
//!
//! Some of the options are internal settings in eikon, which cvc5 has as
//! expert options and sets itself (docs/porting.md, "Safe mode decides the
//! scope"): `get-option` names them on the binary, and the test reads their
//! fields (`internalValue`).

use eikon::NodeManager;
use eikon::Options;
use eikon::options;
use eikon::smt::env::Env;
use eikon::smt::set_defaults::SetDefaults;
use eikon::theory::logic_info::LogicInfo;

/// The options compared, in the order of the values in each row.
const OPTS: &[&str] = &[
    "produce-proofs",
    "check-proofs",
    "proof-mode",
    "unsat-cores-mode",
    "produce-unsat-cores",
    "simplification",
    "decision",
    "repeat-simp",
    "unconstrained-simp",
    "ackermann",
    "theoryof-mode",
    "minisat-simplification",
    "sygus-inst",
    "cegqi",
    "bv-solver",
    "check-proofs-complete",
    "proof-granularity",
    "produce-assertions",
    "arith-rewrite-equalities",
    "heuristic-pivots",
    "pivot-threshold",
    "standard-effort-variable-order-pivots",
    "nl-ext-tplanes-interleave",
    "nl-rlv-assert-bounds",
    "arrays-eager-index",
    "quant-dsplit",
    "cbqi",
    "inst-no-entail",
    "inst-when",
    "strings-exp",
    "produce-models",
    "arrays-optimize-linear",
];

/// (logic, cvc5's defaults, cvc5 with --check-proofs)
const ROWS: &[(&str, &str, &str)] = &[
    (
        "QF_UF",
        "false false off off false batch internal false false false type all false false bitblast-internal false macro true false 5 2 -1 false true true none true true full-last-call false false true",
        "true true full-proof-strict sat-proof true batch internal false false false type all false false bitblast-internal true dsl-rewrite true false 5 2 -1 false true true none true true full-last-call false false true",
    ),
    (
        "QF_LIA",
        "false false off off false batch internal false false false type all false false bitblast-internal false macro true true 5 2 200 true true true none true true full-last-call false false true",
        "true true full-proof-strict sat-proof true batch internal false false false type all false false bitblast-internal true dsl-rewrite true true 5 2 200 true true true none true true full-last-call false false true",
    ),
    (
        "QF_LRA",
        "false false off off false batch stoponly false false false type all false false bitblast-internal false macro true true 0 2 200 false true true none true true full-last-call false false true",
        "true true full-proof-strict sat-proof true batch stoponly false false false type all false false bitblast-internal true dsl-rewrite true true 0 2 200 false true true none true true full-last-call false false true",
    ),
    (
        "QF_AUFBV",
        "false false off off false batch justification true true false type clause-elim false false bitblast-internal false macro true false 5 2 -1 false true true none true true full-last-call false false true",
        "true true full-proof-strict sat-proof true batch justification true false false type clause-elim false false bitblast-internal true dsl-rewrite true false 5 2 -1 false true true none true true full-last-call false false true",
    ),
    (
        "QF_BV",
        "false false off off false batch internal false false false type all false false bitblast-internal false macro true false 5 2 -1 false true true none true true full-last-call false false true",
        "true true full-proof-strict sat-proof true batch internal false false false type all false false bitblast-internal true dsl-rewrite true false 5 2 -1 false true true none true true full-last-call false false true",
    ),
    (
        "LIA",
        "false false off off false batch justification false false false type clause-elim false true bitblast-internal false macro true false 5 2 -1 true false true none false false last-call false false true",
        "true true full-proof-strict sat-proof true batch justification false false false type clause-elim false true bitblast-internal true dsl-rewrite true false 5 2 -1 true false true none false false last-call false false true",
    ),
    (
        "UFNIA",
        "false false off off false batch justification false false false term clause-elim false true bitblast-internal false macro true false 5 2 -1 false false true none true true full-last-call false false true",
        "true true full-proof-strict sat-proof true batch justification false false false term clause-elim false true bitblast-internal true dsl-rewrite true false 5 2 -1 false false true none true true full-last-call false false true",
    ),
    (
        "ALL",
        "false false off off false batch justification false false false type clause-elim false true bitblast-internal false macro true false 5 2 -1 false false true default true true full-last-call true false true",
        "true true full-proof-strict sat-proof true batch justification false false false type clause-elim false true bitblast-internal true dsl-rewrite true false 5 2 -1 false false true default true true full-last-call true false true",
    ),
    (
        "QF_S",
        "false false off off false batch justification false false false type clause-elim false true bitblast-internal false macro true false 5 2 -1 false false true none true true full-last-call true false true",
        "true true full-proof-strict sat-proof true batch justification false false false type clause-elim false true bitblast-internal true dsl-rewrite true false 5 2 -1 false false true none true true full-last-call true false true",
    ),
    (
        "QF_AUFLIA",
        "false false off off false batch stoponly false false false term clause-elim false false bitblast-internal false macro true false 5 2 -1 false true false none true true full-last-call false false true",
        "true true full-proof-strict sat-proof true batch stoponly false false false term clause-elim false false bitblast-internal true dsl-rewrite true false 5 2 -1 false true false none true true full-last-call false false true",
    ),
    (
        "QF_NIA",
        "false false off off false batch internal false false false type clause-elim false false bitblast-internal false macro true false 5 2 -1 false true true none true true full-last-call false false true",
        "true true full-proof-strict sat-proof true batch internal false false false type clause-elim false false bitblast-internal true dsl-rewrite true false 5 2 -1 false true true none true true full-last-call false false true",
    ),
    (
        "QF_UFIDL",
        "false false off off false batch internal false false false term all false false bitblast-internal false macro true false 5 2 -1 false true true none true true full-last-call false false true",
        "true true full-proof-strict sat-proof true batch internal false false false term all false false bitblast-internal true dsl-rewrite true false 5 2 -1 false true true none true true full-last-call false false true",
    ),
];

/// The value of the internal setting that cvc5 names `name`, as cvc5's
/// `get-option` prints it, or None if `name` is an option of eikon's.
fn internalValue(opts: &Options, name: &str) -> Option<String> {
    Some(match name {
        "proof-mode" => opts.smt().proofMode.to_string(),
        "unsat-cores-mode" => opts.smt().unsatCoresMode.to_string(),
        "repeat-simp" => opts.smt().repeatSimp.to_string(),
        "unconstrained-simp" => opts.smt().unconstrainedSimp.to_string(),
        "ackermann" => opts.smt().ackermann.to_string(),
        "theoryof-mode" => opts.theory().theoryOfMode.to_string(),
        "minisat-simplification" => opts.prop().minisatSimpMode.to_string(),
        "check-proofs-complete" => opts.proof().checkProofsComplete.to_string(),
        "proof-granularity" => opts.proof().proofGranularityMode.to_string(),
        "heuristic-pivots" => opts.arith().arithHeuristicPivots.to_string(),
        "pivot-threshold" => opts.arith().arithPivotThreshold.to_string(),
        "standard-effort-variable-order-pivots" => {
            opts.arith().arithStandardCheckVarOrderPivots.to_string()
        }
        "nl-rlv-assert-bounds" => opts.arith().nlRlvAssertBounds.to_string(),
        "arrays-optimize-linear" => opts.arrays().arraysOptimizeLinear.to_string(),
        _ => return None,
    })
}

/// The values of OPTS after SetDefaults on logic, with the user's options
/// given as (name, value).
fn valuesAfterSetDefaults(logicName: &str, userOptions: &[(&str, &str)]) -> String {
    let nm = NodeManager::new();
    let env = Env::new(&nm, None);
    let mut opts = Options::default();
    opts.copyValues(&env.getOptions().borrow());
    opts.write_base().incrementalSolving = false;
    for (name, value) in userOptions {
        options::set(&mut opts, name, value);
    }
    let mut logic = LogicInfo::fromLogicString(logicName);
    logic.lock();
    SetDefaults::new(&env, false).setDefaults(&mut logic, &mut opts);
    OPTS.iter()
        .map(|name| internalValue(&opts, name).unwrap_or_else(|| options::get(&opts, name)))
        .collect::<Vec<_>>()
        .join(" ")
}

#[test]
fn defaults_match_cvc5_with_check_proofs() {
    for (logic, _, checkProofs) in ROWS {
        assert_eq!(
            &valuesAfterSetDefaults(logic, &[]),
            checkProofs,
            "logic {logic}"
        );
    }
}

#[test]
fn no_check_proofs_matches_cvc5_defaults() {
    for (logic, defaults, _) in ROWS {
        assert_eq!(
            &valuesAfterSetDefaults(logic, &[("check-proofs", "false")]),
            defaults,
            "logic {logic}"
        );
    }
}
