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
    "cegqi-full",
    "strings-exp",
    "produce-models",
    "arrays-optimize-linear",
];

/// (logic, cvc5's defaults, cvc5 with --check-proofs)
const ROWS: &[(&str, &str, &str)] = &[
    (
        "QF_UF",
        "false false off off false batch internal false false false type all false false bitblast-internal false macro true false 5 2 -1 false true true none true true full-last-call false false false true",
        "true true full-proof-strict sat-proof true batch internal false false false type all false false bitblast-internal true dsl-rewrite true false 5 2 -1 false true true none true true full-last-call false false false true",
    ),
    (
        "QF_LIA",
        "false false off off false batch internal false false false type all false false bitblast-internal false macro true true 5 2 200 true true true none true true full-last-call false false false true",
        "true true full-proof-strict sat-proof true batch internal false false false type all false false bitblast-internal true dsl-rewrite true true 5 2 200 true true true none true true full-last-call false false false true",
    ),
    (
        "QF_LRA",
        "false false off off false batch stoponly false false false type all false false bitblast-internal false macro true true 0 2 200 false true true none true true full-last-call false false false true",
        "true true full-proof-strict sat-proof true batch stoponly false false false type all false false bitblast-internal true dsl-rewrite true true 0 2 200 false true true none true true full-last-call false false false true",
    ),
    (
        "QF_AUFBV",
        "false false off off false batch justification true true false type clause-elim false false bitblast-internal false macro true false 5 2 -1 false true true none true true full-last-call false false false true",
        "true true full-proof-strict sat-proof true batch justification true false false type clause-elim false false bitblast-internal true dsl-rewrite true false 5 2 -1 false true true none true true full-last-call false false false true",
    ),
    (
        "QF_BV",
        "false false off off false batch internal false false false type all false false bitblast-internal false macro true false 5 2 -1 false true true none true true full-last-call false false false true",
        "true true full-proof-strict sat-proof true batch internal false false false type all false false bitblast-internal true dsl-rewrite true false 5 2 -1 false true true none true true full-last-call false false false true",
    ),
    (
        "LIA",
        "false false off off false batch justification false false false type clause-elim false true bitblast-internal false macro true false 5 2 -1 true false true none false false last-call false false false true",
        "true true full-proof-strict sat-proof true batch justification false false false type clause-elim false true bitblast-internal true dsl-rewrite true false 5 2 -1 true false true none false false last-call false false false true",
    ),
    (
        "UFNIA",
        "false false off off false batch justification false false false term clause-elim false true bitblast-internal false macro true false 5 2 -1 false false true none true true full-last-call false false false true",
        "true true full-proof-strict sat-proof true batch justification false false false term clause-elim false true bitblast-internal true dsl-rewrite true false 5 2 -1 false false true none true true full-last-call false false false true",
    ),
    (
        "ALL",
        "false false off off false batch justification false false false type clause-elim false true bitblast-internal false macro true false 5 2 -1 false false true default true true full-last-call false true false true",
        "true true full-proof-strict sat-proof true batch justification false false false type clause-elim false true bitblast-internal true dsl-rewrite true false 5 2 -1 false false true default true true full-last-call false true false true",
    ),
    (
        "QF_S",
        "false false off off false batch justification false false false type clause-elim false true bitblast-internal false macro true false 5 2 -1 false false true none true true full-last-call false true false true",
        "true true full-proof-strict sat-proof true batch justification false false false type clause-elim false true bitblast-internal true dsl-rewrite true false 5 2 -1 false false true none true true full-last-call false true false true",
    ),
    (
        "QF_AUFLIA",
        "false false off off false batch stoponly false false false term clause-elim false false bitblast-internal false macro true false 5 2 -1 false true false none true true full-last-call false false false true",
        "true true full-proof-strict sat-proof true batch stoponly false false false term clause-elim false false bitblast-internal true dsl-rewrite true false 5 2 -1 false true false none true true full-last-call false false false true",
    ),
    (
        "QF_NIA",
        "false false off off false batch internal false false false type clause-elim false false bitblast-internal false macro true false 5 2 -1 false true true none true true full-last-call false false false true",
        "true true full-proof-strict sat-proof true batch internal false false false type clause-elim false false bitblast-internal true dsl-rewrite true false 5 2 -1 false true true none true true full-last-call false false false true",
    ),
    (
        "QF_UFIDL",
        "false false off off false batch internal false false false term all false false bitblast-internal false macro true false 5 2 -1 false true true none true true full-last-call false false false true",
        "true true full-proof-strict sat-proof true batch internal false false false term all false false bitblast-internal true dsl-rewrite true false 5 2 -1 false true true none true true full-last-call false false false true",
    ),
];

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
        .map(|name| options::get(&opts, name))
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
