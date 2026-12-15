# eikon

eikon is an experimental port of the [cvc5](https://github.com/cvc5/cvc5) SMT
solver to Rust. Its role is limited to experimentation alongside cvc5, which
continues as the upstream solver.

See also [telos](https://github.com/ajreynol/telos), a sibling port of cvc5
to Lean focused on proving its solver answers correct.

## Scope

eikon targets cvc5's safe mode (`--safe-mode=safe`). Safe mode limits the
input language and options to features with full proof and model support.
It excludes expert options and theories such as floating-point arithmetic,
finite fields, bags, and separation logic.

The intended scope includes Booleans, uninterpreted functions, integer and
real arithmetic, bit-vectors, arrays, inductive datatypes, strings and
sequences, finite sets, and quantifiers, within safe mode's restrictions.
The reference is a pinned revision of cvc5 1.5.0. See the
[porting guide](docs/porting.md#the-reference) for the exact scope and revision.

## Design principles

- **Memory safety.** Write eikon's own code in safe Rust.
- **Faithful port.** Preserve cvc5's code structure and behavior within the
  scope of its safe mode. The goal is to return the same verdicts (`sat`,
  `unsat`, or `unknown`) and models for the same inputs and options.
- **Verified proof checking.** Report `unsat` only after a proof in cvc5's
  CPC format passes the verified checker in [pathos](https://github.com/daniel-larraz/pathos).
  The checker establishes that the proof's assumptions are unsatisfiable.
  This is the default; `--no-check-proofs` runs eikon as cvc5 runs without
  proofs, to compare the two, and its `unsat` is unchecked.
  eikon is responsible for connecting those assumptions to the input. Model
  validation follows cvc5's approach.

## Current state

The library represents, evaluates and simplifies terms. The propositional
engine (clausification, MiniSat's CDCL(T) search and its proofs, the decision
engine), the theory engine with its equality engine and the Boolean, builtin,
UF and array theories, SMT control and preprocessing, the API, the SMT-LIB
parser and the driver are ported, so the `eikon` executable answers QF_UF
and QF_AX problems. Proofs are postprocessed and reconstructed as cvc5 does
them, printed in CPC, and an `unsat` is answered only once pathos's verified
checker accepts the proof, given to it in process
([the rule for `unsat`](docs/porting.md#the-rule-for-unsat)). On cvc5's
regress0, with MiniSat (`--sat-solver=minisat`; cvc5's default, CaDiCaL, is
not ported yet) and with proofs checked, 769 runs print exactly what cvc5
prints, 490 are inputs cvc5 refuses, 10 differ as documented, none differs
otherwise, and 1730 stop at a theory not ported yet (arithmetic 1297, bit
vectors 407, quantifiers 14, datatypes 11). The next milestones are
arithmetic, then bit vectors, quantifiers and datatypes.

The December 14 [progress assessment](docs/porting.md#progress-assessment-2026-12-14)
estimated about 35% of the work for the full safe-mode port.

## Build and test

Building requires Rust 1.100 or later and Python 3.11 or later (or an older
Python with `tomli`) with `pyparsing`, as cvc5's build does, and pathos's
checker at its pin: run `scripts/fetch-pathos --source` once before the first
build (it fetches `deps/pathos`). `rust-toolchain.toml` pins the toolchain that the daily
validation uses, and that rustup selects here; moving it is a commit of its
own, with the fixes that new Clippy lints ask for. Build the library with `cargo build --locked` and run
its unit tests with `cargo test --locked`. Build the executable with
`cargo build --locked --release -p eikon-bin`, and run it as cvc5 is run:
`target/release/eikon --no-check-proofs --sat-solver=minisat input.smt2`.

Differential tests compare ported components with the reference cvc5 build.
The [porting guide](docs/porting.md#how-it-is-checked) describes the checks.
Findings about upstream behavior are recorded in
[notes for cvc5 maintainers](docs/cvc5-changes.md).

## The name

From the Greek εἰκών, "likeness" or "image": the same solver rendered in
another material, as a portrait is the same face in paint. In Platonic
usage an εἰκών is an inferior copy, which is the risk of the project rather
than its aim. In English it reads as *icon*.

## Licence

eikon is licensed under the [Modified BSD license](LICENSE).
See [third-party notices](licenses/THIRD-PARTY.md).

## How this repository is maintained

This repository is part of the **Eunoia ecosystem** and follows its
shared repository policy.

AI coding agents write the port under a human maintainer who sets its scope
and decides what ships. Human review focuses on project decisions.
