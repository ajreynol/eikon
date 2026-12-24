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

The scope includes Booleans, uninterpreted functions, integer and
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

The safe-mode solver port is substantially complete with MiniSat. All
theories in scope are implemented, along with preprocessing, SMT control,
the Rust API, the SMT-LIB parser and command-line driver, and support for
finite model finding, quantifier elimination, SyGuS, abduction and
interpolation. Proofs are reconstructed as in cvc5 and checked in process
by pathos by default.

On December 16, 2026, all 3,053 command lines in cvc5's `regress0` were
compared with MiniSat, with proof checking both on and off. No run stopped
at unported code. Of the 1,849 runs cvc5 accepted with proof checking on,
1,829 matched its output and exit status exactly. The two solvers gave the
same verdict whenever both returned one. Subsequent fixes address several
of the observed differences. See the [comparison results and remaining work](docs/porting.md#current-state)
for details.

CaDiCaL, cvc5's default SAT solver for non-incremental solving, is still
outstanding. Use `--sat-solver=minisat` for now. The remaining work includes
broader validation, resolving differences and extending the proof adapter
where it cannot yet represent a proof. User plugins are also unsupported.

## Build and test

Building requires Rust 1.100 or later and Python 3.11 or later (or an older
Python with `tomli`) with `pyparsing`, as cvc5's build does, and pathos's
checker at its pin: run `scripts/fetch-pathos --source` once before the first
build (it fetches `deps/pathos`). `rust-toolchain.toml` pins the toolchain that the daily
validation uses, and that rustup selects here; moving it is a commit of its
own, with the fixes that new Clippy lints ask for. Build the workspace and
run the unit tests with `cargo build --locked --workspace` and
`cargo test --locked --workspace`. Build and run the release executable
with proof checking enabled by default.

```sh
cargo build --locked --release -p eikon-bin
target/release/eikon --sat-solver=minisat input.smt2
```

Add `--no-check-proofs` to compare with cvc5's default proof configuration
or to run commands such as SyGuS synthesis that require proof checking to
be disabled.

eikon's own regressions, in `test/regress/cli`, say what they expect as
cvc5's do; `scripts/run-regress` runs the release executable on them, and
every push to `main` runs it in CI (`.github/workflows/regress.yml`).

Differential tests compare components and whole solver runs with the pinned
cvc5 safe build. Run `scripts/fetch-cvc5` to build it, then
`scripts/compare-regress` or `scripts/compare-regress --check-proofs`.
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
