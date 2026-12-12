# eikon

eikon is an experimental port of the [cvc5](https://github.com/cvc5/cvc5) SMT
solver to Rust. Its role is limited to experimentation alongside cvc5, which
continues as the upstream solver.

See also [telos](https://github.com/ajreynol/telos), a sibling port of cvc5
to Lean focused on proving its solver answers correct.

## Design principles

- **Safe Rust.** Use Rust to make the port memory-safe.
- **Faithful port.** Preserve cvc5's code structure and behavior within the
  scope of its safe mode.
- **Verified proof checking.** Report `unsat` only after its proof is accepted by
  the verified checker in [pathos](https://github.com/daniel-larraz/pathos).

## Current state

About 20% of the estimated porting work is complete. Solver verdicts and
pathos integration are still ahead.
See the [progress assessment](docs/porting.md#progress-assessment-2026-12-11)
and [porting guide](docs/porting.md) for details. Findings are recorded in
[notes for cvc5 maintainers](docs/cvc5-changes.md).

## The name

The name comes from the Greek εἰκών, meaning “likeness” or “image.”

## Licence

eikon is licensed under the [Modified BSD license](LICENSE).
See [third-party notices](licenses/THIRD-PARTY.md).

## How this repository is maintained

This repository is part of the **Eunoia ecosystem** and follows its
shared repository policy.

AI coding agents write the port under a human maintainer who sets its scope
and decides what ships. Human review focuses on project decisions.
