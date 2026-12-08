# eikon

**eikon is a port of cvc5 to Rust, and it does not solve anything yet.**
Its aim is the same solver, file for file, made memory safe, with every
`unsat` it gives checked by a verified checker. It ports cvc5's safe build
(`configure.sh safe`, which runs with `--safe-mode=safe`) at one pinned
revision. It keeps cvc5's architecture, file layout and names, so that a
cvc5 developer can find their way around it, and it is held to cvc5 by
differential testing. What exists is the start of the term layer: cvc5's
`Kind`, generated from cvc5's own kinds files by its generator ported to
write Rust, and identical to the one cvc5 generates; and the parts of
`src/base` and `src/theory` it rests on. The rules of the port are in
[docs/porting.md](docs/porting.md).

## What it is for

The question it answers is whether cvc5, as it is written, can be had in a
memory-safe language with its refutations checked by a verified checker,
without being redesigned.

- **Faithful** means the same verdicts (`sat`, `unsat`, `unknown`) and the
  same models as cvc5 on the same input and options. cvc5 at the commit in
  [scripts/deps.lock](scripts/deps.lock) is the ground truth, and a
  difference from it is a bug in eikon. Proofs need not be identical to cvc5's.
- **Safe mode only.** cvc5's safe mode admits no expert options or theories,
  and no feature without full proof and model support. Separation logic,
  bags, finite fields, floating point and the theories' expert extensions
  are therefore outside eikon, by cvc5's own reckoning
  ([`set_defaults.cpp`](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/smt/set_defaults.cpp#L134-L197)).
- **Checked by pathos.** eikon writes CPC proofs as cvc5 does, and the rule
  is that it answers `unsat` only when the verified checker of
  [pathos](https://github.com/daniel-larraz/pathos) has said `correct` of
  the proof. So an `unsat` from eikon carries pathos's theorem, proved in Lean
  against logos's semantics of CPC. eikon's own code is not translated to
  Lean. What it adds to pathos's guarantee is the argument that no other path
  leads to `unsat`, and that argument is kept small enough to check by
  lighter means.
- **Memory safe.** eikon's own crates contain no `unsafe` code (the compiler
  enforces it), and it links no C or C++. The C++ libraries cvc5 links
  (CaDiCaL, GMP) have to be ported or replaced too.

## What it does not answer

- **Whether cvc5 is right.** A faithful port is as right as cvc5, plus its
  own mistakes. Its proofs are cvc5's proofs, so it is not a second,
  independent producer of CPC.
- **Whether `sat` is right.** pathos checks refutations, not models. A model
  from eikon is checked only as cvc5 checks its own (`--check-models`).
- **How an SMT solver should be designed.** [telos](https://github.com/ajreynol/telos)
  ports cvc5's behaviour to Lean, takes total liberty with the architecture,
  and proves its answers correct. eikon takes no liberty: its design is
  cvc5's, and it diverges only where Rust forces it to.
- **Anything outside safe mode.**

## Running it

Nothing runs yet. `cargo build` builds the library and `cargo test` runs
the unit tests ported from cvc5. The build needs Rust 1.100 or later, and
runs cvc5's code generators, ported, with Python 3.11 or later (or an older
Python with the `tomli` package); set `PYTHON` to choose the interpreter.
`scripts/fetch-cvc5` fetches and builds the reference cvc5 into `deps/`, and
`scripts/compare-generated` then compares eikon's generated code with
cvc5's.

## The name

From the Greek εἰκών, "likeness" or "image": the same solver rendered in
another material, as a portrait is the same face in paint. The objection is
recorded where the work was proposed, in
[ynoia's register of tools](https://github.com/ajreynol/kanon/blob/main/tools/ynoia/docs/tools.md#eikon--a-faithful-port-of-cvc5-to-rust):
in Platonic usage an εἰκών is an inferior copy, which is the risk of the
project rather than its aim. In English it reads as *icon*.

## Neighbours

[cvc5](https://github.com/cvc5/cvc5) is what is ported and the reference for
every comparison. [ava6](https://github.com/ajreynol/ava6), a C++ reduction
of cvc5 to a fixed core close to safe mode, is a map of what safe mode
reaches. It is out of date and never the reference. pathos's `pathos-eo`
applied the same method at checker scale, as a faithful Rust port of Ethos
kept equal to it by differential testing.

## Licence

Modified BSD, as cvc5; see [LICENSE](LICENSE). eikon is derived from cvc5,
whose notice and authors are in [licenses/](licenses/).

## How this repository is maintained

This repository is part of the **Eunoia ecosystem** and follows its
[shared repository policy](https://github.com/ajreynol/kanon/blob/main/docs/policy.md).
CI checks it against policy contract `1`.

The work is written by AI coding agents under the direction of a human
maintainer, who sets the scope, decides the pins and the differences Rust
forces, and decides what reaches `main`; agents work on branches. That
supervision does not check the port line by
line against cvc5's C++. Whether eikon behaves as cvc5 does is for
differential testing against cvc5 to establish, and nothing is compared yet.
Whether an `unsat` is right is for pathos's verified checker, not for review.
