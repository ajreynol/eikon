# The rules of the port

These are the rules a port of a cvc5 file follows. Most are decided; the
questions still open are listed at the end of the section they belong to,
and are decided once, here, before the code depends on them.

## The reference

**cvc5 at `CVC5_REV` in [pins.env](../pins.env), run with
`--safe-mode=safe`, is the ground truth.** eikon ports that revision's
source and is compared with that revision's binary. When eikon and cvc5
differ, eikon is wrong. That includes behaviour that looks like a bug in
cvc5: it is matched, and recorded.

**Safe mode decides the scope.** cvc5's `--safe-mode=safe` turns off the
theories and extensions without full proof and model support, and allows
at most one regular option besides the defaults. The list at the pin is in
[`setDefaultsPre`](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/smt/set_defaults.cpp#L134-L197).
Code that safe mode cannot reach is not ported. An input or option cvc5
rejects in safe mode, eikon rejects too.

**ava6 is a map, not a reference.** [ava6](https://github.com/ajreynol/ava6)
strips cvc5 down to a fixed core close to safe mode, so it is a quick way to
see which code safe mode probably reaches. It was forked from cvc5 in
September 2026 and has since been restructured (one central equality
engine, CaDiCaL only, removed options), so its behaviour is not cvc5's. Use
it to find code, never to decide what eikon does.

**Re-pinning is deliberate.** Moving `CVC5_REV` is a change of its own: it
ports upstream's changes between the old pin and the new one, and nothing
else. The proposal's warning stands: the port fails if porting does not
outrun upstream change.

Open: how often to re-pin, and on what trigger.

## What must match

**Verdicts and models.** On the same input and options, eikon gives the same
`sat`, `unsat` or `unknown` as cvc5, and the same values for `get-model` and
`get-value`. The options compared are the ones safe mode admits: the
defaults, and the defaults with any one regular option.

**Not compared:** the text of proofs (eikon's need only be accepted by
pathos), statistics, timing, and trace and debug output.

Same models means the same search, so the SAT solver has to make the same
decisions. CaDiCaL is ported as well (the version cvc5 pins), not replaced.
GMP can be replaced by any Rust library that computes the same values.

Where cvc5's own output depends on memory addresses or on the iteration
order of a hash table, cvc5 is not deterministic across builds, and "the
same model" is not defined there. Such places are recorded as found, and
matched once upstream fixes them (the pinned commit is one such fix).

Open: whether error messages and the output of other commands (`get-info`,
`get-unsat-core`, …) must match word for word.

## Where a cvc5 file is in eikon

**Same path, same name.** `src/X/y.h` and `src/X/y.cpp` become one file,
`src/X/y.rs`; a header-only file maps the same way. A directory is a module
whose root is its `mod.rs`, so every file of a cvc5 directory is inside the
same directory in eikon. A directory or file whose name is a Rust keyword
uses a raw identifier: `src/theory/bv/abstract/` is `mod r#abstract;`.

**One package per cvc5 build target.**

| cvc5 target | built from | eikon package |
| --- | --- | --- |
| `cvc5` (library) | `src/` but `parser/` and `main/` | `eikon`, crate root `src/lib.rs` |
| `cvc5parser` (library) | `src/parser/` | its own package in `src/parser/`, once ported |
| `cvc5-bin` (executable) | `src/main/` | its own package in `src/main/`, once ported |

As in cvc5, the parser reaches the solver only through its public API, and
the separate package enforces it. `src/lib.rs` is the one file with no cvc5
counterpart, because every Rust crate needs a root.

**Same identifiers.** Classes, functions, methods, members, enums and their
values keep cvc5's spelling: `ArithRewriter::postRewrite`, `d_nm`,
`Kind::APPLY_UF`. A cvc5 developer searches for the name they know and finds
it. The workspace allows the lints that would object (`non_snake_case`,
`non_camel_case_types`, `non_upper_case_globals`, and Clippy's
`module_inception` and `upper_case_acronyms`). Namespaces become module
paths: `cvc5::internal::theory::arith` is `crate::theory::arith`.

**Each ported file says what it ports.** Its first line is a doc comment
naming the cvc5 files at the pin, for example
`//! Port of src/theory/arith/arith_rewriter.{h,cpp}.` Within a file, the
order of definitions follows cvc5's.

**Not ported:** `src/lib/` (C replacements for platform functions),
`src/include/` (export macros), the C, Java and Python bindings in
`src/api/{c,java,python}`, and code that only safe mode's excluded features
reach.

Open: generated code. cvc5 generates C++ at build time: kinds from the
theories' `kinds` files, options from `src/options/*.toml`, rewrites from
the RARE files, and the `*_template` files. eikon generates Rust from the
same inputs. Whether that is a `build.rs` or a checked-in generator is not
decided.

## Where Rust forces a difference

cvc5 relies on things that safe Rust does not allow as written. Each case is
decided once, recorded here with its reason, and applied the same way
everywhere. Not one of them is decided yet:

- **Shared terms.** `Node`, `TNode` and `TypeNode` are reference-counted
  handles into the `NodeManager`, compared and hashed by identity; `TNode`
  is a handle that does not count.
- **Context-dependent state.** `src/context/` (`CDO`, `CDList`,
  `CDHashMap`) saves and restores objects through raw pointers when the
  context pops.
- **Mutual references.** The theory engine, the theories, their inference
  managers and the equality engine hold pointers or references to one
  another.
- **Inheritance and virtual methods** become traits; **templates** become
  generics; **macros** (`Assert`, `Trace`, `Unreachable`) become Rust
  macros; **exceptions** become `Result` or panics.

Code that depends on one of these waits until it is decided. The first
slice in the proposal (terms, a parser, one theory's rewriter) meets the
first two.

## The rule for `unsat`

eikon answers `unsat` only when pathos's verified checker returns `correct`
on the CPC proof of that `unsat`. No other path produces an `unsat`. pathos's
theorem then says the proof's assumptions are unsatisfiable under logos's
semantics. What eikon must add is that those assumptions are its input, and
that is trusted, in the same way pathos's own front end is trusted: eikon's
parser and the step that turns the input into the proof's assumptions are
tested, not verified.

Open, each to be settled before eikon first answers `unsat`:

- how pathos is called: linked as a library (pathos's crates, pinned by
  commit) or run as a binary on the printed proof;
- how "no other path" is checked. One cheap way is a result type whose
  `unsat` can be built only from pathos's `correct`, which keeps the
  argument inside one module;
- the pathos pin, and whether the CPC that `CVC5_REV` writes is the CPC that
  pathos checks ([pins.env](../pins.env)).

`sat` and `unknown` carry no guarantee from pathos.
