# The rules of the port

These are the rules a port of a cvc5 file follows. Most are decided; the
questions still open are listed at the end of the section they belong to,
and are decided once, here, before the code depends on them.

## The reference

**cvc5 at the commit in [scripts/deps.lock](../scripts/deps.lock), built as
its `safe` build, is the ground truth.** eikon ports that revision's source
and is compared with that build's binary. When eikon and cvc5 differ, eikon
is wrong. That includes behaviour that looks like a bug in cvc5: it is
matched, and recorded. [scripts/fetch-cvc5](../scripts/fetch-cvc5) restores
the source into `deps/cvc5` and builds `deps/cvc5/build/bin/cvc5`, as
[scripts/deps.json](../scripts/deps.json) says. Never edit `deps/cvc5`.

**Safe mode decides the scope.** cvc5's `safe` build (`configure.sh safe`)
defines `CVC5_SAFE_MODE`: its `--safe-mode` option defaults to `safe`, it is
built without libpoly and CoCoA (but with MPFR, which its floating-point
constants use), and some error messages differ. Safe mode
turns off the theories and extensions without full proof and model support,
and allows at most one regular option besides the defaults; the list at the
pin is in
[`setDefaultsPre`](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/smt/set_defaults.cpp#L134-L197).
Code that safe mode cannot reach is not ported. An input or option cvc5
rejects in safe mode, eikon rejects too, at the same point: the safe build
parses and type-checks terms of a disabled theory (floating point, bags,
finite fields, separation logic) and rejects them when they reach the
rewriter or an assertion. So eikon keeps every theory's kinds and type rules,
but not the solvers of the disabled ones.

**ava6 is a map, not a reference.** [ava6](https://github.com/ajreynol/ava6)
strips cvc5 down to a fixed core close to safe mode, so it is a quick way to
see which code safe mode probably reaches. It was forked from cvc5 in
September 2026 and has since been restructured (one central equality
engine, CaDiCaL only, removed options), so its behaviour is not cvc5's. Use
it to find code, never to decide what eikon does.

**Re-pinning is deliberate.** Moving the commit in `scripts/deps.lock` is a
change of its own: it ports upstream's changes between the old pin and the
new one, and nothing else. The proposal's warning stands: the port fails if
porting does not outrun upstream change.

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

**Terms are created in cvc5's order.** A term's id is the number of terms
created before it, cvc5 orders terms by id, and that order decides, for
example, which side of an equality comes first after rewriting:
`(simplify (= y x))` prints `(= x y)` when `x` was declared first. So eikon
creates terms when cvc5 does, frees them when cvc5 does (below), and a
difference in ids is a bug.

Where cvc5's own output depends on memory addresses or on the iteration
order of a hash table, cvc5 is not deterministic across builds, and "the
same model" is not defined there. Such places are recorded as found, and
matched once upstream fixes them (the pinned commit is one such fix).

Open: whether error messages and the output of other commands (`get-info`,
`get-unsat-core`, …) must match word for word. Whether eikon must reproduce
the iteration order of C++'s `std::unordered_map` where cvc5's behaviour
depends on it (it differs between the C++ standard libraries of Linux and
macOS).

## How it is checked

Until eikon can run an SMT-LIB script end to end, there are no verdicts to
compare. Meanwhile:

- **cvc5's unit tests, ported.** `test/unit/X/y.cpp` becomes
  `test/unit/X/y.rs`, all built into one test executable
  ([test/unit/main.rs](../test/unit/main.rs)). googletest's `ASSERT_THROW`
  and `ASSERT_DEATH` are macros in [test/unit/test.rs](../test/unit/test.rs);
  a death test runs again in a child process. A test that cannot be ported
  yet waits, and its file says why.
- **Generated code against cvc5's.** [scripts/compare-generated](../scripts/compare-generated)
  compares what eikon's generators wrote with what cvc5's wrote in its
  build: the names, their order and the tables made from them. It needs
  the reference build.
- **Classes against cvc5's own code.** Where a cvc5 class can be compiled on
  its own, a driver compiles it from `deps/cvc5` and runs it beside eikon's
  port on the same random cases. [scripts/compare-arith](../scripts/compare-arith)
  does this for `Integer` and `Rational` ([scripts/compare-arith.cpp](../scripts/compare-arith.cpp)
  against [examples/compare_arith.rs](../examples/compare_arith.rs)): every
  method, hashes, parse errors and printing.
  It does the same for `String`, `FfSize`, `FiniteFieldValue`, `RoundingMode`
  and `FloatingPointSize`, for `RealAlgebraicNumber` as the safe build
  compiles it (without libpoly), for `Integer::isProbablePrime`, and for
  `FloatingPoint` and the conversion sorts, with cvc5's MPFR literal linked
  with the MPFR of cvc5's build.
- **The term layer against cvc5's.** [scripts/compare-nodes](../scripts/compare-nodes)
  links a driver ([scripts/compare-nodes.cpp](../scripts/compare-nodes.cpp))
  with the reference build's object files, and runs cvc5's `NodeManager`
  beside eikon's ([examples/compare_nodes.rs](../examples/compare_nodes.rs))
  on random scripts that make skolems, bound variables, constants, terms and
  types, and drop them. The id of every node made must be the same, which
  shows that nodes are found in the pool, freed as zombies, collected and
  renumbered as in cvc5.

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
`module_inception` and `upper_case_acronyms`).

**Namespaces become module paths.** `cvc5::internal::theory::arith` is
`crate::theory::arith`. Where a C++ namespace spans files, the module of its
directory re-exports their items, so that `crate::theory::THEORY_BOOL` names
what `theory::THEORY_BOOL` does; [src/lib.rs](../src/lib.rs) does the same
for `cvc5::internal`.

**Each ported file says what it ports.** Its first line is a doc comment
naming the cvc5 files at the pin, for example
`//! Port of src/theory/arith/arith_rewriter.{h,cpp}.` Within a file, the
order of definitions follows cvc5's. What the file does not port yet, it
says.

**Build options are Cargo features.** cvc5's `CVC5_ASSERTIONS`,
`CVC5_TRACING` and `CVC5_DEBUG` are the features `assertions`, `tracing` and
`debug`. The safe build defines none of them, and neither does eikon by
default.

**Not ported:** `src/lib/` (C replacements for platform functions),
`src/include/` (export macros), the C, Java and Python bindings in
`src/api/{c,java,python}`, and code that only safe mode's excluded features
reach.

## Generated code

cvc5 generates C++ at build time with Python scripts: kinds and type
properties from the theories' `kinds.toml` (`src/expr/mkkind.py`,
`mkmetakind.py`, `mkexpr.py`), theory traits and rewriter tables
(`src/theory/mkrewriter.py`, `mktheorytraits.py`), options from
`src/options/*.toml` (`mkoptions.py`) and rewrites from the RARE files
(`src/rewriter/mkrewrites.py`).

**eikon ports the generators, at the same paths, to write Rust**, and
[build.rs](../build.rs) runs them as cvc5's CMake does, writing under
`$OUT_DIR/src` what cvc5 writes under `build/src`. A ported generator differs
from cvc5's only in what it writes, and its file says so. The inputs are
cvc5's files, copied unchanged: every theory's `kinds.toml`, including those
of theories safe mode disables, since together they fix the numbering of
`Kind`. A C++ template pair (`kind_template.h`, `kind_template.cpp`) becomes
one Rust template (`kind_template.rs`). The kinds files carry C++
expressions, which [src/expr/rust_expr.py](../src/expr/rust_expr.py)
translates by the conventions below.

The build runs Python 3.11 or later, or an older Python with the `tomli`
package, as cvc5's does; set `PYTHON` to choose it.

## Where Rust forces a difference

cvc5 relies on things that safe Rust does not allow as written. Each case is
decided once, recorded here with its reason, and applied the same way
everywhere.

**Shared terms** (decided; ported in src/expr). A `NodeValue` lives behind
an `Rc` and is immutable once built, but for its reference count `d_rc` (a
`Cell`) and its constant's payload (a `RefCell`, emptied when the value is
freed). The `NodeManager` lives behind an `Rc` too, and its pool holds one
`Rc` to each value. A `Node` or `TypeNode` holds another and counts itself in
`d_rc`, as cvc5 does. When a drop brings `d_rc` to zero, the value becomes a
zombie, as in cvc5: it stays in the pool, keeps its id if built again, and
is freed with the other zombies once there are more than 5000. The
saturation of cvc5's reference count at 2^20 - 1 is reproduced. A constant
is looked up without copying its payload, as cvc5's "non-inlined" lookup
does, so the counts of nodes inside payloads match cvc5's. The reason is the
term order above: ids depend on when cvc5 frees terms, so eikon frees them
at the same points.

A `TNode` holds an `Rc` but does not count in `d_rc`. A `TNode` used after
its node is freed therefore reads a value that Rust keeps alive: with the
`assertions` feature it fails cvc5's assertion, and without it the value is
stale where cvc5's behaviour is undefined. A `Node` dereferences to a
`TNode`, so a `&Node` is a `&TNode` wherever a function takes one. (This
replaces the `Weak` handle first planned, which a `Node` could not
dereference to.)

**Exceptions** (decided). `throw e` is `throw!(e)`, a panic whose payload is
a `Thrown`; `try`/`catch` is `catch(|| ...)`, which returns what the panic
carried and lets other panics continue. Signatures stay as cvc5's. An
exception class holds its base class as its first field, and
`exception_class!` gives it the dynamic type tests of a C++ `catch` of a
base class ([src/base/exception.rs](../src/base/exception.rs)). The panic
hook stays silent for exceptions. Builds must keep `panic = "unwind"`.

**Arbitrary-precision numbers** (decided). malachite replaces GMP in
`util/integer` and `util/rational`; the rest of eikon sees only `Integer`
and `Rational`, so the choice stays in those files. Where cvc5's behaviour
shows GMP's own, eikon reproduces GMP 6.3.0, the version the reference build
links ([src/util/gmp_util.rs](../src/util/gmp_util.rs)): the syntax
`mpz_set_str` accepts, the limb-wise hash, the truncation of `mpz_get_si`,
the cofactors of `mpz_gcdext`, and the value of `mpq_cmp`, which is a
signed limb count where sizes decide and which `Rational::cmp` and `absCmp`
return. malachite is LGPL-3.0-only, which is the situation cvc5 is in with
GMP. Its own `unsafe` code (AVX2 multiplication, Python bindings) is compiled
only with options eikon does not set, but it brings dependencies that contain
`unsafe` code: `wide` and `bytemuck` (SIMD, in its baseline FFT
multiplication), `hashbrown`, `foldhash`, `ryu`, `libm`, `itertools` and
`either`. To be confirmed with the maintainer.

MPFR, which the reference build's floating-point literals use
(`CVC5_USE_MPFR`), is reproduced in the same way and is not bound: the MPFR
4.2.2 functions that `util/floatingpoint_literal_mpfr.cpp` calls are
reimplemented on `Integer`, in that file
([src/util/floatingpoint_literal_mpfr.rs](../src/util/floatingpoint_literal_mpfr.rs)).

Open: the reference build takes GMP from the system (Homebrew's 6.3.0 at
present), so the GMP whose behaviour eikon matches is pinned by nothing in
`scripts/deps.lock`.

**Fatal errors.** `Assert`, `AlwaysAssert`, `Unreachable`, `Unhandled` and
their relatives are macros (`Assert!(cond, "msg {}", x)` for
`Assert(cond) << "msg " << x`). A fatal failure prints where it happened and
aborts, as cvc5's `FatalStream` does ([src/base/check.rs](../src/base/check.rs)).

**Conventions** (decided):

- An overload that differs only by trailing parameters, and a default
  argument, become one function whose trailing parameters are `Option`s.
  Other overloads keep the cvc5 name and are told apart by a generic
  parameter where one fits, otherwise by a suffix.
- A free function overloaded on the type of its first parameter becomes a
  method of that type: `kind::toString(k)` is `k.toString()`.
- A constructor call `T(args)` is `T::new(args)`; a constructor overloaded on
  the type of one argument takes `impl Into<…>`. A default constructor is
  `Default`.
- `operator<<` to a stream is `Display`. Arithmetic, comparison and index
  operators are the `std::ops` and `std::cmp` traits. `operator++` and
  `operator--` are the methods `inc` and `dec`; unary `operator*` is `star`.
- An `enum class` is a Rust `enum`. A plain C++ `enum` that cvc5 also uses as
  an integer is a newtype over that integer with its values as module-level
  constants ([src/theory/theory_id.rs](../src/theory/theory_id.rs)).
- `__PRETTY_FUNCTION__` is `function_name!()`, the Rust path of the enclosing
  function.
- Constructors that the rule above cannot tell apart are told apart by a
  suffix on `new`: `Integer::new(5)`, `Integer::new_str("5", None)`,
  `Rational::new_frac(1, 2)`.
- An implicit conversion from a machine integer (`Integer z = 5;`,
  `q == 0`) is `From`, with `PartialEq` and `PartialOrd` against the
  machine integer.
- A hash function object (`struct RationalHashFunction { size_t
  operator()(const Rational&) }`) is a unit struct with an associated
  function `hash`: `RationalHashFunction::hash(&q)`. It takes its argument
  by reference even where C++ takes it by value (`KindHashFunction`), so
  that generated code calls every hasher the same way.
- A conversion operator to a machine integer (`operator uint32_t() const`)
  is `From<T> for u32`; a type that has one is `Copy`.
- A template's non-type parameter is a const generic:
  `FloatingPointConvertSortHashFunction<0x1>` is
  `FloatingPointConvertSortHashFunction::<0x1>`.
- The C++ standard library's exceptions that cvc5 throws or catches
  (`std::invalid_argument`, …) keep their names in
  [src/base/stdexcept.rs](../src/base/stdexcept.rs), and cvc5's `Exception`
  derives from its `exception` as in C++.
- A method whose cvc5 name is that of a standard trait method (`Rational::cmp`)
  keeps it; Clippy's `should_implement_trait` is allowed.

**Conventions to confirm.** Applied in the term layer and the util payloads,
but not yet agreed with the maintainer:

- Among overloads told apart by a suffix, the one cvc5 declares first keeps
  the bare name: `mkSort()`, `mkSort_name(name, fresh)`,
  `mkSort_ctor(constructor, children)`; `mkFunctionType(domain, range)`,
  `mkFunctionType_args(argTypes, range)`, `mkFunctionType_sorts(sorts)`.
  Overloads on the number or kind of children are one generic function:
  `mkNode(head, children)` takes a `Kind` or an operator node, and one
  node, a tuple of nodes, a slice or a vector.
- `operator<<` on a builder (not a stream) is `Shl` on `&mut NodeBuilder`
  (`&mut nb << &a << Kind::AND`). A statement `nb << a;` is `nb <<= &a;`
  (`ShlAssign`), and `nb << a << b;` is `let _ = &mut nb << &a << &b;`,
  because Rust requires the result of `<<` to be used.
- `operator[]` is `Index` with a `usize`, where cvc5 takes an `int`; the
  `int` reaches the function cvc5's operator calls (`n[usize::MAX]` is
  cvc5's `n[-1]`). Where C++ returns a new object rather than a reference
  (`TypeNode::operator[]`), it is the method `index(i)`.
- A node's `begin()` returns a Rust iterator, which is also its end, so
  `end()` and `rend()` are not ported: `i == n.end()` is
  `i.next().is_none()`. `rbegin()` is the reversed iterator; `begin(Kind)`
  is `begin_kind(k)`.
- A C++ iterator class that cvc5 code drives itself
  ([src/expr/node_traversal.rs](../src/expr/node_traversal.rs)) keeps its
  API: preincrement `inc`, postincrement `inc_post`, `operator*` `star`, and
  an `operator==` that is not const is the method `eq(&mut self, &mut
  other)`. Its iterable also implements `IntoIterator`, with a `next()` that
  makes the calls of C++'s range-for in its order (`it != end`, `*it`, the
  body, `++it`), so callbacks such as `skipIf` see what the loop body did.
- `std::function<R(A)>` is `Rc<dyn Fn(&A) -> R + 'a>`, shared as C++
  copies it.
- A specialisation `std::hash<T>` for a cvc5 type, called as
  `std::hash<T>()(x)`, is the unit struct `THashFunction` (`NodeHashFunction`,
  `TypeNodeHashFunction`), with `impl Hash` calling it.
- `typedef expr::Attribute<Tag, T> Name;` is `attribute!(pub Name =
  Attribute<Tag, T>);`. A static member that C++ initialises before `main`
  (an attribute's `s_id`) is initialised on first use.
- `getConst<T>()` returns a `Ref<T>` borrowed from the payload's `RefCell`,
  where cvc5 returns `const T&`.
- A cast from an integer to `Kind` (`Kind(i)`) is `Kind::new(i)`.
- Of a const and a non-const accessor pair (`const Rational&
  getRationalValue() const` and `Rational& getRationalValue()`), only the
  const one is ported; callers of the other use the field.
- A bare `#ifdef CVC5_ASSERTIONS` block is `#[cfg(feature = "assertions")]`.

**Not yet decided**, and code that depends on one waits:

- **Context-dependent state.** `src/context/` (`CDO`, `CDList`,
  `CDHashMap`) saves and restores objects through raw pointers when the
  context pops.
- **Mutual references.** The theory engine, the theories, their inference
  managers and the equality engine hold pointers or references to one
  another.
- **Inheritance and virtual methods** in general (exceptions have their own
  scheme), and **templates**.
- **White tests' access to private members.** cvc5 compiles its white tests
  with `-fno-access-control`, so they call private members
  (`NodeManager::mkVar(const TypeNode&)`) and read private fields
  (`Node::s_null`, `NodeBuilder::d_nv`). Rust's tests see only `pub` items.
  The tests that need them wait (node_white, attribute_white's
  `attributes`).
- **Iteration order of hash containers.** eikon's `HashMap` and `HashSet`
  ([src/util/hash.rs](../src/util/hash.rs)) are std's with a fixed hasher, so
  their order is deterministic, but it is not the order in which cvc5's
  `std::unordered_map` iterates. Code whose result depends on that order
  cannot match cvc5 until this is settled.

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
- the pathos pin, and whether the CPC that the pinned cvc5 writes is the CPC
  that pathos checks. At pathos `b0c45276` (2026-12-07) pathos checks CPC as
  logos `c88e4c2d` defines it; that has not been compared with what cvc5
  `3c7bf3e8` writes.

`sat` and `unknown` carry no guarantee from pathos.
