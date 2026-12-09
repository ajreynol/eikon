# What we think should change in cvc5

This list is for cvc5's maintainers. eikon ports cvc5's safe build to Rust,
file by file, at commit
[3c7bf3e8](https://github.com/cvc5/cvc5/tree/3c7bf3e8de9492898539f0a8a3b1eea481de1f34).
A port that close is a careful reading of the code, and it turns up things
that look wrong. Each entry below says what happens at that commit, gives an
input that shows it and what the safe build (`configure.sh safe`, run with no
options unless one is shown) prints, points to the source, says why we think
it is wrong, and suggests a change.

eikon does not copy what an entry describes. It does what cvc5 should do,
usually the suggested change, as if cvc5 had made it, and each entry says
what eikon does; what safe mode means to exclude but lets through, eikon
leaves out (see [porting.md](porting.md)). When the pin moves past a fix, the
entry is removed, and eikon follows cvc5's fix where it differs from
eikon's.

## Extended set operators get past safe mode

Safe mode turns off the extended set operators: `setDefaultsPre` sets
`--sets-exp` to false
([set_defaults.cpp:154](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/smt/set_defaults.cpp#L154)),
and `--sets-exp` is an expert option, so it cannot be turned back on. But
`set.universe`, `set.complement` and `set.comprehension` are not in
`IllegalChecker`, which is where safe mode rejects other excluded kinds
([illegal_checker.cpp:39-167](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/smt/illegal_checker.cpp#L39-L167);
the relations are at lines 103-114). The only check is in
`TheorySets::ppRewrite`
([theory_sets.cpp:140-151](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/theory/sets/theory_sets.cpp#L140-L151)),
and it never sees a term that is rewritten or substituted away before then.
So whether safe mode answers depends on how the input happens to be
preprocessed:

```smt2
(set-logic ALL)
(set-option :produce-models true)
(declare-const x (Set Int))
(assert (= x (as set.universe (Set Int))))
(check-sat)
(get-model)
```

```
sat
(
(define-fun x () (Set Int) (as set.universe (Set Int)))
)
```

```smt2
(set-logic ALL)
(declare-const y (Set Int))
(assert (not (= (set.complement y) (set.complement y))))
(check-sat)
```

```
unsat
```

The same answer comes with `--check-proofs`. If the input gets as far as the
sets solver, safe mode refuses it:

```smt2
(set-logic ALL)
(declare-const x (Set Int))
(assert (= x (as set.universe (Set Int))))
(assert (= x (as set.empty (Set Int))))
(check-sat)
```

```
(error "Extended set operators are not supported in default mode, try --sets-exp.")
```

These answers are right, but safe mode is supposed to work at the level of
the input, the same way every time: it should accept an input whole or
reject it. Here the same operator is accepted in one input and refused in
another. The error is a plain `LogicException`, without the "Logic
restricted in safe mode." prefix that the other refusals have, and it
suggests an option that safe mode refuses:

```
$ cvc5 --sets-exp input.smt2
(error "Fatal error in option parsing: expert option sets-exp cannot be set in safe mode.")
```

**Suggested change:** when `--sets-exp` is off, put `SET_UNIVERSE`,
`SET_COMPLEMENT` and `SET_COMPREHENSION` into `IllegalChecker`, as the
relations are when `--rels-exp` is off. `SET_UNIVERSE` is also built
internally, but only on paths that need `--sets-exp` or `--sets-card-exp`.
Make the error in `ppRewrite` a `SafeLogicException`, or let it give way to
the `IllegalChecker` check.

## `eqrange` gets past safe mode

The same holds for `eqrange`. Safe mode turns off the experimental arrays
features: `setDefaultsPre` sets `--arrays-exp` to false
([set_defaults.cpp:153](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/smt/set_defaults.cpp#L153)),
and `--arrays-exp` is an expert option
([arrays_options.toml:52-58](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/options/arrays_options.toml#L52-L58)).
The parser accepts `eqrange` in every logic with arrays
([smt2_state.cpp:857](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/parser/smt2/smt2_state.cpp#L857)).
`IllegalChecker` rejects array constants when `--arrays-exp` is off, but
not `EQ_RANGE`
([illegal_checker.cpp:56-61](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/smt/illegal_checker.cpp#L56-L61)).
The only check is in `TheoryArrays::ppRewrite`
([theory_arrays.cpp:316-330](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/theory/arrays/theory_arrays.cpp#L316-L330)),
which sees an `eqrange` in an assertion but not one under a quantifier:

```smt2
(set-logic ALL)
(declare-const a (Array Int Int))
(declare-const b (Array Int Int))
(assert (eqrange a b 0 3))
(check-sat)
```

```
(error "Term of kind `eqrange` not supported in default mode, try `--arrays-exp`.")
```

```smt2
(set-logic ALL)
(declare-const a (Array Int Int))
(declare-const b (Array Int Int))
(assert (forall ((i Int)) (eqrange a b i (+ i 1))))
(check-sat)
(get-info :reason-unknown)
```

```
unknown
(:reason-unknown incomplete)
```

`get-value` evaluates it, and `--parse-only` accepts it without an error:

```smt2
(set-logic ALL)
(set-option :produce-models true)
(declare-const a (Array Int Int))
(declare-const b (Array Int Int))
(check-sat)
(get-value ((eqrange a b 0 3)))
```

```
sat
(((eqrange a b 0 3) true))
```

The refusal is a plain `LogicException`, without the "Logic restricted in
safe mode." prefix, and it suggests an option that safe mode refuses:

```
$ cvc5 --arrays-exp input.smt2
(error "Fatal error in option parsing: expert option arrays-exp cannot be set in safe mode.")
```

`IllegalChecker` would close both gaps: it looks under quantifiers (an
array constant under a `forall` is refused with "Logic restricted in safe
mode. Cannot handle assertion with term of kind STORE_ALL in this
configuration."), and `get-value` goes through it (`(get-value ((sin x)))`
is refused the same way). Nothing in cvc5 builds `EQ_RANGE` itself: only the
parser and the API make it, and the rewriter, the skolem cache and the proof
rule `ARRAYS_EQ_RANGE_EXPAND` only take it apart. (`simplify` goes through
no safe-mode check, for any kind: `(simplify (sin x))` prints `(sin x)`.)

**Suggested change:** when `--arrays-exp` is off, put `EQ_RANGE` into
`IllegalChecker` beside `STORE_ALL`, and make the error in `ppRewrite` a
`SafeLogicException`, or let `IllegalChecker` reject the input first.

## Codatatypes get past safe mode

Safe mode turns off codatatypes: `setDefaultsPre` sets `--datatypes-exp` to
false
([set_defaults.cpp:146](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/smt/set_defaults.cpp#L146)),
and `--datatypes-exp`, which "enables reasoning about codatatypes and
extended datatype terms", is an expert option
([datatypes_options.toml:168-174](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/options/datatypes_options.toml#L168-L174)).
With it off, `IllegalChecker` rejects `match` and nullables but nothing that
is a codatatype
([illegal_checker.cpp:86-92](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/smt/illegal_checker.cpp#L86-L92)).
The only check is in `TheoryDatatypes::preRegisterTerm`
([theory_datatypes.cpp:374-383](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/theory/datatypes/theory_datatypes.cpp#L374-L383)),
so `declare-codatatypes` is accepted, and an input with a codatatype is
refused only if a term of one reaches the datatypes solver:

```smt2
(set-logic ALL)
(declare-codatatypes ((S 0)) (((cons (hd Int) (tl S)))))
(declare-const x S)
(assert (= x (cons 0 x)))
(check-sat)
```

```
(error "Logic restricted in safe mode. Codatatypes not available in this configuration, try --datatypes-exp.")
```

But a constant of a codatatype that no assertion uses gets a model value,
which `--check-models` accepts, and which is made with a codatatype bound
variable:

```smt2
(set-logic ALL)
(set-option :produce-models true)
(declare-codatatypes ((S 0)) (((cons (hd Int) (tl S)))))
(declare-const x S)
(check-sat)
(get-value (x))
```

```
sat
((x (cons 0 cbv_S_0)))
```

And an assertion whose codatatype terms the rewriter removes is answered,
also with `--check-proofs`:

```smt2
(set-logic ALL)
(declare-codatatypes ((S 0)) (((cons (hd Int) (tl S)))))
(declare-const x S)
(assert (not (= (hd (cons 0 x)) 0)))
(check-sat)
```

```
unsat
```

The refusal also suggests `--datatypes-exp`, which safe mode refuses (see
the next entry). Inside cvc5, every `DType` is made with `isCo` false
(tuples, records, nullables, sygus grammars): only the parser's
`declare-codatatypes`
([smt2_term_parser.cpp:1159-1166](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/parser/smt2/smt2_term_parser.cpp#L1159-L1166))
and the API's `mkDatatypeDecl` make a codatatype.

**Suggested change:** when `--datatypes-exp` is off, refuse to declare a
codatatype, in `Solver::mkDatatypeSorts` and the other API calls that make
datatype sorts, with a `SafeLogicException`, so that safe mode rejects every
input with a codatatype in the same place.

## Safe-mode errors suggest options that safe mode refuses

In safe and stable builds, the hints in `IllegalChecker` and
`NoOpTheoryRewriter` are compiled out with
`#if !defined(CVC5_SAFE_MODE) && !defined(CVC5_STABLE_MODE)`
([illegal_checker.cpp:195-213](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/smt/illegal_checker.cpp#L195-L213),
[theory_rewriter.cpp:143-153](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/theory/theory_rewriter.cpp#L143-L153)).
Other messages keep their hints in every build. `SafeLogicException` adds a
prefix in a safe build but keeps the rest of the message
([logic_exception.h:48-61](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/smt/logic_exception.h#L48-L61)).
So the safe build suggests expert options that it then refuses:

| Input | Safe build prints | Source |
| --- | --- | --- |
| `(declare-codatatypes ((S 0)) (((cons (hd Int) (tl S)))))` | `Logic restricted in safe mode. Codatatypes not available in this configuration, try --datatypes-exp.` | [theory_datatypes.cpp:374-383](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/theory/datatypes/theory_datatypes.cpp#L374-L383) |
| `(set-logic HO_ALL)` and a constraint | `Logic restricted in safe mode. Higher-order logic not available in this configuration, try --uf-ho-exp.` | [theory_uf.cpp:123-131](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/theory/uf/theory_uf.cpp#L123-L131) |
| `(set-logic QF_UFC)` | `Logic restricted in safe mode. Logic with cardinality constraints not available in this configuration, try --uf-card-exp.` | [theory_uf.cpp:102-111](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/theory/uf/theory_uf.cpp#L102-L111) |
| `set.universe`, as above | `Extended set operators are not supported in default mode, try --sets-exp.` | [theory_sets.cpp:144-150](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/theory/sets/theory_sets.cpp#L144-L150) |
| `eqrange`, as above | ``Term of kind `eqrange` not supported in default mode, try `--arrays-exp`.`` | [theory_arrays.cpp:321-329](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/theory/arrays/theory_arrays.cpp#L321-L329) |

The same kind of hint is in `match` (`--datatypes-exp`,
[theory_datatypes.cpp:393-399](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/theory/datatypes/theory_datatypes.cpp#L393-L399)),
the arithmetic extensions (`--arith-exp`,
[theory_arith.cpp:137-144](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/theory/arith/theory_arith.cpp#L137-L144)),
set cardinality (`--sets-card-exp`) and relations (`--rels-exp`,
[theory_sets_private.cpp:212-218, 231-237](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/theory/sets/theory_sets_private.cpp#L212-L237)).
In those cases `IllegalChecker` rejects the input first, so the hint is not
printed.

Passing the suggested option makes things worse. The refusal says the
option already has the value it was given, and that leaving it out may help:

```
$ cvc5 --datatypes-exp input.smt2
(error "Fatal error in option parsing: expert option datatypes-exp cannot be set in safe mode. The value for datatypes-exp is already its current value (true). Omitting this option may avoid this exception.")
```

It is the default that is `true`. `setDefaultsPre` then sets the option to
false in safe mode
([set_defaults.cpp:144-146](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/smt/set_defaults.cpp#L144-L146)).
The code knows this
([solver_engine.cpp:2427-2435](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/smt/solver_engine.cpp#L2427-L2435),
"note this is not the case for options which safe mode explicitly
disables"), but it prints the remark anyway. The same happens for
`--uf-ho-exp` and `--uf-card-exp`.

**Suggested change:** make `SafeLogicException` take the hint as a separate
argument and drop it in safe and stable builds, as `IllegalChecker` already
does. Don't print the "already its current value" remark for an option that
`setDefaultsPre` fixes.

eikon has not ported these messages yet. When it does, it prints them
without the hints, and without the remark.

## Kinds that nothing builds

Three kinds are declared and handled in places, but nothing constructs them:

- `ARRAY_LAMBDA`
  ([arrays/kinds.toml:71-81](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/theory/arrays/kinds.toml#L71-L81)).
  Its comment says it is "used internally for substitutions in models (e.g.
  the Boolean terms converter)", and that converter is gone. Only its type
  rule
  ([theory_arrays_type_rules.cpp:230](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/theory/arrays/theory_arrays_type_rules.cpp#L230))
  and the Alethe node converter mention it.
- `BITVECTOR_ACKERMANNIZE_UDIV` and `BITVECTOR_ACKERMANNIZE_UREM`
  ([bv/kinds.toml:381-393](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/theory/bv/kinds.toml#L381-L393)).
  `TheoryBV` registers them as semi-evaluated
  ([theory_bv.cpp:86-87](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/theory/bv/theory_bv.cpp#L86-L87)),
  and the Alethe node converter has a case for them, but nothing makes a
  node of either kind.

We checked by searching `src/`, `include/` and the RARE files for each name,
and for anything that would build them.

**Suggested change:** delete them, together with their type rules and the
cases that handle them. Each one takes a `Kind` value, and so a slot in
every table indexed by kind.

## A pool annotation's type error names another attribute

When the term of `:inst-add-to-pool` or `:skolem-add-to-pool` does not have
the element type of the pool, the error is about `INST_ATTRIBUTE`, which the
input does not use:

```smt2
(set-logic ALL)
(declare-fun P (Int) Bool)
(declare-const S (Set Bool))
(assert (forall ((x Int)) (! (P x) :inst-add-to-pool ((+ x 1) S))))
(check-sat)
```

```
(error "Parse Error: input.smt2:4.64: Expecting a keyword at the head of INST_ATTRIBUTE.")
```

`QuantifierAnnotationTypeRule::computeType` writes the message of the
`INST_ATTRIBUTE` case in its `INST_ADD_TO_POOL` and `SKOLEM_ADD_TO_POOL`
case
([theory_quantifiers_type_rules.cpp:181-197](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/theory/quantifiers/theory_quantifiers_type_rules.cpp#L181-L197)).

The same rule also throws `TypeCheckingExceptionPrivate` in three places
(a non-keyword head of `INST_ATTRIBUTE`, a non-set argument of `INST_POOL`,
`INST_ADD_TO_POOL` or `SKOLEM_ADD_TO_POOL`), where the other type rules
write to `errOut` and return the null type. So `getTypeOrNull(true)`, which
promises to return the null type for an ill-typed term, throws on these.

**Suggested change:** write a message that names the annotation and says
what is expected, for example "Expecting the term of an add-to-pool
annotation to have the element type of the pool."; and write the other
three errors to `errOut` and return the null type, as the other rules do.

eikon makes the suggested change, with that message.

## A type rule writes to a null error stream

A type rule's `errOut` may be null: `Node::getType` and `getTypeOrNull`
first compute the type with no stream, and `getType` computes it again with
one only to build its exception
([node.h:1333-1352](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/expr/node.h#L1333-L1352)).
Every type rule checks `if (errOut)` before it writes, but for one:
`BitVectorConstantSymbolicTypeRule::computeType`, the rule of
`CONST_BITVECTOR_SYMBOLIC` (`@bv`), writes `(*errOut) << "expecting integer
argument to symbolic bitvector constant"` without the check
([theory_bv_type_rules.cpp:126-138](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/theory/bv/theory_bv_type_rules.cpp#L126-L138)).
So checking the type of an `@bv` whose argument is not an integer
dereferences a null pointer, where it should return the null type:

```c++
NodeManager nm;
Node n = nm.mkNode(Kind::CONST_BITVECTOR_SYMBOLIC,
                   nm.mkConst(true), nm.mkConstInt(Rational(4)));
n.getTypeOrNull(true);  // or n.getType(true)
```

Linked with the safe build's objects, this ends with a segmentation fault.
No input reaches it: `@bv` is built only by `RewriteDbNodeConverter`, with
integer constants
([rewrite_db_term_process.cpp:80-89](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/rewriter/rewrite_db_term_process.cpp#L80-L89)).
eikon makes the suggested change: it returns the null type.

**Suggested change:** wrap the write in `if (errOut)`, as the other rules
do.

## The tester's type rule does not check its operator

The type rules of `APPLY_CONSTRUCTOR` and `APPLY_SELECTOR` first check that
their operator is a constructor or a selector ("expected constructor to
apply", "expected selector to apply";
[theory_datatypes_type_rules.cpp:53-61](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/theory/datatypes/theory_datatypes_type_rules.cpp#L53-L61),
[158-165](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/theory/datatypes/theory_datatypes_type_rules.cpp#L158-L165)).
The rule of `APPLY_TESTER` does not: when it checks, it takes the first
child of its operator's type as the datatype tested
(`TypeNode t = testType[0];`,
[theory_datatypes_type_rules.cpp:239-289](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/theory/datatypes/theory_datatypes_type_rules.cpp#L239-L289)).
The API's `mkTerm` checks only the number of children before it checks the
term's type, so an API user can apply anything as a tester:

```c++
TermManager tm;
DatatypeDecl decl = tm.mkDatatypeDecl("D");
DatatypeConstructorDecl c = tm.mkDatatypeConstructorDecl("c");
c.addSelector("s", tm.getIntegerSort());
decl.addConstructor(c);
Sort d = tm.mkDatatypeSort(decl);
Term x = tm.mkConst(d, "x");
Term f = tm.mkConst(tm.mkFunctionSort({d}, tm.getBooleanSort()), "f");
Term t1 = tm.mkTerm(Kind::APPLY_TESTER, {f, x});
std::cout << t1 << std::endl;
Term t2 = tm.mkTerm(Kind::APPLY_TESTER, {tm.mkInteger(1), x});
```

With the safe build's library, `t1` is accepted as a Boolean term, since the
first child of `f`'s type is `D`, and printing it aborts in
`DType::datatypeOf`
([dtype.cpp:100-112](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/expr/dtype.cpp#L100-L112)):

```
Fatal failure within static const DType &cvc5::internal::DType::datatypeOf(Node) at src/expr/dtype.cpp:111
Unhandled case encountered arg must be a datatype constructor, selector, or tester
```

`t2` reads past the end of the children of `Int`, a type with none, and the
program ends with a segmentation fault. The parser makes `APPLY_TESTER` only
with a tester (`(_ is c)`), so no SMT-LIB input reaches this. eikon makes the
suggested change: both terms have the null type.

**Suggested change:** begin the rule as the other two do: if the operator's
type is not a tester type (`isDatatypeTester()`), write "expected tester to
apply" and return the null type, before anything else is checked.

## Printing a large finite cardinality

A `Cardinality` stores a finite cardinality n as `d_card` = n + 1, and one
too large to represent (2^64 or more) as `d_card` = `s_largeFiniteCard`,
2^64 + 1
([cardinality.cpp:28-29](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/util/cardinality.cpp#L28-L29)),
of which `isLargeFinite()` is true. Its `operator<<` prints a finite
cardinality through `getFiniteCardinality()`
([cardinality.cpp:334-350](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/util/cardinality.cpp#L334-L350)),
which asserts that it is not large
([cardinality.cpp:54-60](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/util/cardinality.cpp#L54-L60)).
The cardinality of `(Array (_ BitVec 64) (_ BitVec 64))`, for example, is
large:

```c++
Cardinality c(Integer(2).pow(64));
c ^= Cardinality(Integer(2).pow(64));
std::cout << c << std::endl;
```

Compiled from cvc5's `src/util/cardinality.cpp` without assertions, as the
safe build is, this prints `18446744073709551616`, `d_card - 1`, which is
2^64 and not the cardinality, 2^(64 · 2^64). With `CVC5_ASSERTIONS` it
aborts:

```
Fatal failure within Integer cvc5::internal::Cardinality::getFiniteCardinality() const at src/util/cardinality.cpp:58
Check failure

 !isLargeFinite()
This cardinality is finite, but too large to represent.
```

No output of the safe build prints a large cardinality that we found (the
message of the sets' cardinality extension prints only infinite ones), so
this shows in trace output and in debug builds. eikon makes the suggested
change: it prints `>= 2^64`, with and without assertions.

**Suggested change:** print a large finite cardinality as such, for example
`>= 2^64` (a cardinality is large from 2^64 on), in `operator<<`, before it
calls `getFiniteCardinality()`.

## Copying a set enumerator loses the elements it has seen

`SetEnumerator` enumerates the sets of a type by counting: `d_currentSetIndex`
is a bit mask over `d_elementsSoFar`, the elements drawn so far from the
element type, and a new element is drawn each time the index reaches a power
of 2
([theory_sets_type_enumerator.cpp:68-108](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/theory/sets/theory_sets_type_enumerator.cpp#L68-L108)).
Its copy constructor copies every member but `d_elementsSoFar`
([theory_sets_type_enumerator.cpp:32-40](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/theory/sets/theory_sets_type_enumerator.cpp#L32-L40)),
so a copy made after the first element is drawn never reaches a power of 2
again (until the index wraps around): it returns the empty set forever and
never finishes. A `TypeEnumerator` copies the enumerator it wraps through
`clone()`, which calls this constructor
([type_enumerator.h:97-100, 122](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/theory/type_enumerator.h#L97-L122)):

```c++
NodeManager nm;
theory::TypeEnumerator te(nm.mkSetType(nm.booleanType()));
std::cout << "original:";
theory::TypeEnumerator* copy = nullptr;
for (int i = 0; i < 6 && !te.isFinished(); ++i, ++te)
{
  if (i == 2) copy = new theory::TypeEnumerator(te);
  std::cout << " " << *te;
}
std::cout << (te.isFinished() ? " (finished)" : "") << "\ncopy:    ";
for (int i = 2; i < 8 && !copy->isFinished(); ++i, ++*copy)
{
  std::cout << " " << **copy;
}
std::cout << (copy->isFinished() ? " (finished)" : " ...") << "\n";
```

Linked with the safe build's objects, this prints

```
original: (as set.empty (Set Bool)) (set.singleton false) (set.singleton true) (set.union (set.singleton true) (set.singleton false)) (finished)
copy:     (set.singleton true) (as set.empty (Set Bool)) (as set.empty (Set Bool)) (as set.empty (Set Bool)) (as set.empty (Set Bool)) (as set.empty (Set Bool)) ...
```

The copy should continue with `(set.union (set.singleton true) (set.singleton
false))` and finish; `(Set Bool)` has four values.

Copies are made where nobody writes one. `TermEnumeration` keeps its
enumerators in a `std::vector<TypeEnumerator>` and appends one for each new
type
([term_enumeration.cpp:28-49](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/theory/quantifiers/term_enumeration.cpp#L28-L49));
`TypeEnumerator` has no move constructor, so when the vector grows, it copies
every enumerator it holds, and a set enumerator that has been incremented
loses its elements. A lost element shows only for an index above 0 (index 0
is the first value, which `d_enum_terms` keeps). The callers that ask for
one are `SygusSampler::getRandomValue`, which falls back on the term
enumeration for every type other than Booleans, bit-vectors, floating-point
numbers, strings, integers and reals, at an index drawn at random
([sygus_sampler.cpp:609-621](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/theory/quantifiers/sygus_sampler.cpp#L609-L621)),
and the conjecture generator (`--conjecture-gen`, expert;
[conjecture_generator.cpp:1463-1543](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/theory/quantifiers/conjecture_generator.cpp#L1463-L1543)).
Safe mode reaches the sampler through SyGuS solution reconstruction
([rcons_type_info.cpp:45-47](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/theory/quantifiers/sygus/rcons_type_info.cpp#L45-L47);
`--sygus-si` and `--sygus-si-rcons` are regular options). There, once a
second such type is enumerated, every later sample of a set is the empty set.
We have not found an input whose output this changes; it skews the samples,
which only guide the search.

eikon makes the suggested change: its `SetEnumerator` is copied member by
member, and the copy continues where the original is.

**Suggested change:** delete the copy constructor, so that the implicit one
copies every member, `d_elementsSoFar` included; or add
`d_elementsSoFar(enumerator.d_elementsSoFar)` to it.

## TypeEnumerator's checks create nodes, on some compilers

In a build with assertions, `TypeEnumerator::isFinished` checks that the
enumerator it wraps throws `NoMoreValuesException` from `operator*` exactly
when it is finished, by calling `operator*`
([type_enumerator.h:132-169](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/theory/type_enumerator.h#L132-L169)),
and `TypeEnumerator::operator*` checks the converse
([type_enumerator.h:170-192](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/theory/type_enumerator.h#L170-L192)).
Three things are wrong with them.

- The guards disagree. The check in `isFinished` is compiled when
  `defined(CVC5_ASSERTIONS) && !(defined(__clang__))`, the one in
  `operator*` when `defined(CVC5_ASSERTIONS) && !(defined(__APPLE__) &&
  defined(__clang__))`. The comment inside the first gives the second's
  condition as its own, and the comments that close both give a third,
  `!(APPLE || clang)`. The workaround they share is
  for a code-generation bug of clang 3.0, from 2012
  ([llvm bug 13359](http://llvm.org/bugs/show_bug.cgi?id=13359)).
- The check in `isFinished` has side effects. `operator*` of an enumerator
  creates nodes, and `isFinished` is called where `operator*` would not be:
  `ArrayEnumerator::operator++` increments its last constituent and asks
  whether it is finished
  ([arrays/type_enumerator.cpp:107-119](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/theory/arrays/type_enumerator.cpp#L107-L119)),
  so with the check the constituent's value is made there, also after the
  last increment, when nobody asks for it.
- So a build with assertions numbers nodes differently depending on the
  compiler: with gcc it creates nodes that a production build, or a build
  with assertions and clang, does not. Node ids decide the order of children
  in many rewrites (of an equality in UF, for example,
  [theory_uf_rewriter.cpp:65](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/theory/uf/theory_uf_rewriter.cpp#L65)),
  so the builds can take different paths on the same input.

To show the second point we compiled cvc5's `arrays/type_enumerator.cpp`
against a copy of `type_enumerator.h` whose first guard is `#if 1`, as gcc
compiles it with assertions, and linked it in place of the safe build's
object. Enumerating 30 values of `(Array Int (Array Int Int))` and then
making a bound variable:

```c++
NodeManager nm;
TypeNode t = nm.mkArrayType(nm.integerType(),
                            nm.mkArrayType(nm.integerType(), nm.integerType()));
theory::TypeEnumerator te(t);
for (int i = 0; i < 30 && !te.isFinished(); ++i, ++te)
{
  std::cout << (*te).getId() << " ";
}
std::cout << "\nnext node: " << nm.mkBoundVar("x", nm.integerType()).getId()
          << "\n";
```

Both give the same 30 values with the same ids, `320 324 ... 408`, but the
bound variable is node 409 with the safe build's object and 411 with the
check: the check made two nodes (the constituent's 31st value) that nothing
uses.

eikon makes the suggested change: it has no check in `isFinished`, and the
one in `operator*` with its `assertions` feature, on every compiler. Its
`assertions` build then numbers nodes as the safe build does; when it had
the check in `isFinished`, it did not, after enumerating an array type.

**Suggested change:** make the check in `isFinished` free of side effects,
or drop it (the one in `operator*` covers the same property, from the other
side, where `operator*` is called anyway); and give the one in `operator*`
the guard `CVC5_ASSERTIONS` alone, so that every compiler checks the same
way.

## `get-option` prints the AST output language as `undefined_language`

`operator<<` of `Language` has a case for each language but `LANG_AST`,
which its `default` prints as `undefined_language`
([language.cpp:19-30](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/options/language.cpp#L19-L30)).
`get-option` prints the output language with it, so

```smt2
(set-option :output-language ast)
(get-option :output-language)
```

prints

```
undefined_language
```

which `toLanguage` does not read back
([language.cpp:34-61](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/options/language.cpp#L34-L61)); every
other language prints as a name it reads (`LANG_AUTO`, `LANG_SMTLIB_V2_6`,
`LANG_SYGUS_V2`). eikon makes the suggested change.

**Suggested change:** add `case Language::LANG_AST: out << "LANG_AST";
break;`, which `toLanguage` reads.

## The output language `smt2-tptp` aborts at its first output

`toLanguage` reads `smt2-tptp` as `LANG_SMTLIB_V2_6_TPTP`
([language.cpp:42-45](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/options/language.cpp#L42-L45)), and
`--lang help` lists it as an output language
([options_handler.cpp:130](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/options/options_handler.cpp#L130)),
but `Printer::makePrinter` has no printer for it
([printer.cpp:36-51](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/printer/printer.cpp#L36-L51)). So with

```smt2
(set-option :output-language smt2-tptp)
(set-logic ALL)
(declare-const x Int)
(simplify (+ x 1))
```

(or `--output-lang=smt2-tptp` and any input) the safe build aborts (exit
code 134) at the first thing it prints:

```
Fatal failure within static unique_ptr<Printer> cvc5::internal::Printer::makePrinter(Language) at src/printer/printer.cpp:51
Unhandled case encountered LANG_SMTLIB_V2_6_TPTP
```

The language is what is left of the TPTP support that cvc5 has removed: there
is no TPTP parser in `src/parser`, `setInputLanguage` refuses it as an input
language ([options_handler.cpp:152](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/options/options_handler.cpp#L152)),
and the two options of TPTP models, `--tptp-models` and
`--tptp-model-verification`
([main_options.toml:132-146](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/options/main_options.toml#L132-L146)),
are read nowhere in `src/` (both are expert, so safe mode refuses them).
No regression uses `smt2-tptp` or these options. eikon makes the suggested
change: `smt2-tptp` is an unknown language, and the two options are not
there.

**Suggested change:** remove `LANG_SMTLIB_V2_6_TPTP` (from `Language`,
`operator<<`, `toLanguage`, `isLangSmt2` and `setInputLanguage`), its line in
the help of `--lang`, and the options `tptpModels` and
`tptpModelVerification`.

## Code that nothing reaches

- `DatatypesEnumerator::hasCycles`
  ([datatypes/type_enumerator.h:67-77](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/theory/datatypes/type_enumerator.h#L67-L77)):
  never called; the constructor calls `hasCyclesDt` directly
  ([datatypes/type_enumerator.cpp:242](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/theory/datatypes/type_enumerator.cpp#L242)).
- `TermEnumeration::getDomain`
  ([term_enumeration.cpp:53-71](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/theory/quantifiers/term_enumeration.cpp#L53-L71)):
  never called. `d_qbi`, which only it reads, is null in every
  `TermEnumeration` cvc5 makes (the term registry's,
  [term_registry.cpp:35](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/theory/quantifiers/term_registry.cpp#L35),
  and the sygus sampler's).
- `TypeEnumeratorProperties::getFixedCardinality`
  ([type_enumerator.h:80](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/theory/type_enumerator.h#L80)):
  never called. It reads `d_fixed_card` with `operator[]`, so a call would
  also insert 0 for a type that has no entry.
- The locals `typ_enum_map` and `typ_enum` in
  `TheoryDatatypes::collectModelValues`
  ([theory_datatypes.cpp:1170-1171](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/theory/datatypes/theory_datatypes.cpp#L1170-L1171)):
  declared, never used.
- The error branch of `register_enumerator` in the generator of
  `type_enumerator.cpp`
  ([mktheorytraits.py:111-117](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/theory/mktheorytraits.py#L111-L117)).
  `register_kinds` adds the kind's name to `type_kinds` or `type_constants`
  just before it registers the kind's enumerator
  ([mktheorytraits.py:128-142](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/theory/mktheorytraits.py#L128-L142)),
  for each of the six kind types that the validator accepts; it stops on any
  other type before (`found kind with invalid type: ...`,
  [theory_validator.py:194-196](https://github.com/cvc5/cvc5/blob/3c7bf3e8de9492898539f0a8a3b1eea481de1f34/src/expr/theory_validator.py#L194-L196)).
  The message, "enumerator must appear after definition", dates from when
  enumerators were declared apart from kinds, and it would print the kind's
  table as the file name: `register_kinds` passes `kind` for `filename`.

We checked each by searching `src/` and `include/` for its name.

**Suggested change:** delete them. eikon leaves out `hasCycles` and
`getFixedCardinality`; the others are in files it has not ported yet. It
keeps the generator's branch, which guards against a kinds file that the
validator might let through one day, and passes it the file name.
