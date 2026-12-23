# What we think should change in cvc5

This list is for cvc5's maintainers. eikon ports cvc5's safe build to Rust,
file by file, at commit
[2a078f06](https://github.com/cvc5/cvc5/tree/2a078f06930b52bdfaa46e31d8443504b2a98c63), the release 1.5.0.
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
([set_defaults.cpp:154](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/set_defaults.cpp#L154)),
and `--sets-exp` is an expert option, so it cannot be turned back on. But
`set.universe`, `set.complement` and `set.comprehension` are not in
`IllegalChecker`, which is where safe mode rejects other excluded kinds
([illegal_checker.cpp:39-167](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/illegal_checker.cpp#L39-L167);
the relations are at lines 103-114). The only check is in
`TheorySets::ppRewrite`
([theory_sets.cpp:140-151](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/sets/theory_sets.cpp#L140-L151)),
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

## Codatatypes get past safe mode

Safe mode turns off codatatypes: `setDefaultsPre` sets `--datatypes-exp` to
false
([set_defaults.cpp:146](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/set_defaults.cpp#L146)),
and `--datatypes-exp`, which "enables reasoning about codatatypes and
extended datatype terms", is an expert option
([datatypes_options.toml:168-174](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/options/datatypes_options.toml#L168-L174)).
With it off, `IllegalChecker` rejects `match` and nullables but nothing that
is a codatatype
([illegal_checker.cpp:86-92](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/illegal_checker.cpp#L86-L92)).
The only check is in `TheoryDatatypes::preRegisterTerm`
([theory_datatypes.cpp:374-383](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/datatypes/theory_datatypes.cpp#L374-L383)),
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
([smt2_term_parser.cpp:1159-1166](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/parser/smt2/smt2_term_parser.cpp#L1159-L1166))
and the API's `mkDatatypeDecl` make a codatatype.

**Suggested change:** when `--datatypes-exp` is off, refuse to declare a
codatatype, in `Solver::mkDatatypeSorts` and the other API calls that make
datatype sorts, with a `SafeLogicException`, so that safe mode rejects every
input with a codatatype in the same place.

## Nested-recursive datatypes get past safe mode

A datatype is nested-recursive when it occurs in the type of one of its
fields under a type constructor that is not one of its own datatypes, as in
`(Array Int DD)` for `DD`. cvc5 handles such a datatype only with
`--dt-nested-rec`, an expert option and false by default
([datatypes_options.toml:52-58](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/options/datatypes_options.toml#L52-L58)),
so never in safe mode. But the only check is in
`TheoryDatatypes::preRegisterTerm`
([theory_datatypes.cpp:364-372](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/datatypes/theory_datatypes.cpp#L364-L372)),
whereas a datatype that is not well-founded or not regular is refused when
its sort is made
([cvc5.cpp:5766-5769](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/api/cpp/cvc5.cpp#L5766-L5769),
[5792-5795](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/api/cpp/cvc5.cpp#L5792-L5795)). So an input with a
nested-recursive datatype is refused only if a term of it reaches the
datatypes solver:

```smt2
(set-logic ALL)
(declare-datatypes ((DD 0)) (((c (f (Array Int DD))) (e))))
(declare-const a DD)
(assert ((_ is c) a))
(check-sat)
```

```
(error "Cannot handle nested-recursive datatype DD")
```

But a constant of one that no assertion uses gets a model value:

```smt2
(set-logic ALL)
(set-option :produce-models true)
(declare-datatypes ((DD 0)) (((c (f (Array Int DD))) (e))))
(declare-const a DD)
(check-sat)
(get-value (a))
```

```
sat
((a e))
```

And an input that preprocessing closes before any term reaches the solver
is answered, also with `--check-proofs`:

```smt2
(set-logic QF_AUFDTLIA)
(declare-datatypes ((DD 0)) (((c (f (Array Int DD))) (e))))
(declare-const a DD)
(assert ((_ is c) a))
(assert (= (select (f a) 0) a))
(assert (not (= (select (f a) 0) a)))
(check-sat)
```

```
unsat
```

**Suggested change:** when `--dt-nested-rec` is off, refuse a
nested-recursive datatype when its sort is made, as one that is not
well-founded is refused. The `TermManager` does not see a solver's options,
so the check belongs where the solver first takes the sort, such as the
parser's `ParserState::mkMutualDatatypeTypes`. eikon, whose
`--dt-nested-rec` is always false, refuses it in
`TermManager::mkDatatypeSort` and `mkDatatypeSorts`, where it refuses a
datatype that is not well-founded; the check in `preRegisterTerm` stays,
unreached. No regression of cvc5's changes answer: each one with a
nested-recursive datatype is refused by cvc5 too, or needs `--dt-nested-rec`.

## Bounded integers build `set.card` in safe mode

Safe mode turns off set cardinality: `setDefaultsPre` sets
`--sets-card-exp` to false
([set_defaults.cpp:149](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/set_defaults.cpp#L149)),
and `--sets-card-exp` is an expert option
([sets_options.toml:28-34](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/options/sets_options.toml#L28-L34)).
With it off, `IllegalChecker` rejects `set.card` in assertions
([illegal_checker.cpp:97-102](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/illegal_checker.cpp#L97-L102)),
the sets rewriter leaves it alone
([theory_sets_rewriter.cpp:307-313](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/sets/theory_sets_rewriter.cpp#L307-L313)),
and the sets solver refuses it if it is ever registered
([theory_sets_private.cpp:203-221](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/sets/theory_sets_private.cpp#L203-L221)).

But `--fmf-bound`, a regular option that safe mode allows, builds
`set.card` itself. When a quantified variable is bounded by a set
membership, bounded integers make `(set.card S)` the variable's range
([bounded_integers.cpp:521-533](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/fmf/bounded_integers.cpp#L521-L533))
and register a decision strategy for it
([bounded_integers.cpp:682-710](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/fmf/bounded_integers.cpp#L682-L710)).
That strategy works around the missing cardinality: it always puts a proxy
in place of a `set.card` range, and it asserts that `S` equals a
characteristic set instead of a bound on `(set.card S)`
([bounded_integers.cpp:40-103](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/fmf/bounded_integers.cpp#L40-L103)).
So when the set is ground, the term is built but never asserted, and the
answers are right:

```smt2
(set-logic ALL)
(declare-fun S () (Set Int))
(assert (forall ((x Int)) (=> (set.member x S) (> x 0))))
(assert (set.member 3 S))
(check-sat)
```

The safe build answers `sat` with `--fmf-bound` and `unknown` without it.

When the set depends on another quantified variable, it is asserted.
Bounded integers then put a new integer `bir` in place of the range
([bounded_integers.cpp:688-696](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/fmf/bounded_integers.cpp#L688-L696))
and, for each instance of the set that the model is checked on, assert
that its cardinality is at most `bir`
([bounded_integers.cpp:929-942](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/fmf/bounded_integers.cpp#L929-L942)).
That lemma reaches the sets solver:

```smt2
(set-logic ALL)
(declare-fun S () (Set Int))
(declare-fun f (Int) (Set Int))
(assert (forall ((x Int) (y Int)) (=> (and (set.member x S) (set.member y (f x))) (> y x))))
(assert (set.member 3 S))
(assert (set.member 4 (f 3)))
(check-sat)
```

gives, with `--fmf-bound`,

```
(error "Logic restricted in safe mode. Set cardinality is not supported in this configuration, try --sets-card-exp.")
```

and `unknown` without it. The input has no `set.card`. The error blames
the input for a term the solver made, and it suggests an option that safe
mode refuses ("Safe-mode errors suggest options that safe mode refuses",
below). And even where the term is never asserted, code that safe mode
runs depends on set cardinality, which safe mode means to leave out: a
safe build cannot drop `SET_CARD`, its type rule or the cardinality
extension.

In a logic without arithmetic, the integer terms of these strategies stop
the safe build first. With `(set-logic UFFS)`:

```smt2
(set-logic UFFS)
(declare-sort U 0)
(declare-fun f (U) (Set U))
(declare-fun P (U U) Bool)
(declare-const a U)
(declare-const b U)
(assert (forall ((x U) (y U)) (=> (and (or (= x a) (= x b)) (set.member y (f x))) (P x y))))
(assert (set.member b (f a)))
(check-sat)
```

gives, with `--fmf-bound`,

```
(error "The logic was specified as UFFS, which doesn't include THEORY_ARITH, but got a term for that theory during solving.
The term:
0")
```

Here the `0` is from the bound on `bir`. A ground set range, such as `S`
in the first input, gives the same error in `UFFS`, through its proxy
`pbir`
([bounded_integers.cpp:46-51](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/fmf/bounded_integers.cpp#L46-L51)).

**Suggested change:** keep a set-membership bound without building
`set.card`. Give `IntRangeDecisionHeuristic` the set and the kind of bound,
and test the bound type (`BOUND_SET_MEMBER`) instead of
`r.getKind() == Kind::SET_CARD`. Key `d_rms` on the set or on the proxy.
When the set depends on other quantified variables, only its cardinality
could tie a new bound to it: make no `bir`, no strategy and no
`QUANTIFIERS_BINT_MIN_NG` lemma for it, and let the model check iterate
over the values of its instances, as it does for a fixed set of terms that
depend on other variables. Then `SET_CARD` is built only when
`--sets-card-exp` is on, and the second input above has an answer
(`sat`; `unsat` with `(assert (not (P a b)))` added). For the ground set's
proxy in a logic without arithmetic, the strategy could decide on fresh
Boolean literals, which its proxy lemmas then tie to the characteristic
sets, instead of on bounds of an integer.

eikon has no set cardinality: no `SET_CARD` kind or API kind, no
`set.card` symbol, type rule, printer or rewriter case, no `SETS_CARD_*`
inferences, and not the RARE rules of sets/rewrites-card. Its bounded
integers do the first part of the suggested change: a variable bounded by
a set membership keeps the set as its range, and a set that depends on
other variables has no `bir`, strategy or lemma
([bounded_integers.rs](../src/theory/quantifiers/fmf/bounded_integers.rs)).
So eikon answers the `UFFS` input above (`sat`, and `unsat` with the added
assertion), where the safe build stops, and the second input (`sat`, with
`--fmf-bound`), where the safe build gives the error above. It keeps the
integer proxy of a ground set range, and the error it gives in `UFFS`.

## Safe mode accepts logic names of the theories it disables

Safe mode disables floating point, finite fields and separation logic, and
refuses their terms in assertions. But `LogicInfo` parses their logic names
in every build
([logic_info.cpp:531-535](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/logic_info.cpp#L531-L535),
[578-589](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/logic_info.cpp#L578-L589)),
and the safe build accepts them:

```smt2
(set-logic QF_FP)
(declare-const b Bool)
(assert b)
(check-sat)
```

gives `sat`, and so do `QF_FF`, `QF_BVFP`, `QF_FFDT`, `AUFBVFPDTNIRA`,
`SEP_LIA` and `QF_SEP_LIA`. Only a term of the disabled theory is refused:
with `(declare-const x Float32)` and `(assert (fp.isNaN x))`, `QF_FP` gives

```
(error "Logic restricted in safe mode. Cannot handle assertion with term of kind fp.isNaN in this configuration.")
```

Seven regressions in regress0 are answered this way. Their logic names name
floating point or finite fields, and their terms do not use them:
`arith/issue9427-cdiv-neg`, `bv/issue9415-bv2nat`, `nl/issue9420-mod-abs`
and `quantifiers/issue8575-bv2nat` (`AUFBVFPDTNIRA`),
`datatypes/proj-issue752-ipc` (`QF_FFDT`), `parser/non-std-char` (`ABVFP`)
and `preprocess/proj-issue749-ensureRew` (`QF_ABVFFLIA`). Two more are in
regress1, both `AUFBVFPDTNIRA`: `arith/issue9427-cdiv-def` and
`quantifiers/issue9427-cdiv-axiom`; regress2 to regress4 have none.

Safe mode refuses the logic names of the other things it disables. A
higher-order logic (`HO_`) and one with cardinality constraints (`C`) are
refused when `TheoryUF` is set up, before any term is seen
([theory_uf.cpp:102-111](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/uf/theory_uf.cpp#L102-L111),
[123-131](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/uf/theory_uf.cpp#L123-L131)). So a logic that safe
mode cannot support is accepted or refused depending on which theory it
names. Accepting it also says that the theory is available, which it is not.

**Suggested change:** in safe mode, refuse a logic that names floating
point, finite fields or separation logic, with a `SafeLogicException` like
the ones for `HO_` and `C`. Check this where the user's logic is
finalized, for instance in `setDefaultsPre`, which already holds safe
mode's other restrictions
([set_defaults.cpp:134-198](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/set_defaults.cpp#L134-L198)).
`ALL` names none of them and should stay accepted, with those theories
disabled.

eikon does not know these logic names: `set-logic` refuses `FP`, `FF` and
`SEP_`, as it refuses `HO_` and `C` (porting.md, "Logic names"), so it
refuses the nine regressions above.

## Safe-mode errors suggest options that safe mode refuses

In safe and stable builds, the illegal-kind hints in `IllegalChecker` and
`NoOpTheoryRewriter` are compiled out with
`#if !defined(CVC5_SAFE_MODE) && !defined(CVC5_STABLE_MODE)`
([illegal_checker.cpp:195-213](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/illegal_checker.cpp#L195-L213),
[theory_rewriter.cpp:143-153](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/theory_rewriter.cpp#L143-L153)).
Other messages keep their hints in every build. `SafeLogicException` adds a
prefix in a safe build but keeps the rest of the message
([logic_exception.h:48-61](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/logic_exception.h#L48-L61)).
So the safe build suggests expert options that it then refuses:

| Input | Safe build prints | Source |
| --- | --- | --- |
| `(declare-codatatypes ((S 0)) (((cons (hd Int) (tl S)))))` | `Logic restricted in safe mode. Codatatypes not available in this configuration, try --datatypes-exp.` | [theory_datatypes.cpp:374-383](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/datatypes/theory_datatypes.cpp#L374-L383) |
| `(set-logic HO_ALL)` and a constraint | `Logic restricted in safe mode. Higher-order logic not available in this configuration, try --uf-ho-exp.` | [theory_uf.cpp:123-131](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/uf/theory_uf.cpp#L123-L131) |
| `(set-logic QF_UFC)` | `Logic restricted in safe mode. Logic with cardinality constraints not available in this configuration, try --uf-card-exp.` | [theory_uf.cpp:102-111](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/uf/theory_uf.cpp#L102-L111) |
| `set.universe`, as above | `Extended set operators are not supported in default mode, try --sets-exp.` | [theory_sets.cpp:144-150](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/sets/theory_sets.cpp#L144-L150) |

The same kind of hint is in `match` (`--datatypes-exp`,
[theory_datatypes.cpp:393-399](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/datatypes/theory_datatypes.cpp#L393-L399)),
the arithmetic extensions (`--arith-exp`,
[theory_arith.cpp:137-144](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/theory_arith.cpp#L137-L144)),
set cardinality (`--sets-card-exp`) and relations (`--rels-exp`,
[theory_sets_private.cpp:212-218, 231-237](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/sets/theory_sets_private.cpp#L212-L237)).
In those cases `IllegalChecker` usually rejects the input first, so the
hint is not printed. It does not on the paths of "Safe mode checks the
assertions before global definitions join them".

`IllegalChecker` itself suggests the `HO_` logic prefix when it rejects a
function term in first-order logic. The prefix is unavailable in safe mode.
eikon keeps the reason for the error and omits that suggestion.
[Function-term error](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/illegal_checker.cpp#L257-L270)

Passing the suggested option makes things worse. The refusal says the
option already has the value it was given, and that leaving it out may help:

```
$ cvc5 --datatypes-exp input.smt2
(error "Fatal error in option parsing: expert option datatypes-exp cannot be set in safe mode. The value for datatypes-exp is already its current value (true). Omitting this option may avoid this exception.")
```

It is the default that is `true`. `setDefaultsPre` then sets the option to
false in safe mode
([set_defaults.cpp:144-146](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/set_defaults.cpp#L144-L146)).
The code knows this
([solver_engine.cpp:2427-2435](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/solver_engine.cpp#L2427-L2435),
"note this is not the case for options which safe mode explicitly
disables"), but it prints the remark anyway. The same happens for
`--uf-ho-exp` and `--uf-card-exp`.

**Suggested change:** make `SafeLogicException` take the hint as a separate
argument and drop it in safe and stable builds, as `IllegalChecker` already
does. Don't print the "already its current value" remark for an option that
`setDefaultsPre` fixes.

eikon rejects higher-order and cardinality constraint logic names when it
parses them. Those diagnostics omit the unusable option hints. The other
messages will follow the same convention as their checks are ported.
TheoryUF's own errors also suggest what safe mode refuses: "Try adding the
logic prefix HO_." for function terms and higher-order applications
([ppRewrite](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/uf/theory_uf.cpp#L253-L283),
[preRegisterTerm](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/uf/theory_uf.cpp#L323-L331),
[default case](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/uf/theory_uf.cpp#L383-L389)),
and "Try using a logic containing "UFC"." for an asserted cardinality
constraint
([notifyFact](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/uf/theory_uf.cpp#L215-L227)).
On the inputs we tried, the parser rejects first (`->` is not a type,
`fmf.card` is not declared, and equality of functions needs `HO_`), so the
safe build does not print them from SMT-LIB. eikon's TheoryUF keeps the
reasons and omits the hints.

The parser's own errors give the same hint, and the safe build prints them:

| Input | Safe build prints | Source |
| --- | --- | --- |
| `(declare-fun f (Int) Int)` in `QF_LIA` | `Functions (of non-zero arity) cannot be declared in logic QF_LIA. Try including UF or adding the prefix HO_.` | [smt2_state.cpp:1107-1117](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/parser/smt2/smt2_state.cpp#L1107-L1117) |
| `(= f g)` of two functions in `QF_UF` | `Cannot apply equality to functions unless logic is prefixed by HO_.` | [smt2_state.cpp:1549-1555](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/parser/smt2/smt2_state.cpp#L1549-L1555) |
| `(f true)` of a binary `f` in `QF_UF` | `Cannot partially apply functions unless logic is prefixed by HO_.` | [smt2_state.cpp:1701-1705](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/parser/smt2/smt2_state.cpp#L1701-L1705) |

eikon's parser keeps the reasons and omits the hints ("Try including UF.",
"Cannot apply equality to functions.", "Cannot partially apply
functions.").

`TheoryArrays::ppRewrite` suggests `--arrays-exp` for a constant array:
"Term of kind `STORE_ALL` not supported in default mode, try
`--arrays-exp`."
([theory_arrays.cpp:318-330](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arrays/theory_arrays.cpp#L318-L330)). `IllegalChecker`
rejects a constant array in an assertion first: on `(assert (= a ((as const
(Array I Bool)) true)))` in `QF_AX`, the safe build prints "Logic
restricted in safe mode. Cannot handle assertion with term of kind
STORE_ALL in this configuration." eikon's TheoryArrays keeps the reason and
omits the hint.

The strings solver's model construction warns about lengths beyond
`--strings-model-max-len` ([theory_strings.cpp:345-357](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/strings/theory_strings.cpp#L345-L357)),
an expert option that the safe build refuses:

```
$ cat oob.smt2
(set-logic QF_SLIA)
(set-option :produce-models true)
(declare-const x String)
(assert (= (str.len x) 70000))
(check-sat)
(get-value ((str.len x)))
$ cvc5 oob.smt2
sat
The model was computed to have strings of length 70000. Based on the current value of option --strings-model-max-len, we only allow strings up to length 65536
...
$ cvc5 --strings-model-max-len=100000 oob.smt2
(error "Fatal error in option parsing: expert option strings-model-max-len cannot be set in safe mode.")
```

eikon's warning keeps the lengths and omits the option ("The model was
computed to have strings of length 70000. We only allow strings up to
length 65536").

The parser warns when it makes a fresh bound variable because the variable
of that name occurs in a `let` term in scope, and the warning suggests
`--fresh-binders`, which is expert
([parser_state.cpp:256-270](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/parser/parser_state.cpp#L256-L270),
the input is in "Two bound variables of one name and sort are one in a CPC
proof"):

```
$ cvc5 issue11066-fresh-binders-err.smt2
Constructing a fresh variable for x since this symbol occurs in a let term that is present in the current context. Set fresh-binders to true or use -q to avoid this warning.
unsat
$ cvc5 --fresh-binders issue11066-fresh-binders-err.smt2
(error "Fatal error in option parsing: expert option fresh-binders cannot be set in safe mode.")
```

eikon's warning omits the option ("... present in the current context. Use
-q to avoid this warning.").

The SyGuS solver warns when the verification of a candidate solution
gives up, and the warning suggests `--full-sygus-verify`, which is expert
([synth_conjecture.cpp:612-628](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/sygus/synth_conjecture.cpp#L612-L628)):

```
$ cat d.sy
(set-logic NIA)
(synth-fun f ((x Int)) Int ((I Int)) ((I Int (x (+ I I) (* I I)))))
(declare-var x Int) (declare-var y Int) (declare-var z Int)
(constraint (or (<= x 0) (<= y 0) (<= z 0) (not (= (+ (* x x x) (* y y y)) (* z z (f z))))))
(check-synth)
$ cvc5 --sygus-verify-timeout=500 d.sy
Warning: The SyGuS solver failed to verify a candidate solution, likely due to the base logic being undecidable. The option --full-sygus-verify can be used to put more effort into verifying individual candidate solutions. Use -q to silence this warning.
...
$ cvc5 --full-sygus-verify d.sy
(error "Fatal error in option parsing: expert option full-sygus-verify cannot be set in safe mode.")
```

eikon's warning omits the option ("... likely due to the base logic being
undecidable. Use -q to silence this warning.").

## `--strings-alpha-card` gives `unsat` answers that CPC proofs cannot justify

`--strings-alpha-card` is a common option, so safe mode accepts it
([strings_options.toml:165-172](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/options/strings_options.toml#L165-L172)).
It changes the alphabet from SMT-LIB's 196608 characters, and so what is
satisfiable. cvc5's own proof checker follows it: `STRING_EAGER_REDUCTION`
and `STRING_REDUCTION` conclude with the option's cardinality
([proof_checker.cpp:285-296](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/strings/proof_checker.cpp#L285-L296)).
CPC fixes the alphabet: `$mk_str_eager_reduction` bounds a code point by
`$str_alpha_card`, `eo::max_code_point` + 1
([programs/Strings.eo:114-116, 845-857](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/proofs/eo/cpc/programs/Strings.eo#L114-L857)).
So with another cardinality cvc5 answers `unsat`, accepts its own proof with
`--check-proofs`, and prints a proof that a CPC checker rejects:

```
; regress0/strings/alpha-card-256-unsat.smt2
(set-logic QF_SLIA)
(declare-fun x () String)
(assert (= (str.len x) 1))
(assert (>= (str.to_code x) 256))
(check-sat)
```

`cvc5 --strings-alpha-card=256 --check-proofs` prints `unsat`. Under
SMT-LIB's semantics the input is satisfiable (the character with code point
256). The proof printed by `--dump-proofs` concludes
`(and (>= t 0) (< t 256))` with `string_eager_reduction`, and pathos at
eikon's pin answers `incorrect`: the rule concludes `(< t 196608)`. A
cardinality above the default (`regress0/strings/alpha-card-large.smt2`,
`--strings-alpha-card=1114112`) is rejected the same way.

Why it is wrong: safe mode is meant to give answers that a checked proof
backs, and here an answer that holds only under an option's non-standard
semantics passes cvc5's own check. Suggested change: in safe mode, refuse a
value of `--strings-alpha-card` other than the default (making the option
expert would do it), or make the reductions with another cardinality
trusted steps, so that `--check-proofs` does not report them as checked.

What eikon does: it refuses the option, from the command line and from
`set-option`, as safe mode refuses a regular option that does not support
proofs (`cannot set option strings-alpha-card in safe mode, as this option
does not support proofs`). The option is regular in eikon, with
`no_support = ["proofs"]` (cvc5 allows `no_support` only on regular
options, and `--strings-alpha-card` is common), so another way to make the
suggested change is that. eikon keeps the code that reads the option's
value, as it may support the option again.

## Kinds that nothing builds

Three kinds are declared and handled in places, but nothing constructs them:

- `ARRAY_LAMBDA`
  ([arrays/kinds.toml:63-73](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arrays/kinds.toml#L63-L73)).
  Its comment says it is "used internally for substitutions in models (e.g.
  the Boolean terms converter)", and that converter is gone. Only its type
  rule
  ([theory_arrays_type_rules.cpp:230](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arrays/theory_arrays_type_rules.cpp#L230))
  and the Alethe node converter mention it.
- `BITVECTOR_ACKERMANNIZE_UDIV` and `BITVECTOR_ACKERMANNIZE_UREM`
  ([bv/kinds.toml:381-393](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/bv/kinds.toml#L381-L393)).
  `TheoryBV` registers them as semi-evaluated
  ([theory_bv.cpp:86-87](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/bv/theory_bv.cpp#L86-L87)),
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
([theory_quantifiers_type_rules.cpp:181-197](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/theory_quantifiers_type_rules.cpp#L181-L197)).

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
([node.h:1333-1352](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/expr/node.h#L1333-L1352)).
Every type rule checks `if (errOut)` before it writes, but for one:
`BitVectorConstantSymbolicTypeRule::computeType`, the rule of
`CONST_BITVECTOR_SYMBOLIC` (`@bv`), writes `(*errOut) << "expecting integer
argument to symbolic bitvector constant"` without the check
([theory_bv_type_rules.cpp:126-138](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/bv/theory_bv_type_rules.cpp#L126-L138)).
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
([rewrite_db_term_process.cpp:80-89](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/rewriter/rewrite_db_term_process.cpp#L80-L89)).
eikon makes the suggested change: it returns the null type.

**Suggested change:** wrap the write in `if (errOut)`, as the other rules
do.

## The tester's type rule does not check its operator

The type rules of `APPLY_CONSTRUCTOR` and `APPLY_SELECTOR` first check that
their operator is a constructor or a selector ("expected constructor to
apply", "expected selector to apply";
[theory_datatypes_type_rules.cpp:53-61](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/datatypes/theory_datatypes_type_rules.cpp#L53-L61),
[158-165](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/datatypes/theory_datatypes_type_rules.cpp#L158-L165)).
The rule of `APPLY_TESTER` does not: when it checks, it takes the first
child of its operator's type as the datatype tested
(`TypeNode t = testType[0];`,
[theory_datatypes_type_rules.cpp:239-289](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/datatypes/theory_datatypes_type_rules.cpp#L239-L289)).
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
([dtype.cpp:100-112](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/expr/dtype.cpp#L100-L112)):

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
([cardinality.cpp:28-29](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/util/cardinality.cpp#L28-L29)),
of which `isLargeFinite()` is true. Its `operator<<` prints a finite
cardinality through `getFiniteCardinality()`
([cardinality.cpp:334-350](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/util/cardinality.cpp#L334-L350)),
which asserts that it is not large
([cardinality.cpp:54-60](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/util/cardinality.cpp#L54-L60)).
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
([theory_sets_type_enumerator.cpp:68-108](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/sets/theory_sets_type_enumerator.cpp#L68-L108)).
Its copy constructor copies every member but `d_elementsSoFar`
([theory_sets_type_enumerator.cpp:32-40](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/sets/theory_sets_type_enumerator.cpp#L32-L40)),
so a copy made after the first element is drawn never reaches a power of 2
again (until the index wraps around): it returns the empty set forever and
never finishes. A `TypeEnumerator` copies the enumerator it wraps through
`clone()`, which calls this constructor
([type_enumerator.h:97-100, 122](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/type_enumerator.h#L97-L122)):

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
([term_enumeration.cpp:28-49](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/term_enumeration.cpp#L28-L49));
`TypeEnumerator` has no move constructor, so when the vector grows, it copies
every enumerator it holds, and a set enumerator that has been incremented
loses its elements. A lost element shows only for an index above 0 (index 0
is the first value, which `d_enum_terms` keeps). The callers that ask for
one are `SygusSampler::getRandomValue`, which falls back on the term
enumeration for every type other than Booleans, bit-vectors, floating-point
numbers, strings, integers and reals, at an index drawn at random
([sygus_sampler.cpp:609-621](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/sygus_sampler.cpp#L609-L621)),
and the conjecture generator (`--conjecture-gen`, expert;
[conjecture_generator.cpp:1463-1543](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/conjecture_generator.cpp#L1463-L1543)).
Safe mode reaches the sampler through SyGuS solution reconstruction
([rcons_type_info.cpp:45-47](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/sygus/rcons_type_info.cpp#L45-L47);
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
([type_enumerator.h:132-169](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/type_enumerator.h#L132-L169)),
and `TypeEnumerator::operator*` checks the converse
([type_enumerator.h:170-192](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/type_enumerator.h#L170-L192)).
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
  ([arrays/type_enumerator.cpp:107-119](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arrays/type_enumerator.cpp#L107-L119)),
  so with the check the constituent's value is made there, also after the
  last increment, when nobody asks for it.
- So a build with assertions numbers nodes differently depending on the
  compiler: with gcc it creates nodes that a production build, or a build
  with assertions and clang, does not. Node ids decide the order of children
  in many rewrites (of an equality in UF, for example,
  [theory_uf_rewriter.cpp:65](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/uf/theory_uf_rewriter.cpp#L65)),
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
([language.cpp:19-30](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/options/language.cpp#L19-L30)).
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
([language.cpp:34-61](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/options/language.cpp#L34-L61)); every
other language prints as a name it reads (`LANG_AUTO`, `LANG_SMTLIB_V2_6`,
`LANG_SYGUS_V2`). eikon makes the suggested change.

**Suggested change:** add `case Language::LANG_AST: out << "LANG_AST";
break;`, which `toLanguage` reads.

## The output language `smt2-tptp` aborts at its first output

`toLanguage` reads `smt2-tptp` as `LANG_SMTLIB_V2_6_TPTP`
([language.cpp:42-45](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/options/language.cpp#L42-L45)), and
`--lang help` lists it as an output language
([options_handler.cpp:130](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/options/options_handler.cpp#L130)),
but `Printer::makePrinter` has no printer for it
([printer.cpp:36-51](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/printer/printer.cpp#L36-L51)). So with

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
language ([options_handler.cpp:152](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/options/options_handler.cpp#L152)),
and the two options of TPTP models, `--tptp-models` and
`--tptp-model-verification`
([main_options.toml:132-146](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/options/main_options.toml#L132-L146)),
are read nowhere in `src/` (both are expert, so safe mode refuses them).
No regression uses `smt2-tptp` or these options. eikon makes the suggested
change: `smt2-tptp` is an unknown language, and the two options are not
there.

**Suggested change:** remove `LANG_SMTLIB_V2_6_TPTP` (from `Language`,
`operator<<`, `toLanguage`, `isLangSmt2` and `setInputLanguage`), its line in
the help of `--lang`, and the options `tptpModels` and
`tptpModelVerification`.

## `DidYouMean::getMatch` reads an empty vector

`getMatch` scores each word it has, sorts the scores and reads the best one
as `scores.begin()->first`
([didyoumean.cpp:132-133](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/util/didyoumean.cpp#L132-L133)).
With no words there are no scores, and that dereferences the begin of an
empty vector. Compiled from cvc5's `src/util/didyoumean.cpp`,

```c++
cvc5::internal::DidYouMean d;
d.getMatch("x");
```

dies with a segmentation fault (exit code 139). Neither caller reaches it:
the options handler passes the trace tags
([options_handler.cpp:56-64](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/options/options_handler.cpp#L56-L64))
and the driver the option names
([main/options_template.cpp:172-183](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/main/options_template.cpp#L172-L183)),
neither of them empty. eikon makes the suggested change.

**Suggested change:** return no match when there are no scores, before
`scores.begin()` is read.

## `SygusUnif::constructBestConditional` checks its index one too high

`constructBestConditional` picks one of the conditions `conds` at random:

```c++
double r = Random::getRandom().pick<double>(0.0, 1.0);
unsigned cindex = r * conds.size();
if (cindex > conds.size())
{
  cindex = conds.size() - 1;
}
return conds[cindex];
```

([sygus_unif.cpp:85-96](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/sygus/sygus_unif.cpp#L85-L96)).
`pick<double>` promises a number in [0, 1)
([random.h:94-104](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/util/random.h#L94-L104)), so `cindex` is below
`conds.size()` and the check never holds. The one value it could be meant
for is `r` = 1.0, where `cindex` is `conds.size()`, which it lets through,
and `conds[cindex]` reads past the end.

libc++, the library of the reference build, does return 1.0: its
`generate_canonical` divides one draw of the 64-bit engine, rounded to a
`double`, by 2^64, so the largest 2^10 draws give 1.0 (the standard's issue
LWG 2524). Given a generator with `mt19937_64`'s range that returns
`max() - 1000`, `std::uniform_real_distribution<double>(0.0, 1.0)`, which is
what `pick<double>(0.0, 1.0)` calls, returns 1, and `r * 3` is 3. Such a
draw comes about once in 2^54, so no input shows it on the binary. Sygus
problems by examples reach this function by default (`--sygus-pbe` is on, and
`SygusUnifIo` falls back to it when it does not use information gain,
[sygus_unif_io.cpp:1565-1571](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/sygus/sygus_unif_io.cpp#L1565-L1571)).

**Suggested change:** `if (cindex >= conds.size())`. eikon makes this
change
([src/theory/quantifiers/sygus/sygus_unif.rs](../src/theory/quantifiers/sygus/sygus_unif.rs)).

## find-synth :rewrite_unsound skips the terms that rewriting makes redundant

`find-synth :rewrite_unsound` enumerates the terms of a grammar and tests
each against its rewritten form on sample points, to find unsound rewrites.
For it, `SynthFinder` makes a callback, `SygusEnumeratorCallbackNoSym`,
that keeps the enumerator from dropping a term whose rewritten form it has
already seen: such a term is where an unsound rewrite would hide. But
`SynthFinder::initialize` makes the enumerator with `d_ecb.get()` first
([synth_finder.cpp:54](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/sygus/synth_finder.cpp#L54)),
and only then calls `initializeInternal`, which makes the callback
([synth_finder.cpp:57](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/sygus/synth_finder.cpp#L57),
[synth_finder.cpp:134-140](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/sygus/synth_finder.cpp#L134-L140)).
`FindSynthSolver::findSynth` makes a new `SynthFinder` for each call
([find_synth_solver.cpp:37-41](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/find_synth_solver.cpp#L37-L41)), so
`d_ecb` is always null when the enumerator is made. The enumerator then
makes its default callback, which drops every term whose extended rewrite
it has seen
([sygus_enumerator.cpp:56-62](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/sygus/sygus_enumerator.cpp#L56-L62)),
and `SygusEnumeratorCallbackNoSym` is never used.

The safe build shows it. With

```smt2
(set-logic BV)
(declare-const s (_ BitVec 4))
(find-synth :rewrite_unsound ((Start (_ BitVec 4))) ((Start (_ BitVec 4) (s #x0 (bvlshr Start Start)))))
```

`cvc5 -v --tlimit=2000` prints no warning from the rewrite verifier (the
evaluator does not evaluate `bvlshr`, so a term that rewrites differently
is reported at verbosity 1 as evaluating to "different (non-constant)
values"). `--sygus-rewriter=none`, which leaves the enumerator with no
callback at all and so keeps the terms as the intended callback does, makes
it print 650 such warnings, the first

```
Warning: (bvlshr s #b0000) and s evaluate to different (non-constant) values on point:
  s -> #b0101
```

`(bvlshr s #b0000)` rewrites to `s`, which the enumerator has already
produced, so by default the verifier never sees it.

Why it is wrong: `:rewrite_unsound` exists to find unsound rewrites. It
tests a term only when the term's rewritten form is new, which skips the
terms that an unsound rewrite would map onto an earlier term.

**Suggested change:** in `SynthFinder::initialize`, make `d_ecb` (the lines
of `initializeInternal` that do, moved) before the enumerator, which must
still come before `initializeInternal` as it computes the expanded
definition forms that the sampler uses. eikon makes this change
([src/theory/quantifiers/sygus/synth_finder.rs](../src/theory/quantifiers/sygus/synth_finder.rs)).
On the input above it prints the warnings that cvc5 prints with
`--sygus-rewriter=none`. No regression that safe mode admits reaches the
verifier: those of regress1/rr-verify require unrestricted mode, and safe
mode refuses regress3/regex-rrv.sy's expert `--sygus-samples`.

## `SygusSampler::PtTrie::add` accepts duplicate sample points

`SygusSampler::initialize` draws sample points until it has `nsamples` of
them, and drops a point that `d_samples_trie.add` says it has seen,
stopping after `nsamples * 10` such drops
([sygus_sampler.cpp:224-247](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/sygus_sampler.cpp#L224-L247)).
`add` walks the point down the trie, making nodes as it goes, and answers
whether the node it ends at has no children
([sygus_sampler.cpp:254-263](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/sygus_sampler.cpp#L254-L263)).
Every point of a sampler has one entry per variable, so the node a point
ends at is a leaf, whether the walk made it or found it: `add` answers true
for every point, a seen one included, and the check for duplicates, with
its cut-off, never acts. No output shows it; with only Boolean variables,
the 1000 points of `--sygus-samples`' default hold at most 2^n distinct
ones, and each is evaluated again for every term.

Why it is wrong: the trie is there to keep the points distinct, as its
comment says ("returns true if pt is not a duplicate",
[sygus_sampler.h:174-183](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/sygus_sampler.h#L174-L183)).

**Suggested change:** have `add` mark the end of a point (a flag in the
node, set at the end of the walk) and answer whether it was not yet set,
and clear the trie in `initializeSamples` along with `d_samples`, as
`initialize` and `initializeSygus` both call it. This draws a new point
for each duplicate, which can move later random draws, and with them the
candidate rewrites that `find-synth :rewrite` reports.

What eikon does: the suggested change
([src/theory/quantifiers/sygus_sampler.rs](../src/theory/quantifiers/sygus_sampler.rs)).
No output on cvc5's regressions changes: eikon's output stays the same as
cvc5's on regress0/1/2's sygus directories, the find-synth and
abduction/interpolation regressions, and regress1/rr-verify. A
`find-synth :rewrite` over two Boolean variables, `and`, `or` and `not`
also prints the same with and without the change.

## Redundant grammar constructors are compared unrewritten unless their operator is a plain lambda

With `--sygus-min-grammar` (on by default), grammar normalization drops a
constructor that `SygusRedundantCons` finds redundant
([sygus_grammar_norm.cpp:280-288](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/sygus/sygus_grammar_norm.cpp#L280-L288)).
`SygusRedundantCons::initialize` compares the generic term of each
constructor with those before it. When the operator is a lambda whose body
applies one operator to its variables in order, it compares the extended
rewrite of each argument permutation
([sygus_grammar_red.cpp:56-86](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/sygus/sygus_grammar_red.cpp#L56-L86),
[sygus_grammar_red.cpp:146-149](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/sygus/sygus_grammar_red.cpp#L146-L149));
otherwise it compares the generic term itself, not rewritten
([sygus_grammar_red.cpp:87-114](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/sygus/sygus_grammar_red.cpp#L87-L114)),
under the comment "call the extended rewriter" and a trace that says the
two "both rewrite to" the term. So a constructor with a constant or
variable in it is never found equal to another after rewriting. On

```
(set-logic LIA)
(synth-fun f ((x Int)) Bool
  ((B Bool) (I Int))
  ((B Bool ((>= I I) (<= I I) (>= I 0) (<= 0 I) (not B)))
   (I Int (x 0 1))))
(declare-var y Int)
(constraint (= (f y) (>= y 0)))
(check-synth)
```

`cvc5 -o sygus-grammar` prints the grammar of `B` as
`((>= I I) (>= I 0) (<= 0 I) (not B))`: it drops `(<= I I)`, which
rewrites as `(>= I I)` does, and keeps `(<= 0 I)`, which rewrites to
`(>= I 0)`. Likewise `(+ x 0)` stays beside `x` in
`((Start Int (x 0 1 (+ x 0) (+ Start Start) (- Start Start))))`.

Why it is wrong: the constructors left in are redundant by the class's own
definition ("another constructor can be used to construct values for this
constructor", [sygus_grammar_red.h:59-77](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/sygus/sygus_grammar_red.h#L59-L77)),
and the enumerator spends its effort on them. The answers stay right.

**Suggested change:** in the `else` branch, push `extendedRewrite(g)`.
This changes the grammars of such inputs, and with them the order of
enumeration, and so possibly the solutions that SyGuS finds.

What eikon does: the suggested change
([src/theory/quantifiers/sygus/sygus_grammar_red.rs](../src/theory/quantifiers/sygus/sygus_grammar_red.rs)).
On the input above, `-o sygus-grammar` prints the grammar of `B` as
`((>= I I) (>= I 0) (not B))`, and the second grammar loses `(+ x 0)`. The
solutions are cvc5's. No output on cvc5's regressions changes: eikon's
output stays the same as cvc5's on regress0/1/2's sygus directories, the
find-synth and abduction/interpolation regressions, and
regress1/rr-verify.

## `mkPurifySkolem` splits a symbolic expression

`mkPurifySkolem(t)` makes its skolem with `mkSkolemFunction(SkolemId::PURIFY,
{t})`
([skolem_manager.cpp:42-49](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/expr/skolem_manager.cpp#L42-L49)), which means
the overload with a vector of cache values. But the braces pick the overload
with one cache value, `mkSkolemFunction(SkolemId id, Node cacheVal)`
([skolem_manager.h:128-135](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/expr/skolem_manager.h#L128-L135)): initializing a
`Node` from `{t}` is an exact match, and a `std::vector<Node>` needs a
conversion. That overload splits an `SEXPR` into its children
([skolem_manager.cpp:51-66](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/expr/skolem_manager.cpp#L51-L66)), so a
purification skolem of an `SEXPR` is made from the children, and
`getTypeFor` gives it the type of the first child
([skolem_manager.cpp:364-374](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/expr/skolem_manager.cpp#L364-L374)). cvc5's
own `NodeManager` and `SkolemManager`, linked from the safe build (the driver
of eikon's `scripts/compare-nodes`), show it, with a dummy skolem `x` of sort
`Int` and `y` of sort `Bool`:

```
mkPurifySkolem(x)                 @purify_3
mkPurifySkolem((SEXPR x))         @purify_3, the same skolem
mkPurifySkolem((SEXPR y x))       @purify_4, of type Bool
```

The purification of `(SEXPR x)` is that of `x`, and that of `(SEXPR y x)` is
not of the type of the term it purifies, which the assertion of
`mkSkolemFunctionTyped` requires (`Assert(cacheVal.getType() == tn)`,
[skolem_manager.cpp:128-136](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/expr/skolem_manager.cpp#L128-L136)): a build with
assertions stops there. The purification of an empty `SEXPR` reads the first
of no cache values. No input we know of purifies an `SEXPR`, so the solver's
answers do not show this.

**Suggested change:** `skm->mkSkolemFunction(SkolemId::PURIFY,
std::vector<Node>{t})`. eikon makes it: its `mkPurifySkolem` passes the term
as the one cache value, so the three skolems above are distinct, and the
last is of the type of a symbolic expression.

## A shared selector of a tuple prints as that of its first component

The SMT-LIB printer writes a selection from a tuple as `(_ tuple.select i)`,
with `i` = `DType::indexOf(op)`
([smt2_printer.cpp:961-976](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/printer/smt2/smt2_printer.cpp#L961-L976)),
the index that the selector's `DTypeIndexAttr` records. A shared selector,
which `DTypeConstructor::getSharedSelector` makes
([dtype_cons.cpp:274-282](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/expr/dtype_cons.cpp#L274-L282)), has no such
attribute: it is a skolem, shared by the arguments of the same type, and
numbered among them. So `indexOf` fails its assertion
([dtype.cpp:124-132](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/expr/dtype.cpp#L124-L132)) in a build with
assertions, and returns the attribute's default, 0, in the safe build. With
cvc5's own `NodeManager`, linked from the safe build (the driver of eikon's
`scripts/compare-nodes`), and `t` of sort `(Tuple Int Bool)`, the
selections of the second component through its shared selector, of the
first through its own, and of the second through its own print as:

```
((_ tuple.select 0) t)        of type Bool
((_ tuple.select 0) t)        of type Int
((_ tuple.select 1) t)        of type Bool
```

The first is the second component, but reads back as the first. Shared
selectors are an expert option (`--dt-share-sel`), which SyGuS turns on
([set_defaults.cpp:918-924](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/set_defaults.cpp#L918-L924)); we have
not found an input whose output prints one of a tuple.

**Suggested change:** print the index that the tuple's constructor gives the
selector, `dt[0].getSelectorIndexInternal(op)`
([dtype_cons.cpp:284-307](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/expr/dtype_cons.cpp#L284-L307)), which knows
shared selectors as well. eikon makes it. The datatype-rewriter comparison
now compiles the reference printer with this correction in a temporary file,
so that shared tuple selectors, including those nested in rewrite results,
can be compared by their text as well as their node ids.

## A binder at the depth limit is printed in full

`--expr-depth=N` limits how deep the printers go: a term at the limit prints
its operator and `(...)` for its arguments. The SMT-LIB printer's loop asks
`toStreamBase` to print each term before it looks at the depth
([smt2_printer.cpp:1122-1135](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/printer/smt2/smt2_printer.cpp#L1122-L1135)),
and `toStreamBase` prints a quantifier, `lambda` or `witness` whole, its body
at `newDepth = toDepth < 0 ? toDepth : toDepth - 1`
([smt2_printer.cpp:810-900](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/printer/smt2/smt2_printer.cpp#L810-L900)). At
the limit, `toDepth` is 0 and `newDepth` is -1, which means no limit. So a
binder at the limit is printed in full, and without lets when `--dag-thresh`
is 0, as a tree, however large. With `--produce-assertions` and

```
(set-logic ALL)
(declare-fun x () Int)
(assert (not (forall ((y Int)) (> (+ y (+ y (+ y (+ y 1)))) x))))
(assert (not (> (+ x (+ x (+ x (+ x 1)))) 0)))
(get-assertions)
```

the safe build with `--expr-depth=1` prints

```
(
(not (forall ((y Int)) (> (+ y (+ y (+ y (+ y 1)))) x)))
(not (> (...)))
)
```

and with `--expr-depth=2`, `(not (forall ((y Int)) (> (...))))`: one more
level allowed prints less. eikon's `scripts/compare-nodes` found it when
printing a `witness` at depth 0 took both cvc5's `NodeManager` and eikon's
more than 2 GB. (`newDepth` is also a `size_t` holding a negative depth, which
works only because it is converted back to `int`.) The parameterized case of
the same function guards its decrement with `toDepth != 0`
([smt2_printer.cpp:1058-1069](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/printer/smt2/smt2_printer.cpp#L1058-L1069));
the others (a constant array's value, a type ascription's argument, the
variables of a bound variable list, the constructor of a tester and the
selector of an updater) print a constant or a leaf, which is small.

**Suggested change:** at the start of the binder case, if `toDepth == 0`,
print `(forall (...))` (with the binder's name) and return, as any other term
at the limit prints; and declare `newDepth` an `int`. eikon does the first.

The help of the option also says `print exprs to depth N (0 == default, -1 ==
no limit)`
([printer_options.toml:17-22](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/options/printer_options.toml#L17-L22)): the
default is -1, and 0 elides every argument (`(not (...))` for both assertions
above).

## `declare-heap` gets past safe mode

Safe mode turns separation logic off: the option `sep`, which is expert, is
false, so `TheorySep` registers no rewriter
([theory_sep.cpp:95-100](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/sep/theory_sep.cpp#L95-L100)) and the
`IllegalChecker` refuses assertions with separation-logic terms
([illegal_checker.cpp:146-149](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/illegal_checker.cpp#L146-L149)). But
`declare-heap` checks only that the logic has the theory of separation logic,
which `ALL` has
([cvc5.cpp:7918-7933](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/api/cpp/cvc5.cpp#L7918-L7933),
[solver_engine.cpp:1669-1682](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/solver_engine.cpp#L1669-L1682)), not
the option. So the safe build accepts it:

```
(set-logic ALL)
(declare-heap (Int Int))
(declare-const x Int)
(assert (> x 0))
(check-sat)
```

prints `sat`. With `(set-option :produce-models true)` first, the same input
prints

```
(error "Logic restricted in safe mode. The theory THEORY_SEP is disabled in this configuration, but got a constraint in that theory.")
```

at `check-sat`: the heap declared makes a constraint of the theory, which
the rewriter that stands in for the disabled theory refuses
([theory_rewriter.cpp:136-141](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/theory_rewriter.cpp#L136-L141)).
Whether the command is an error thus depends on another option, and the
error comes at `check-sat`, not at the command.

**Suggested change:** in `Solver::declareSepHeap`, or in
`SolverEngine::declareSepHeap`, refuse the command when `options().sep.sep`
is false, with the safe-mode message the `IllegalChecker` gives for
separation-logic terms. eikon has no separation logic and rejects
`declare-heap`: it is not a command of eikon's parser, so it is an
unexpected symbol, and its printer has no `toStreamCmdDeclareHeap`.

`DeclareHeapCommand::invoke` also never sets the command's status
([commands.cpp:1349-1353](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/parser/commands.cpp#L1349-L1353)), so with
`(set-option :print-success true)` the safe build prints nothing for
`declare-heap` where every other command prints `success`. Setting
`CommandSuccess::instance()` after `declareSepHeap`, as the other commands
do, would fix it, though refusing the command fixes both.

## The AST printer prints `cvc5::Command` in command names

The AST printer writes `Emptycvc5::Command(`, `Echocvc5::Command(` and
`DatatypeDeclarationcvc5::Command([`
([ast_printer.cpp:195-205](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/printer/ast/ast_printer.cpp#L195-L205),
[375-383](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/printer/ast/ast_printer.cpp#L375-L383)), where every other
command prints as its name (`Assert(`, `CheckSat()`, `DeclareType(`): the
text looks like the result of a search and replace of `Command` by
`cvc5::Command`. With `-o raw-benchmark`,

```
(set-option :output-language ast)
(set-logic ALL)
(declare-datatype L ((nil) (cons (hd Int) (tl L))))
(echo "hi")
```

prints

```
(set-option :output-language ast)
SetBenchmarkLogic(ALL)

DatatypeDeclarationcvc5::Command([var_370;
])

Echocvc5::Command(hi)

"hi"
```

**Suggested change:** `EmptyCommand(`, `EchoCommand(` and
`DatatypeDeclarationCommand([`. eikon prints these.

## A verbosity of 2^31 turns warnings off

`--verbosity` is an `int64_t`
([base_options.toml:47-54](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/options/base_options.toml#L47-L54)), but
its predicate `setVerbosity` takes an `int`
([options_handler.h:81](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/options/options_handler.h#L81),
[options_handler.cpp:163-182](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/options/options_handler.cpp#L163-L182)),
so the value is narrowed before `value < 0` decides whether warnings go to
`std::cerr` or to `null_os`. A verbosity from 2^31 to 2^32 - 1 is negative
as an `int`, and turns the warnings off while it raises the verbosity. On
an input without `set-logic`:

```smt2
(declare-fun x () Int)
(assert (> x 0))
(check-sat)
```

`--verbosity=2147483647` prints the warning "No set-logic command was given
before this point." with the verbose output, `--verbosity=2147483648` and
`--verbosity=4294967295` print the verbose output without it, and
`--verbosity=4294967296` prints it again.

**Suggested change:** declare `setVerbosity`'s `value` as `int64_t`, the
option's type. eikon makes this change
([src/options/options_handler.rs](../src/options/options_handler.rs)).

## A large `--tlimit` terminates cvc5 on macOS

The driver installs the time limit with `setitimer`
([time_limit.cpp:76-110](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/main/time_limit.cpp#L76-L110)), and throws an
`internal::Exception` when `setitimer` fails. macOS refuses a timer longer
than 10^8 seconds (`EINVAL`), so a `--tlimit` above 10^11 milliseconds makes
it throw. `install_time_limit` is called from `runCvc5`
([driver_unified.cpp:94](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/main/driver_unified.cpp#L94)), and `main`
catches only the API's exceptions and `OptionException`
([main.cpp:31-88](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/main/main.cpp#L31-L88)), so the exception
reaches `std::terminate`. On macOS, `cvc5 --tlimit=1000000000000` on any
input prints

```
cvc5 was terminated by the C++ runtime.
Perhaps an exception was thrown during stack unwinding.
```

while `--tlimit=100000000000` runs normally.

Two input files reach `std::terminate` the same way: `runCvc5` throws an
`internal::Exception` for them
([driver_unified.cpp:102-106](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/main/driver_unified.cpp#L102-L106)).
`cvc5 a.smt2 b.smt2` prints

```
cvc5 was terminated by the C++ runtime.
Perhaps an exception was thrown during stack unwinding.
libc++abi: terminating due to uncaught exception of type cvc5::internal::Exception: Too many input files specified.
```

and aborts (exit status 134).

**Suggested change:** treat a limit longer than the timer accepts as no
limit (or cap it), and catch `internal::Exception` in `main` with the
others. eikon makes the second change: `main` prints such an exception as
it prints a `CVC5ApiException`, `(error "Too many input files
specified.")`, and exits with 1. The first does not arise in eikon, whose
time limit is a thread that waits on a channel, and a wait too long for
the clock never ends (src/main/time_limit.rs).

## The interactive shell drops a last line without a line break

With `--interactive` and its input from a file or a pipe, the shell drops
the last line of the input when it does not end with a line break. When the
read of a line meets the end of the input with something read, the shell
prints a line break, empties what it has read, clears the end-of-file flag
and starts over
([interactive_shell.cpp:257-279](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/main/interactive_shell.cpp#L257-L279)),
and the next read finds the end again and stops. On a terminal this makes
Ctrl-D after a partial line cancel it and prompt again, which may be meant;
from a file or a pipe nothing more comes, and the command is lost:

```
$ printf '(set-logic QF_UF)\n(check-sat)' | cvc5 --interactive

$ printf '(set-logic QF_UF)\n(check-sat)' | cvc5
sat
```

The first prints an empty line and exits with 0; the second, without
`--interactive`, answers. `--interactive` with a pipe is what the driver's
comment recommends to avoid memory issues with tokens that span lines
([driver_unified.cpp:183-185](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/main/driver_unified.cpp#L183-L185)).

**Suggested change:** when the shell is not interactive (`d_isInteractive`
is false, as it is when the input is not a terminal), leave the input loop
with what was read, so that it is parsed, without printing the line break;
the next call finds the end of the input and returns false. eikon does this
(src/main/interactive_shell.rs), and keeps cvc5's behaviour on a terminal.

## A bit-blasting error suggests a SAT solver that cvc5 does not have

`checkBvSatSolver` refuses lazy bit-blasting with a SAT solver that does not
support it, and suggests another:

```c++
ss << m << " does not support lazy bit-blasting." << std::endl
   << "Try --bv-sat-solver=minisat";
```

([options_handler.cpp:303-319](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/options/options_handler.cpp#L303-L319)).
`minisat` is not a mode of `--bv-sat-solver`, whose modes are
`cryptominisat`, `cadical` and `kissat`
([bv_options.toml:4-18](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/options/bv_options.toml#L4-L18)):
`cvc5 --bv-sat-solver=minisat` answers "unknown option for
--bv-sat-solver: `minisat'". Its condition also lists all three modes, so
it holds for every mode. The safe build cannot reach the message: the check
applies to bit-vector solvers other than `bitblast`, and safe mode refuses
`--bv-solver` ("cannot set option bv-solver in safe mode, as this option
does not support proofs").

**Suggested change:** drop the suggestion, or name a mode that supports
lazy bit-blasting if there is one, and drop the condition on the mode.
eikon leaves the check out, as safe mode never reaches it.

## The evaluator asserts equality of different equivalent rewrite results

With a rewriter, `Evaluator::eval` asserts that a constant result is the
same node as rewriting after substitution
([evaluator.cpp:188-191](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/evaluator.cpp#L188-L191)).
Those methods can return different equivalent forms. On this input the safe
binary's `simplify` prints `(or p (not p))`:

```smt2
(set-logic QF_UF)
(declare-const p Bool)
(simplify (ite p true (or (not p) (not p))))
```

The same term passed to `Evaluator(&rr).eval(n, {}, {})` returns `true`.
We reproduced both with cvc5's own code in the node comparison driver.
The rewriter simplifies the outer ITE before its children, producing the
disjunction. Evaluation simplifies the repeated negation first, then
rewrites `(ite p true (not p))` to `true`. Both results are correct, but
the structural-equality assertion would fail in an assertion build. The
safe reference build disables assertions and returns normally.

**Suggested change:** compare the results only when they are both canonical
constants of the same type, or use a check that establishes semantic
equivalence rather than structural equality. eikon does the former and
otherwise keeps cvc5's results. Its unit test exercises the two forms with
and without assertions; the differential comparison retains this case.

## The pre-rewrite type assertion compares the result with itself

`Rewriter::rewriteTo` replaces `rewriteStackTop.d_node` with `newNode`
before checking that their types are comparable
([rewriter.cpp:279-285](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/rewriter.cpp#L279-L285)):

```cpp
rewriteStackTop.d_node = newNode;
Assert(newNode.getType().isComparableTo(rewriteStackTop.d_node.getType()));
```

The comparison is of a type with itself, so it cannot detect a type-changing
pre-rewriter. The final assertion can catch a changed result later, after
cache writes, but the pre-rewrite assertion cannot do its stated job. This
is an assertion-build issue; the safe reference build disables assertions
and emits no diagnostic for it.

**Suggested change:** check before assigning `d_node`, as the post-rewrite
check already does. eikon checks before assigning. Its assertion-enabled
unit test supplies a Boolean pre-rewriter returning an integer and checks
that the pre-rewrite diagnostic fires before traversal or caching.

## Polynomial normalization rejects Int monomials in Real polynomials

`PolyNorm::mkPolyNorm` removes `TO_REAL` while normalizing arithmetic terms
([arith_poly_norm.cpp:377-381](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/arith_poly_norm.cpp#L377-L381)).
An Int variable can therefore be a monomial in a Real polynomial. But
`toNode` requires the monomial's type to be comparable to the requested
type before multiplying by a non-unit coefficient
([:280](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/arith_poly_norm.cpp#L280)).
Int and Real are not comparable under `TypeNode::isComparableTo`, although
arithmetic multiplication accepts both as operands.

We compiled a program against the pinned safe build's objects that makes
an Int bound variable `i`, a Real bound variable `r`, and calls
`PolyNorm::getPolyNorm` on `(- (+ (* r r) (to_real i)))`. The input passes
`getType(true)`. The safe objects print:

```text
(- (+ (* r r) (to_real i))) : Real
(+ (* (- 1.0) i) (* (- 1.0) (* r r))) : Real
```

The result also passes `getType(true)`. Recompiling only the pinned
`arith_poly_norm.cpp` with `-DCVC5_ASSERTIONS` and linking it in place of
the safe object's implementation aborts at line 280:

```text
Check failure
 t.getType().isComparableTo(tn)
```

**Suggested change:** also permit an Int monomial when reconstructing a
Real polynomial, matching the arithmetic type rule's promotion. eikon
does so; its assertion and semantic regressions retain the mixed case.
The release-reference comparison remains exact because only the assertion
changes. This does not change safe-build normal forms or solver answers.

## Integer isolation floors a Real expression and weakens an equality

**The safe build answers `sat` for an unsatisfiable input.** With `--mbqi`,
which is a regular option:

```smt2
(set-logic ALL)
(declare-fun p (Real) Bool)
(assert (forall ((y Real) (w Int))
  (or (p y) (<= w 0)
      (= y (+ 0.5 (to_real (ite (> w 0) (to_int (- y 0.5)) w)))))))
(assert (not (p 0.0)))
(check-sat)
```

```text
sat
```

The formula is false for `y = 0` and `w = 1`: `(p 0.0)` and `(<= 1 0)` are
false, and the equality is `0 = 0.5 + (-1)`. The safe build says `unsat` if
that instance is given in place of the quantified formula. Without `--mbqi`
it says `unknown`.

`get-qe`, without options, gives a wrong answer for the same reason:

```smt2
(set-logic ALL)
(declare-const b Bool)
(declare-const i Int)
(declare-const r Real)
(declare-const s Real)
(get-qe (exists ((x Int))
  (and (> x 0) (= r (+ s (to_real (ite b (to_int (- r s)) i)))))))
```

```text
(or b (= i (to_int (+ r (* (- 1.0) s)))))
```

This is true for `b = true`, `r = 0.5` and `s = 0`, where the quantified
formula is false, as `0.5 = 0` is.

The cause is in `ArithMSum::isolate`. Asked to solve an equality for a term
of type Int, its overload that returns a literal converts a Real right side
with `TO_INTEGER`
([arith_msum.cpp:265-280](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/arith_msum.cpp#L265-L280)).
So `r = s + t` becomes `t = (to_int (- r s))`, which follows from it but is
weaker, as it also holds where `r - s` is not an integer. The function's
contract is an equivalent literal. The extended rewriter relies on that: when
an equality has an `ite` among its monomials, it solves for the `ite` and
pulls it out of the result
([extended_rewrite.cpp:332-362](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/extended_rewrite.cpp#L332-L362)).
In the examples, one branch of the `ite` is the same `to_int`, and the
equality for that branch becomes true. Model-based instantiation then asks
whether the negated formula has a model, rewrites that query to false, and
takes the quantified formula for true
([inst_strategy_mbqi.cpp:286-288](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/inst_strategy_mbqi.cpp#L286-L288)).

It takes an equality whose sides have type Real and that has an `ite` of type
Int as a monomial. The rewriter makes these, as it removes `to_real` from the
terms of a Real sum.

**Suggested change:** return 0 when constructing an equality would require
rounding a Real right side to Int. The other overload, which returns the
coefficient and the value apart, can still give the exact Real side. eikon
does this. `scripts/compare-nodes` links cvc5's side with the suggested
change, where eikon agrees; `--arith-msum` also runs the code at the pin and
expects it to floor in twelve cases, and `--extended-rewriter` evaluates the
equalities above and what they are rewritten to under the same values.

## Subsolvers check proofs in safe mode after `disableChecking`

Run the pinned safe build with `--check-proofs --sat-solver=minisat --mbqi
-v -v` on

```
(set-logic UF)
(declare-sort U 0)
(declare-fun P (U) Bool)
(declare-fun a () U)
(assert (forall ((x U)) (P x)))
(check-sat)
```

Besides `sat`, it prints

```
SetDefaults: setting check-proofs-complete to true due to safe options with check-proofs
SetDefaults: setting produce-proofs to true due to option requiring proofs
SetDefaults: setting check-proofs to true due to checkProofsComplete
SetDefaults: setting produce-proofs to true due to option requiring proofs
```

The last two lines are the subsolver of model-based instantiation, whose
options `InstStrategyMbqi` copies from the solver's and then passes through
`SetDefaults::disableChecking`
([inst_strategy_mbqi.cpp:60-62](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/inst_strategy_mbqi.cpp#L60-L62)).
`disableChecking` turns off `check-proofs`, `produce-proofs` and the other
checks, but not `check-proofs-complete`
([set_defaults.cpp:1951-1961](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/set_defaults.cpp#L1951-L1961)),
which safe mode sets in the solver whenever it checks proofs
([set_defaults.cpp:183-192](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/set_defaults.cpp#L183-L192)).
The subsolver's own `setDefaultsPre` then takes it as implying
`check-proofs`
([set_defaults.cpp:199-203](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/set_defaults.cpp#L199-L203)),
and `check-proofs` implies `produce-proofs`. So in safe mode with
`--check-proofs`, every subsolver that is meant to run without checks
(those of model-based instantiation and its enumeration, of nested
quantifier elimination, and the model and unsat-core checkers among
others: all the callers of `disableChecking`) produces proofs, checks the
proof of each `unsat` (`SolverEngine::checkSatInternal`,
[solver_engine.cpp:848-855](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/solver_engine.cpp#L848-L855)),
and fails if that proof has a trusted step. On the input above with
`--no-check-proofs`, none of the four lines is printed; with
`--check-proofs --proof-granularity=theory-rewrite`, which keeps
`check-proofs-complete` off, no `check-proofs` line is.

**Suggested change**

Have `disableChecking` also set `opts.write_proof().checkProofsComplete =
false`.

In eikon, which asks pathos for the proof of each `unsat` that a solver
checks, the copy makes each `unsat` of an MBQI subsolver go to pathos: on
regress1/quantifiers/ufdt-solve-model-built.smt2 with `--mbqi`, where cvc5
and eikon without proofs answer `unknown`, eikon with proofs (its default)
stops, as pathos's adapter cannot read the purification skolem of an
uninterpreted sort value in the subsolver's query. eikon makes the
suggested change in `SetDefaults::disableChecking`
([src/smt/set_defaults.rs](../src/smt/set_defaults.rs)), and answers
`unknown` there with proofs as without them.

## Code that nothing reaches

- The `SEQ_NTH` arm of `Evaluator::evalInternal`
  ([evaluator.cpp:726-744](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/evaluator.cpp#L726-L744)):
  it asserts that the operand is a string and reads its `EvalResult::STRING`.
  But `SeqNthTypeRule` rejects strings, even with `check` false
  ([theory_strings_type_rules.cpp:554-561](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/strings/theory_strings_type_rules.cpp#L554-L561)).
  For a sequence operand, evaluation fails earlier: `EvalResult` has no
  sequence alternative, so `doEval` becomes false and the application is
  reconstructed and returned as invalid. With the reference driver,
  `Evaluator(nullptr).eval(SEQ_NTH("A", 0), {}, {})` throws
  `TypeCheckingExceptionPrivate` ("expecting a sequence term in nth");
  on `SEQ_NTH` of an empty integer sequence it returns null. The arm cannot
  evaluate a well-typed term. eikon leaves it out; its evaluator comparison
  includes `SEQ_NTH` of a sequence, which still returns null.
- `RewriteDbProofCons::d_false`
  ([rewrite_db_proof_cons.h:392](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/rewriter/rewrite_db_proof_cons.h#L392)):
  the constructor sets it to `false`
  ([rewrite_db_proof_cons.cpp:58](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/rewriter/rewrite_db_proof_cons.cpp#L58)), and
  nothing reads it. Nor does anything read the local `currContext` of
  `getRuleConclusion`
  ([rewrite_db_proof_cons.cpp:1716](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/rewriter/rewrite_db_proof_cons.cpp#L1716)),
  which is declared and initialised only. eikon leaves both out.
- The parameter `autoSym` of `ProofNodeConverter`'s constructor
  ([proof_node_converter.h:93-98](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/proof/proof_node_converter.h#L93-L98)):
  documented as whether the CDProof objects given to the callback add
  symmetry steps, it is marked unused
  ([proof_node_converter.cpp:29](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/proof/proof_node_converter.cpp#L29)), and
  `processInternal` makes its CDProof without them whatever it says
  ([proof_node_converter.cpp:120](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/proof/proof_node_converter.cpp#L120)). Its
  one caller leaves the default, true
  ([smt/proof_post_processor.cpp:1142](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/proof_post_processor.cpp#L1142)).
  eikon keeps the parameter, unused. Also the local `tn` of
  `SubtypeElimConverterCallback::convert`
  ([subtype_elim_proof_converter.cpp:204](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/proof/subtype_elim_proof_converter.cpp#L204)),
  declared only; eikon leaves it out.
- `smt::ProofPostprocessCallback::d_wfAssumptions`
  ([proof_post_processor.h:85-86](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/proof_post_processor.h#L85-L86)),
  documented as the witness form assumptions used in the proof: only
  `initializeUpdate` touches it, to clear it
  ([proof_post_processor.cpp:56](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/proof_post_processor.cpp#L56)). And
  where `expandMacros` expands `TRUST`, it reads the step's trust id into a
  local that nothing uses
  ([proof_post_processor.cpp:192-193](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/proof_post_processor.cpp#L192-L193)).
  eikon leaves out both.
- `smt::PfManager::d_false`
  ([proof_manager.h:182](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/proof_manager.h#L182)),
  documented as the false node: the constructor sets it
  ([proof_manager.cpp:170](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/proof_manager.cpp#L170))
  and nothing reads it; `translateDifficultyMap` makes its own. eikon
  leaves it out.
- `proof::EoPrinter::d_pfType`
  ([eo_printer.h:229](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/proof/eo/eo_printer.h#L229)):
  the constructor sets it to a new sort `proofType`
  ([eo_printer.cpp:66](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/proof/eo/eo_printer.cpp#L66))
  and nothing reads it. Nor does anything read the local `key` of
  `allocateAssumePushId`
  ([eo_printer.cpp:1516](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/proof/eo/eo_printer.cpp#L1516)),
  which is only constructed. eikon leaves both out.
- `proof::EoPrintChannelOut::d_termLetPrefix`
  ([eo_print_channel.h:120](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/proof/eo/eo_print_channel.h#L120)),
  set from the constructor's `tprefix`
  ([eo_print_channel.cpp:36](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/proof/eo/eo_print_channel.cpp#L36))
  and never read, and `proof::EoPrintChannelPre::d_keep`
  ([eo_print_channel.h:159](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/proof/eo/eo_print_channel.h#L159)),
  to which `processInternal` adds each node it processes ("probably not
  necessary",
  [eo_print_channel.cpp:249](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/proof/eo/eo_print_channel.cpp#L249))
  and which nothing reads: the let binding it processes the node with
  already holds the node. eikon leaves both out; its constructor still
  takes the prefix.
- `DatatypesEnumerator::hasCycles`
  ([datatypes/type_enumerator.h:67-77](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/datatypes/type_enumerator.h#L67-L77)):
  never called; the constructor calls `hasCyclesDt` directly
  ([datatypes/type_enumerator.cpp:242](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/datatypes/type_enumerator.cpp#L242)).
- `TermEnumeration::getDomain`
  ([term_enumeration.cpp:53-71](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/term_enumeration.cpp#L53-L71)):
  never called. `d_qbi`, which only it reads, is null in every
  `TermEnumeration` cvc5 makes (the term registry's,
  [term_registry.cpp:35](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/term_registry.cpp#L35),
  and the sygus sampler's).
- `TypeEnumeratorProperties::getFixedCardinality`
  ([type_enumerator.h:80](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/type_enumerator.h#L80)):
  never called. It reads `d_fixed_card` with `operator[]`, so a call would
  also insert 0 for a type that has no entry.
- The locals `typ_enum_map` and `typ_enum` in
  `TheoryDatatypes::collectModelValues`
  ([theory_datatypes.cpp:1170-1171](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/datatypes/theory_datatypes.cpp#L1170-L1171)):
  declared, never used.
- The error branch of `register_enumerator` in the generator of
  `type_enumerator.cpp`
  ([mktheorytraits.py:111-117](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/mktheorytraits.py#L111-L117)).
  `register_kinds` adds the kind's name to `type_kinds` or `type_constants`
  just before it registers the kind's enumerator
  ([mktheorytraits.py:128-142](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/mktheorytraits.py#L128-L142)),
  for each of the six kind types that the validator accepts; it stops on any
  other type before (`found kind with invalid type: ...`,
  [theory_validator.py:194-196](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/expr/theory_validator.py#L194-L196)).
  The message, "enumerator must appear after definition", dates from when
  enumerators were declared apart from kinds, and it would print the kind's
  table as the file name: `register_kinds` passes `kind` for `filename`.

- The overloads of `Random::pick` without bounds
  ([random.h:63-70](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/util/random.h#L63-L70),
  [84-92](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/util/random.h#L84-L92)): every call of `pick` in `src/`
  gives its bounds.
- `ContextObj::makeSaveRestorePoint`
  ([context.h:500-509](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/context/context.h#L500-L509),
  [718](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/context/context.h#L718)):
  never called. Its comment points to CDOhash_map for an example, but
  CDOhash_map does not call it. Called on an object that is current, it
  would put the object and its saved copy in the same scope's list.
- `InsertHashMap::push_front` and `pop_front`
  ([cdinsert_hashmap.h:121-155](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/context/cdinsert_hashmap.h#L121-L155)):
  never called; CDInsertHashMap, the only user of InsertHashMap, pushes and
  pops at the back. The comments of cdhashmap.h and cdinsert_hashmap.h also
  point to a `CDTrailHashMap`, which cvc5 no longer has.
- The bound variable identifiers `BoundVarId::NONE`,
  `STRINGS_VALUE_FOR_LENGTH` and `QUANT_DT_EXPAND`
  ([bound_var_id.h:28](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/expr/bound_var_id.h#L28),
  [106](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/expr/bound_var_id.h#L106),
  [127](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/expr/bound_var_id.h#L127)):
  nothing makes a variable with them. `toString` has no case for `NONE`,
  which it prints as `?`.
- `Smt2Printer::toStreamWithLetify`
  ([smt2_printer.h:376-384](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/printer/smt2/smt2_printer.h#L376-L384)):
  declared, never defined or called; the SMT-LIB printer letifies in
  `toStream(out, n, toDepth, dag)`. The AST printer's method of that name is
  its own.
- `Rewriter::callRewriteEquality`
  ([rewriter.h:160](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/rewriter.h#L160)):
  declared, never defined or called. The core calls the registered theory's
  equality rewriter in `rewriteEqualityExt` instead. eikon leaves it out.
- The `--preprocess-only` branch of `PropEngine::checkSat`
  ([prop_engine.cpp:507-511](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/prop_engine.cpp#L507-L511)),
  in safe mode. `SmtDriverSingleCall::checkSatNext` answers `unknown` after
  preprocessing, before it asserts anything or calls the prop engine
  ([smt_driver.cpp:241-244](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/smt_driver.cpp#L241-L244)).
  Only `SmtDriverDeepRestarts`, under the expert `--deep-restart`, goes on
  to the prop engine
  ([smt_driver_deep_restarts.cpp:32-37](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/smt_driver_deep_restarts.cpp#L32-L37)).
  The branch prints `(incomplete REQUIRES_FULL_CHECK)` under
  `-o incomplete`, so that output differs between the two drivers: the safe
  build, with `--preprocess-only -o incomplete` on `(assert (or p q))
  (check-sat)` in QF_UF, prints only `unknown`. Either the single-call
  driver should print the reason too, or the branch can go. eikon keeps the
  branch (`PropEngine::checkSat`), as harmless.
- `theory::datatypes::utils::getEliminateKind`
  ([sygus_datatype_utils.h:82-86](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/datatypes/sygus_datatype_utils.h#L82-L86)):
  declared, never defined or called.
- `TheoryBVRewriter::UndefinedRewrite`
  ([theory_bv_rewriter.cpp:836-847](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/bv/theory_bv_rewriter.cpp#L836-L847)):
  never called or stored in the rewrite table. The default table entry is
  `IdentityRewrite`; `UndefinedRewrite` occurs there only in a comment.
  The same class declares `RewriteUdivTotal` and `RewriteUremTotal`
  ([theory_bv_rewriter.h:96-97](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/bv/theory_bv_rewriter.h#L96-L97)),
  with no definitions, callers or table entries. There is no input reaching
  any of these functions; eikon omits them when porting the BV rewriter.
- The `REGEXP_LOOP` case of `RegExpEntail::testConstStringInRegExpInternal`
  ([regexp_entail.cpp:666-740](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/strings/regexp_entail.cpp#L666-L740)):
  every caller first checks that the regular expression is constant, and
  `isConstRegExp` rejects loops
  ([regexp_entail.cpp:394-402](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/strings/regexp_entail.cpp#L394-L402)).
  Reached, the case would be wrong: it reads the bounds from `r[1]` and
  `r[2]`, but a loop has one child and keeps its bounds in its operator,
  `RegExpLoop`.
- `utils::isSimpleRegExp`
  ([theory_strings_utils.cpp:346-369](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/strings/theory_strings_utils.cpp#L346-L369)):
  never called. The comment of `RegExpEntail::regExpIncludes` still says that
  the method works on what passes this check
  ([regexp_entail.h:143-144](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/strings/regexp_entail.h#L143-L144)); it now takes
  any rewritten regular expression.
- `utils::mkPrefixExceptLen`
  ([theory_strings_utils.cpp:168-175](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/strings/theory_strings_utils.cpp#L168-L175))
  and `utils::mkSubstrChain`
  ([theory_strings_utils.cpp:233-242](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/strings/theory_strings_utils.cpp#L233-L242)):
  never called.
- The `SEQ_NTH` case of `utils::eagerReduce`
  ([theory_strings_utils.cpp:515-535](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/strings/theory_strings_utils.cpp#L515-L535)):
  it makes a lemma only if the first argument is a string, which the type rule
  of `SEQ_NTH` rejects, as in the evaluator (above).
- In `SkolemCache`, the identifiers `SK_ID_V_SPT`, `SK_ID_V_SPT_REV`,
  `SK_ID_DC_SPT`, `SK_ID_DC_SPT_REM`, `SK_ID_DEQ_X` and `SK_ID_DEQ_Y`, which no
  inference asks for, and, for every identifier, all of the switch in
  `mkTypedSkolemCached` but `SK_PURIFY`
  ([skolem_cache.cpp:83-115](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/strings/skolem_cache.cpp#L83-L115)):
  `normalizeStringSkolem` turns each one into `SK_PURIFY`. So nothing uses the
  name and the type that callers pass to `mkSkolemCached` and
  `mkTypedSkolemCached`, nor the identifier as a key of `d_skolemCache`. The
  comment on `SK_ID_V_UNIFIED_SPT` there
  ([skolem_cache.cpp:227-228](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/strings/skolem_cache.cpp#L227-L228))
  also says that it purifies prefixes of `x` and `y`, where the code rightly
  takes what follows them.
- Twelve identifiers of the string rewriter's `Rewrite`
  ([rewrites.h:27-235](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/strings/rewrites.h#L27-L235)):
  `CTN_SPLIT_ONES`, `IDOF_PULL_ENDPT`, `INDEXOF_RE_MAX_INDEX`,
  `RE_INTER_CONST_RE_CONFLICT`, `SS_GEQ_ZERO_START_ENTAILS_EMP_S`,
  `SS_NON_ZERO_LEN_ENTAILS_OOB`, `SS_START_ENTAILS_ZERO_LEN`,
  `STR_EMP_REPL_EMP_R`, `STR_EMP_SUBSTR_ELIM`, `STR_REV_CONST`,
  `SEQ_NTH_EVAL_OOB` and `UNKNOWN`. Only `toString` mentions them, and
  `print_enums.cpp` takes `UNKNOWN` as the end of the range it prints. The
  extended rewriter names three of them, but in strings of its own.
- `StringsEntail::canConstantContainConcat`
  ([strings_entail.cpp:35-81](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/strings/strings_entail.cpp#L35-L81)):
  never called.
- What `StringsEntail::checkContains` does without a full rewriter
  ([strings_entail.cpp:707-719](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/strings/strings_entail.cpp#L707-L719)),
  and the pointer to the `SequencesRewriter` that only this reads
  ([strings_entail.h:440](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/strings/strings_entail.h#L440),
  set in [sequences_rewriter.cpp:102-103](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/strings/sequences_rewriter.cpp#L102-L103)).
  The engines that call `checkContains` are the theory's and the extended
  rewriter's, which have a rewriter. The proof elaborator makes engines
  without one
  ([macro_rewrite_elaborator.cpp:1405](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/strings/macro_rewrite_elaborator.cpp#L1405)
  for example), but calls nothing on them that reaches it: `componentContains`
  asks for containment only in its extended form. This is as well, since the
  constructor leaves the pointer uninitialized
  ([strings_entail.cpp:30-33](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/strings/strings_entail.cpp#L30-L33)),
  and the test for null would read that.
- `SequencesRewriter::rewriteStringToCode`
  ([sequences_rewriter.h:393](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/strings/sequences_rewriter.h#L393)):
  declared, never defined or called; `StringsRewriter` has the one in use.
- The case of the empty string in a star in
  `SequencesRewriter::rewriteMembership`, with `Rewrite::RE_EMPTY_IN_STR_STAR`
  ([sequences_rewriter.cpp:2312-2317](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/strings/sequences_rewriter.cpp#L2312-L2317)):
  `rewriteViaStrInReEval`, tried before, decides membership of the empty
  string in anything known to be nullable, as every star is
  ([sequences_rewriter.cpp:1457-1467](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/strings/sequences_rewriter.cpp#L1457-L1467)).
- `OptionsListener`
  ([options_listener.h:22-31](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/options/options_listener.h#L22-L31)):
  nothing derives from it or holds one. Only its forward declaration in
  options_template.h
  ([:33](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/options/options_template.h#L33)) and
  two `#include`s (options_template.cpp and options_public_template.cpp)
  remain, and the comments of `Options`'s deleted copy constructor and
  assignment still give "an explicit list of Listeners to respond to" as
  their reason.
- The flag `isXor` of `ExtendedRewriter::extendedRewriteEqRes` and
  `extendedRewriteEqChain`
  ([extended_rewrite.h:164](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/extended_rewrite.h#L164), [180](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/extended_rewrite.h#L180))
  and the branches for it: every call passes or defaults to false.
- `ExtendedRewriter::solveEquality`
  ([extended_rewrite.cpp:1656-1662](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/extended_rewrite.cpp#L1656-L1662)):
  it returns null, so what its caller does with another result
  ([1679-1683](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/extended_rewrite.cpp#L1679-L1683))
  does not happen. In the same function, `r2.isConst()`
  ([1705](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/extended_rewrite.cpp#L1705))
  is never true, since `v` holds only variables.
- The kinds that `ExtendedRewriter::partialSubstitute` may recurse on, and
  `bcp_kinds`
  ([extended_rewrite.cpp:546](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/extended_rewrite.cpp#L546),
  [573](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/extended_rewrite.cpp#L573),
  [611](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/extended_rewrite.cpp#L611)):
  each map is empty, which means every kind.
- Three rewrites of the extended rewriter that an earlier step always forestalls.
  "ITE const return"
  ([extended_rewrite.cpp:412-443](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/extended_rewrite.cpp#L412-L443)):
  the Boolean rewriter, which runs before, leaves no `ite` with a constant
  branch
  ([theory_bool_rewriter.cpp:896-921](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/booleans/theory_bool_rewriter.cpp#L896-L921)).
  "Unit resolution" in an equality chain
  ([1451-1464](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/extended_rewrite.cpp#L1451-L1464)):
  it needs a child that is a single atom of another child, and such a pair is
  eliminated when the atoms are collected
  ([1307-1345](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/extended_rewrite.cpp#L1307-L1345)).
  `CTN_REPL_SELF`
  ([2070-2082](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/extended_rewrite.cpp#L2070-L2082)):
  the second argument is at least as long as the first, so that the strings
  rewriter has made the equality already, by `CTN_LEN_INEQ_NSTRICT`
  ([sequences_rewriter.cpp:3173-3178](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/strings/sequences_rewriter.cpp#L3173-L3178)).
- `TermUtil::isAntisymmetric`
  ([term_util.h:154-157](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/term_util.h#L154-L157)):
  never called. (In the same file, the comment of `mkTypeConst`
  ([206-211](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/term_util.h#L206-L211))
  has the polarity the wrong way round: the function returns the maximum if
  `pol` is true.)
- `ResourceManager::d_thisCallResourceBudget`
  ([resource_manager.h:236](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/util/resource_manager.h#L236)):
  `beginCall` computes it
  ([resource_manager.cpp:262-275](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/util/resource_manager.cpp#L262-L275)),
  but nothing reads it; `outOfResources` compares with the options. And
  `getResourceRemaining`
  ([200-205](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/util/resource_manager.cpp#L200-L205)),
  which is never called.
- `Resource::ArithNlLemmaStep`, `BitblastStep`, `NewSkolemStep` and `ParseStep`
  ([resource_manager.h:75-82](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/util/resource_manager.h#L75-L82)):
  nothing spends them, so a weight that `--rweight` gives them has no effect.
- `InQuantTermContext`
  ([term_context.h:94-110](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/expr/term_context.h#L94-L110),
  [term_context.cpp:73-84](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/expr/term_context.cpp#L73-L84)):
  nothing constructs it, in `src/` or in `test/`.
- `PolarityTermContext::getValue`
  ([term_context.h:153-157](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/expr/term_context.h#L153-L157),
  [term_context.cpp:122-125](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/expr/term_context.cpp#L122-L125)):
  the context's two users, the relevance manager and the relevant domain,
  call only `getFlags`, and nothing in `src/` or `test/` calls it.
- Of `TCtxNode`
  ([term_context_node.h:30-73](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/expr/term_context_node.h#L30-L73)),
  everything but the static `computeNodeHash`: the term conversion proof
  generator calls only that, and the constructors, `getChild`, `getNode`,
  `getContextId`, `getTermContext`, `getNodeHash` and `decomposeNodeHash`
  have no other caller than each other and `TCtxStack::getCurrentNode`.
- `TCtxStack::clear`, `size` and `getCurrentNode`
  ([term_context_stack.h:51-60](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/expr/term_context_stack.h#L51-L60),
  [term_context_stack.cpp:60-74](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/expr/term_context_stack.cpp#L60-L74)):
  the five users of the stack (the term conversion proof generator, term
  formula removal, the theory preprocessor, the relevance manager and the
  relevant domain) call only `pushInitial`, the other pushes, `pop`, `empty`
  and `getCurrent`.
- The default context of `TConvSeqProofGenerator`, none
  ([conv_seq_proof_generator.h:40-47](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/proof/conv_seq_proof_generator.h#L40-L47)),
  which its comment says makes the class context-independent. It cannot:
  the constructor gives the context to its map of converted terms
  ([conv_seq_proof_generator.cpp:26](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/proof/conv_seq_proof_generator.cpp#L26)),
  and a context-dependent object asserts that its context is not null and
  then reads it
  ([context.cpp:258-263](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/context/context.cpp#L258-L263)).
  The one user passes the user context
  ([theory_preprocessor.cpp:65-66](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/theory_preprocessor.cpp#L65-L66)).
  The default should go, or the class should keep a context of its own for
  it, as `CDProof` does.
- `RemoveTermFormulas::getTConvProofGenerator` has no callers, and
  `RemoveTermFormulas::isBooleanTermSkolem` has only a declaration. Callers
  use `Env::isBooleanTermSkolem`.
  [Getter](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/term_formula_removal.cpp#L454-L457) · [Declaration](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/term_formula_removal.h#L130-L136) · [Env method](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/env.cpp#L328-L331)
- `PreprocessProofGenerator::checkEagerPedantic` and
  `AssertionPipeline::markModelUnsound` have no callers. Consequently the
  pipeline's model-unsound flag is always false. `AssertionPipeline::d_true`
  is also unused. eikon omits these members and the pipeline flag's accessor.
  [Pedantic check](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/preprocess_proof_generator.cpp#L247-L263) · [Flag writer](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/preprocessing/assertion_pipeline.cpp#L287-L292) · [Constant field](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/preprocessing/assertion_pipeline.h#L195-L199)
- `WitnessFormGenerator` initializes `d_rewriter` and `d_pskPf` and never
  reads either field. Its rewrite calls use `EnvObj`, and it records
  `SKOLEM_INTRO` steps in `d_wintroPf`. eikon omits the two unused fields.
  [Initializers](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/witness_form.cpp#L34-L48) · [Fields](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/witness_form.h#L103-L116)
- `SatClauseSetHashFunction` and `SatClauseLessThan` have no callers.
  The comparator duplicates the lexicographic order of a vector of
  `SatLiteral`s. eikon uses vector order and omits the unused hasher.
  [Declarations](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/sat_solver_types.h#L175-L193) · [Comparator](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/sat_solver_types.cpp#L20-L23)
- `CnfStream` is constructed with `TRACK` by `PropEngine` and `INTERNAL` by
  the BV bit-blaster. Its `TRACK_AND_NOTIFY` and `TRACK_AND_NOTIFY_VAR`
  policies have no users, and nothing calls `isNotifyFormula`. The
  `ProofCnfStream::dumpDimacs` overloads have no callers and are the only
  external callers of `CnfStream::dumpDimacs`. `dumpDimacsInternal` has only
  a declaration. `d_resourceManager` is unused and `d_name` is read only by
  tracing. eikon omits these paths and members.
  [Policies](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/cnf_stream.h#L46-L54) · [Main solver](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/prop_engine.cpp#L89-L95) · [BV solver](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/bv/bv_solver_bitblast.cpp#L375-L383) · [DIMACS forwarding](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/proof_cnf_stream.cpp#L848-L859)
- `ProofNodeUpdater`'s free-assumption debugging. Only
  `smt::ProofPostprocess::setAssertions` sets `doDebug`, and its one caller
  passes false. So `d_debugFreeAssumps` is always false, and the checks of
  closed proofs in `process`, `updateProofNode` and `runFinalize` never run.
  eikon drops the flag and the checks, and `setFreeAssumptions` takes only
  the assumptions.
  [Caller](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/proof_manager.cpp#L243-L246) · [`setAssertions`](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/proof_post_processor.cpp#L1168-L1173) · [Checks](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/proof/proof_node_updater.cpp#L83-L102) · [and](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/proof/proof_node_updater.cpp#L390-L412) · [and](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/proof/proof_node_updater.cpp#L515-L523)
- `WitnessFormGenerator::getWitnessFormEqs` has no caller, so `d_eqs`, which
  only it reads, is unused. The comments of `getProofFor` and of
  `smt::ProofPostprocessCallback::addProofForWitnessForm` still promise the
  set. eikon omits both.
  [Insertion](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/witness_form.cpp#L104) · [Getter](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/witness_form.cpp#L162-L165) · [Comment](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/witness_form.h#L61-L68) · [and](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/proof_post_processor.h#L142-L150)
- In `ProofNodeUpdater::preSimplify`, the lookahead looks things up in
  `processed` and never adds to it, so its test never skips a node. The
  test `depthLimit > 0` always holds: `--proof-pre-simp-lookahead` is
  expert and stays at 2. eikon omits the map and the test.
  [Lookahead](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/proof/proof_node_updater.cpp#L314-L355)
- MiniSat's budgets and the rest of its API that cvc5 does not use. No
  caller passes `true` to `SimpSolver::eliminate`, so `remove_satisfied`,
  which SimpSolver's constructor clears, is never set again. The removal of
  satisfied original clauses in `Solver::simplify` never runs, and neither
  does the cleanup branch of `eliminate`.
  `MinisatSatSolver::solve(unsigned long&)` has no caller, and with it go the
  only calls of `setConfBudget` and `solveLimited`. Nothing calls
  `setPropBudget`, and nothing increments `resources_consumed`. `flipped` and
  `progress_estimate` are written and never read. `withinBudget(uint64_t)`
  is declared and never defined. Nothing calls `isPropagated`, `nFreeVars`,
  `Solver::properExplanation` or `setPolarity`. The `ccmin_mode == 1` branch
  of `analyze` begins with `Unreachable()`. eikon follows cvc5 and never
  removes satisfied original clauses. It still has the budget API, for
  white-box tests.
  [`remove_satisfied`](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/minisat/simp/SimpSolver.cc#L80) · [`turn_off_elim`](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/minisat/simp/SimpSolver.cc#L712-L724) · [Removal](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/minisat/core/Solver.cc#L1459) · [`solve(unsigned long&)`](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/minisat/minisat.cpp#L194-L217)
- MiniSat's own options are static objects that only
  `Minisat::parseOptions` sets, and nothing in cvc5 calls it. So
  SimpSolver's `use_asymm` and `use_rcheck` are false, and `asymm`,
  `asymmVar` and `implied` never run. The clause and subsumption limits are
  never -1, so their branches for -1 are never taken. Nothing calls
  `SimpSolver::substitute`, its `addEmptyClause`, its `addClause` overloads
  for up to three literals or its `solve` overloads for up to three
  assumptions. `merges`, `asymm_lits` and `eliminated_vars` are counted and
  never read, and `elimorder` is never read. eikon omits all of them.
  [Options](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/minisat/simp/SimpSolver.cc#L37-L44) · [`parseOptions`](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/minisat/utils/Options.cc#L26-L55) · [`asymm`](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/minisat/simp/SimpSolver.cc#L685-L691) · [`implied`](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/minisat/simp/SimpSolver.cc#L179)
- In the justification heuristic, nothing calls `JustifyInfo::revertChildIndex`
  or `JustifyCache::hasValue`, and nothing sets `DecisionStatus::INACTIVE`.
  eikon omits the two methods. It never had `INACTIVE`.
  [`revertChildIndex`](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/decision/justify_info.cpp#L36-L40) · [`hasValue`](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/decision/justify_cache.cpp#L65-L68) · [`INACTIVE`](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/decision/assertion_list.h#L35)
- `TheoryPreregistrar`'s hooks for a preregistration that follows
  relevance. `check`, `addAssertion` and `notifyActiveSkolemDefs` are empty,
  `needsActiveSkolemDefs` returns false, `notifyAsserted` always returns
  true, the private `preRegisterToTheory` is never called, and the
  constructor's `ss` and `cs` are unused. Nothing derives from the class. In
  `TheoryProxy`, `d_trackActiveSkDefs` therefore equals
  `d_dmTrackActiveSkDefs`, the inner test of it is always true, and the
  `isLemma` of `notifyAssertion` reaches only the empty `addAssertion`. The
  comments still describe the removed mode. `notifyAsserted`'s comment says
  that it returns false for Boolean variables. `d_notify` is said to notify
  on SAT context pops, but it is attached to the user context. The header
  guard is `PREREGISTER_RLV_H`, and theory_proxy.cpp mentions a
  "preregistration mode relevant", which does not exist. eikon omits the
  hooks.
  [Hooks](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/theory_preregistrar.cpp#L60-L75) · [Header](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/theory_preregistrar.h#L48-L90) · [TheoryProxy](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/theory_proxy.cpp#L230-L256)
- In `ProofCnfStream::convertAndAssert`, the default case never sees a `NOT`
  (it has its own case), so `node.negate()` is `node.notNode()` and the
  `NOT_NOT_ELIM` step under `negated && nnode != node.notNode()` is never
  added. eikon omits the branch.
  [Branch](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/proof_cnf_stream.cpp#L95-L111)
- `CnfStream::assertClause` reads its `node` only for tracing, and no caller
  reads the Boolean it returns, which the header documents as "whether the
  clause was asserted". Its callers still build `node.negate()` only to pass
  it, which creates terms in every build: for example, asserting
  `(not (or p (and q r)))` to the CNF stream creates `(not (and q r))`.
  eikon matches cvc5, so that term ids agree.
  [`assertClause`](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/cnf_stream.cpp#L51-L72) · [A caller](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/cnf_stream.cpp#L590-L598)
- MiniSat's `Solver::theoryConflict` is set by `propagate` and
  `updateLemmas` and never read. The static `Solver::TCRef_Lazy` is defined
  and never used. eikon omits both.
  [`TCRef_Lazy`](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/minisat/core/Solver.h#L68) · [`theoryConflict`](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/minisat/core/Solver.h#L519) · [Writes](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/minisat/core/Solver.cc#L1154) · [and](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/minisat/core/Solver.cc#L2137-L2139)
- `ZeroLevelLearner::d_trackSimplifications` is set to true in the
  constructor and never changed, so the six tests of it always pass the
  same way. eikon keeps the flag, so that `computeLearnedLiteralType` reads
  as cvc5's.
  [Set](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/zero_level_learner.cpp#L60) · [Tests](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/zero_level_learner.cpp#L247-L311)
- `Theory::d_decManager` is declared and never set or read. `setDecisionManager`
  hands the decision manager to the theory's inference manager, which keeps
  its own `d_decManager`. eikon leaves the member out.
  [Member](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/theory.h#L816-L817) · [`setDecisionManager`](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/theory.cpp#L110-L117)
- `OutputChannel`'s default constructor, and that of its `Statistics`, are
  declared, never defined or called. `OutputChannel::d_name` is set by both
  other constructors and never read; nothing in `src/` derives from the
  class. eikon leaves out all three.
  [Constructors](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/output_channel.h#L48-L59) · [`Statistics()`](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/output_channel.h#L171) · [`d_name`](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/output_channel.h#L179-L180) · [Set](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/output_channel.cpp#L35-L53)
- `RepSet::toStream` is never called. eikon leaves it out.
  [Declaration](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/rep_set.h#L104-L105) · [Definition](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/rep_set.cpp#L205-L229)
- UfModelTree's only user is `TheoryModel::assignFunctionDefault`, which
  calls `UfModelTree(op)`, `setValue` with `ground` defaulted to true,
  `setDefaultValue`, `simplify` and `getFunctionValue(argPrefix, r)`. Nothing
  reaches the default constructor, the constructor with an index order,
  `clear`, `update`, `isTotal`, `isEmpty` and `debugPrint` of the tree, or
  `clear`, `update` and `debugPrint` of `UfModelTreeNode` (with the free
  function `indent`). `ground` is false only from `setDefaultValue`, whose
  node is null, so `UfModelTreeNode::setValue` never calls
  `FirstOrderModel::isModelBasis`, and the comment on `setValue` about
  `ModelBasisAttribute` describes no caller. eikon leaves all of these out.
  [Header](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/uf/theory_uf_model.h#L80-L135) · [`setValue`](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/uf/theory_uf_model.cpp#L35-L63) · [`update`](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/uf/theory_uf_model.cpp#L111-L127) · [`debugPrint`](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/uf/theory_uf_model.cpp#L210-L248) · [The caller](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/theory_model.cpp#L793-L840)

- `TheoryUF::d_true` is set in the constructor and never read, and the
  private overload `TheoryUF::explain(TNode literal, Node& exp)` is never
  called; the public `explain` goes through the inference manager. eikon
  leaves both out.
  [Constructor](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/uf/theory_uf.cpp#L61) · [`explain`](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/uf/theory_uf.cpp#L410-L426)

- `SharedTermsDatabase::d_registeredEqualities` is inserted into by
  `addEqualityToPropagate` and never read, and `SharedTermsDatabase::d_pnm`
  is declared, never initialized and never read. The statistic
  `theory::shared_terms` (`d_statSharedTerms`) is registered and never
  incremented, so it is always 0. eikon leaves out the first two and keeps
  the statistic, which `--stats-all` lists.
  [Header](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/shared_terms_database.h#L45-L75) · [`addEqualityToPropagate`](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/shared_terms_database.cpp#L66-L77)

- `CombinationEngine::d_logicInfo` is set in the constructor and never
  read. eikon leaves it out.
  [Header](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/combination_engine.h#L109-L110)

- `EqEngineManagerCentral::d_theoryNotify` is initialized to null and
  filled by `initializeTheories`, but nothing reads the table. The central
  engine dispatches notifications through three lists in `CentralNotifyClass`.
  The table and both writes can go. eikon leaves them out.
  [Header](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/ee_manager_central.h#L116-L119) · [Initialization](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/ee_manager_central.cpp#L36-L41) · [Assignment](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/ee_manager_central.cpp#L153-L176)

- `TheoryEngineModule::d_name` is declared and never set or read, by the
  class or by any module derived from it. eikon leaves it out.
  [Header](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/theory_engine_module.h#L94-L95)

- `TheoryEngine::d_modelUnsoundTheory` and `d_refutationUnsoundTheory` are
  set by `setModelUnsound` and `setRefutationUnsound` and never read; only
  the flags and the `IncompleteId`s are. eikon leaves both out.
  [Header](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/theory_engine.h#L611-L622) · [Set](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/theory_engine.cpp#L1884-L1898)

- The vectors `children` and `args` in `TheoryEngine::conflict`, built when
  a conflict is explained with proofs, are never read: the proof steps
  after them give their premises and arguments inline. eikon leaves them
  out.
  [Locals](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/theory_engine.cpp#L1821-L1824)

- `TheoryEngine::getRelevantAssertions` is never called, in `src/` or
  `test/`: `checkTheoryAssertionsWithModel`, the one user of relevant
  assertions, asks the relevance manager directly. eikon leaves it out.
  [Header](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/theory_engine.h#L414-L426) · [Definition](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/theory_engine.cpp#L1438-L1448) · [The direct call](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/theory_engine.cpp#L2252-L2256)

- In the difficulty manager, `d_val` is set by the constructor, from its
  parameter `val`, and never read, and `getCurrentDifficulty` is never
  called, in `src/` or `test/`. eikon leaves out the member, the
  parameter and the method.
  [Header](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/difficulty_manager.h#L52-L55) · [Member](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/difficulty_manager.h#L89-L90) · [Set](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/difficulty_manager.cpp#L27-L37)

- `PreprocessingPassContext::printSubstitution` is declared and never
  defined or called. eikon leaves it out.
  [Header](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/preprocessing/preprocessing_pass_context.h#L124-L125)

- The vector `toProcess` in `StaticLearning::applyInternal` is declared and
  never used. eikon leaves it out.
  [Local](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/preprocessing/passes/static_learning.cpp#L36)

- The local `ctnp` in `PrintBenchmark::printDeclarationsFrom` is the sort
  converted by the printer's node converter, and is never read: the
  declaration prints the unconverted `ctn`. This changes no output today:
  the only converter given to `PrintBenchmark` is the Eunoia printer's,
  which prints CPC proofs (`get-proof`), and neither it nor Alethe's
  converts sorts (neither overrides `postConvertType`). If one did, the
  sort would be declared unconverted while the terms using it are
  converted. eikon prints `ctnp`.
  [Local](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/print_benchmark.cpp#L89-L94) · [Eunoia's caller](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/proof/eo/eo_printer.cpp#L997)

- The local `orig` in `ExpandDefs::expandDefinitions` is declared and never
  read. eikon leaves it out.
  [Local](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/expand_definitions.cpp#L43)

- `SolverEngineState::notifyFullyInited` is declared and never defined or
  called; `markFinishInit` sets the flag. eikon leaves it out.
  [Header](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/solver_engine_state.h#L55-L59)

- The private `ContextManager::pop` is never called; the manager pops with
  `popto` and through the driver. eikon leaves it out.
  [Definition](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/context_manager.cpp#L128-L132)

- In `SolverEngine`, `getStatusOfLastCommand` and `getValues` are defined
  and never called (the API's `getValue` calls `getValue` for each term);
  `getPfManager` is never called; `setSolver` sets `d_solver`, which nothing
  reads; and the private `checkInterpol` is declared and never defined (the
  interpolation solver has its own). eikon leaves them out.
  [getStatusOfLastCommand](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/solver_engine.cpp#L152-L155) ·
  [getValues](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/solver_engine.cpp#L1425-L1434) ·
  [setSolver, getPfManager](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/solver_engine.h#L916-L920) ·
  [checkInterpol](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/solver_engine.h#L970-L979) ·
  [d_solver](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/solver_engine.h#L1105)

- `TermManager` declares `mkBVFromStrHelper(const std::string& s, uint32_t
  base)` and `mkCharFromStrHelper`, and defines neither; only the overload
  of `mkBVFromStrHelper` that takes a size is defined and called. eikon
  leaves them out.
  [Declarations](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/include/cvc5/cvc5.h#L4562-L4602) ·
  [Definition](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/api/cpp/cvc5.cpp#L5505-L5530)

- `DTypeSelector` and `DatatypeSelector` declare a friend
  `DatatypeConstructorArg`, a class that cvc5 does not define. eikon leaves
  the friend out.
  [dtype_selector.h](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/expr/dtype_selector.h#L25-L34) ·
  [cvc5.h](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/include/cvc5/cvc5.h#L2189)

We checked each by searching `src/` and `include/` for its name.

**Suggested change:** delete them, and the mentions of `CDTrailHashMap`;
for `ctnp`, print it instead of `ctn` (or delete it).
eikon leaves out the evaluator's `SEQ_NTH` arm, `hasCycles`,
`getFixedCardinality`, the overloads of
`pick`, `makeSaveRestorePoint`, `push_front` and `pop_front`, the
three bound variable identifiers, `Smt2Printer::toStreamWithLetify`,
`Rewriter::callRewriteEquality`,
the `REGEXP_LOOP` case, `isSimpleRegExp`, `mkPrefixExceptLen`, `mkSubstrChain`,
the `SEQ_NTH` case of `eagerReduce`, the six identifiers and the rest of the
switch of `SkolemCache`, the twelve `Rewrite` identifiers and
`RE_EMPTY_IN_STR_STAR` with its case, `canConstantContainConcat`,
`checkContains` without a rewriter, the undefined `rewriteStringToCode`,
options_listener.h, `isXor`, `solveEquality`, `isAntisymmetric`,
`d_thisCallResourceBudget`, `getResourceRemaining`, the four resources,
`getEliminateKind`, `UndefinedRewrite`, `RewriteUdivTotal`
and `RewriteUremTotal`, `InQuantTermContext`, all of `TCtxNode` but
`computeNodeHash`, `clear`, `size` and `getCurrentNode` of `TCtxStack`,
the default context of `TConvSeqProofGenerator`, which it requires,
the two unused `RemoveTermFormulas` members, MiniSat's
`theoryConflict` and `TCRef_Lazy`, `ProofNodeUpdater`'s free-assumption
debugging and lookahead map, `getWitnessFormEqs`, `revertChildIndex`,
`hasValue`, `TheoryPreregistrar`'s hooks, the double negation branch of
`ProofCnfStream::convertAndAssert`, MiniSat's removal of satisfied
original clauses, SimpSolver's asymmetric branching, implication check,
substitution, overloads and counters, `Theory::d_decManager`,
OutputChannel's default constructors and `d_name`, `RepSet::toStream`,
the parts of UfModelTree above, `TheoryUF::d_true` and its private
`explain`, `SharedTermsDatabase::d_registeredEqualities` and `d_pnm`,
`CombinationEngine::d_logicInfo`, `EqEngineManagerCentral::d_theoryNotify`,
`TheoryEngineModule::d_name`,
`TheoryEngine::d_modelUnsoundTheory` and `d_refutationUnsoundTheory`,
the two unused vectors of `TheoryEngine::conflict`,
`PreprocessingPassContext::printSubstitution`, the vector `toProcess` of
`StaticLearning::applyInternal`, `orig` of `ExpandDefs::expandDefinitions`,
`SolverEngineState::notifyFullyInited`, `ContextManager::pop`, and
`SolverEngine`'s `getStatusOfLastCommand`, `getValues`, `getPfManager`,
`setSolver`, `d_solver` and `checkInterpol`, the undefined
`mkBVFromStrHelper` and `mkCharFromStrHelper`, and the friend
`DatatypeConstructorArg`; it prints `ctnp`.
It keeps the maps of kinds
and the three extended rewrites, which are unreachable only because of what
other code does today. It also keeps the generator's branch,
which guards against a kinds file that the validator might let through one day,
and passes it the file name.

- In the parser's state
  ([parser_state.h](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/parser/parser_state.h)):
  `getForcedLogic` and `logicIsForced` are declared
  ([:112-113](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/parser/parser_state.h#L112-L113)) but defined nowhere
  (the symbol manager's `isLogicForced` is what the parser uses);
  `enableChecks`, `disableChecks`, `enableStrictMode`, `disableStrictMode`
  ([:95-106](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/parser/parser_state.h#L95-L106)) and
  `unimplementedFeature`
  ([:464](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/parser/parser_state.h#L464)) are never called, so
  `d_checksEnabled` is always true and the parsing mode never changes after
  construction; `d_commandQueue`
  ([:611](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/parser/parser_state.h#L611)) is never used; and
  `d_logicOperators` ([:599](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/parser/parser_state.h#L599)) is
  written by `addOperator`
  ([parser_state.cpp:664](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/parser/parser_state.cpp#L664)) and never
  read.
- In the smt2 parser's state: `isIndexedOperatorEnabled`
  ([smt2_state.cpp:353](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/parser/smt2/smt2_state.cpp#L353)),
  `hasGrammars`, whose comment says it enables the grammar token `Constant`
  ([smt2_state.cpp:1048](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/parser/smt2/smt2_state.cpp#L1048)),
  `mkAnd` ([:1943](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/parser/smt2/smt2_state.cpp#L1943)) and
  `isConstInt` ([:1956](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/parser/smt2/smt2_state.cpp#L1956)) are never
  called.
- Among the commands: `DeclareSygusVarCommand::getVar` is declared
  ([commands.h:502](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/parser/commands.h#L502)) but defined nowhere;
  `GetUnsatCoreLemmasCommand::d_solver` is set
  ([commands.cpp:2249](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/parser/commands.cpp#L2249)) and never read;
  and nothing constructs a `DeclareOracleFunCommand`, as the parser makes an
  `EmptyCommand` for `declare-oracle-fun`, while its `invoke` computes the
  argument and return sorts and drops them
  ([commands.cpp:1069-1085](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/parser/commands.cpp#L1069-L1085)).

eikon leaves these out of its parser.

- In the driver: no command is ever interrupted, as nothing sets the status
  `CommandInterrupted` (commands.cpp only tests for it,
  [commands.cpp:108-112](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/parser/commands.cpp#L108-L112)), so the
  branches on `interrupted()`
  ([portfolio_driver.cpp:67-72](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/main/portfolio_driver.cpp#L67-L72),
  [:142-147](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/main/portfolio_driver.cpp#L142-L147),
  [:205-210](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/main/portfolio_driver.cpp#L205-L210),
  [interactive_shell.cpp:353-357](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/main/interactive_shell.cpp#L353-L357))
  never run. `CommandExecutor::getResult`
  ([command_executor.h:78](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/main/command_executor.h#L78)), and so the
  member `d_result` it reads, and `InteractiveShell::getParser`
  ([interactive_shell.h:63](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/main/interactive_shell.h#L63)) are never
  called, and `progPath` is set
  ([driver_unified.cpp:62](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/main/driver_unified.cpp#L62)) and never
  read. eikon leaves them out of its driver.
- `BasicRewriteRCons::proveSymm` and `BasicRewriteRCons::proveDualImplication`
  ([basic_rewrite_rcons.cpp:2053-2107](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/rewriter/basic_rewrite_rcons.cpp#L2053-L2107)):
  private, and never called. The strings macro elaborator, which uses them,
  has its own copies
  ([theory/strings/macro_rewrite_elaborator.cpp:1677-1701](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/strings/macro_rewrite_elaborator.cpp#L1677-L1701)).
  Suggested change: delete them, with their declarations. eikon leaves
  them out of `rewriter/basic_rewrite_rcons`.
- The local `obvs` of
  `BasicRewriteRCons::ensureProofMacroQuantPartitionConnectedFv`
  ([basic_rewrite_rcons.cpp:883](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/rewriter/basic_rewrite_rcons.cpp#L883)):
  the set of the quantified formula's variables is built and never read.
  Suggested change: delete it. eikon leaves it out.
- In the theory of arrays, members that are set and never read, or never
  used at all. `TheoryArrays::d_literalsToPropagate` and
  `d_literalsToPropagateIndex`
  ([theory_arrays.h:201-204](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arrays/theory_arrays.h#L201-L204)), `d_conflictNode`
  ([:372](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arrays/theory_arrays.h#L372)), `d_lemmasSaved` and `d_lemmas`
  ([:439-440](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arrays/theory_arrays.h#L439-L440)) are initialised and nothing else;
  `d_isPreRegistered` and `d_sharedOther`
  ([:211](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arrays/theory_arrays.h#L211), [:393](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arrays/theory_arrays.h#L393)) are written only in builds
  with assertions
  ([theory_arrays.cpp:760](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arrays/theory_arrays.cpp#L760), [:914](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arrays/theory_arrays.cpp#L914)) and never
  read; `d_modelConstraints`
  ([theory_arrays.h:438](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arrays/theory_arrays.h#L438)) is written
  ([theory_arrays.cpp:1512](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arrays/theory_arrays.cpp#L1512)) and never read;
  `isShared` ([theory_arrays.h:244-247](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arrays/theory_arrays.h#L244-L247)) is never
  called; `removeRepLoops` and `expandStores`
  ([:459-464](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arrays/theory_arrays.h#L459-L464)) are declared and never defined. Five
  statistics, `d_numExplain` to `d_numSetModelValConflicts`
  ([:117-129](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arrays/theory_arrays.h#L117-L129)), are registered and never updated, so
  `--stats-all` always shows them as 0. In `ArrayInfo`, `rIntro1Applied`
  and `modelRep` ([array_info.h:59-60](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arrays/array_info.h#L59-L60)) have setters and
  getters, of which only `setModelRep` is called
  ([theory_arrays.cpp:837](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arrays/theory_arrays.cpp#L837)); `getInfo` and `emptyInfo`
  ([array_info.h:131, 160](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arrays/array_info.h#L131-L160)) serve only tracing.
  Suggested change: delete them (keeping the five statistics only if their
  names are meant to be stable). eikon leaves them out of
  `theory/arrays/theory_arrays` and `theory/arrays/array_info`, and
  registers the five statistics, so that `--stats-all` prints what cvc5
  prints.
- In the arithmetic normal form, members that nothing calls, most of them
  left behind when the Diophantine solver moved from `SumPair` to
  `DioLinearForm`: `SumPair::computeQR`, `gcd`, `maxLength`, `size`,
  `isIntegral`, its operators `+`, `*` and `-`, `mkSumPair(const
  Variable&)` and `parseSumPair`
  ([normal_form.h:1270-1337](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/normal_form.h#L1270-L1337)); `Polynomial::exactDivide`,
  `computeQR`, `maxLength`, `sumPolynomials` and both `makeAbsCondition`
  ([normal_form.h:1039](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/normal_form.h#L1039), [:1095-1129](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/normal_form.h#L1095-L1129),
  [:1189-1195](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/normal_form.h#L1189-L1195)); `Monomial::coefficientLength`,
  `parseVarListOf` and the constructor `Monomial(Node, const Constant&,
  const VarList&)` ([:640](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/normal_form.h#L640), [:707](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/normal_form.h#L707),
  [:805](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/normal_form.h#L805)); `Constant::length` and `Constant::absCmp`, which is
  declared and never defined ([:404](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/normal_form.h#L404), [:467](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/normal_form.h#L467));
  `Variable::isDivLike`, `areChildrenPolynomialMembers` and
  `isMetaKindVariable` ([:279-290](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/normal_form.h#L279-L290)); and
  `DioLinearForm::minAbsTermIndex` and `minAbsTerm`
  ([:1590-1592](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/normal_form.h#L1590-L1592),
  [normal_form.cpp:1667](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/normal_form.cpp#L1667)). Suggested change: delete them.
  eikon leaves them out of `theory/arith/linear/normal_form`.
- In the linear solver's sparse matrix, members that nothing calls or
  reads: `Matrix::loadSignQueries`, `densityMeasure` (with the
  `numNonZeroEntries` functions only it calls), `getEntryCapacity`,
  `getNumEntriesInTableau`, `debugCountRowLength`, and the field `d_zero`,
  which only the constructors and the copy operations set
  ([matrix.h:405](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/matrix.h#L405), [:929-930](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/matrix.h#L929-L930),
  [:978](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/matrix.h#L978), [:1003](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/matrix.h#L1003),
  [:1080](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/matrix.h#L1080)); and `Tableau::avgRowComplexity`, the only
  caller of `rowComplexity` ([tableau.h:150-153](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/tableau.h#L150-L153));
  and the class `ArithVarNodeMap`, of which only the two map types are used
  ([arithvar_node_map.h:37-91](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/arithvar_node_map.h#L37-L91)).
  Suggested change: delete them. eikon leaves them out of
  `theory/arith/linear/matrix`, `tableau` and `arithvar_node_map`.
- In the linear solver's constraints, members that nothing calls or reads.
  `ValueCollection::mkFromConstraint`
  ([constraint.h:192](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/constraint.h#L192)), `PerVariableDatabase::IsEmpty`
  [:262](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/constraint.h#L262), whose only caller is `ConstraintDatabase::emptyDatabase`
  [:1101](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/constraint.h#L1101), which has none; `Constraint::satisfiedBy` [:739](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/constraint.h#L739);
  `hasSimpleFarkasProof` [:506](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/constraint.h#L506), the only caller of
  `isPossiblyTightenedAssumption` [:511](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/constraint.h#L511); `antecentListIsEmpty`, whose
  only caller is `antecedentListLengthIsOne` [:894-896](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/constraint.h#L894-L896), which has none;
  the static `externalExplainByAssertions` of three constraints
  [:571-574](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/constraint.h#L571-L574); the two-argument `assertionFringe` [:583](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/constraint.h#L583);
  `ConstraintDatabase::getAntecedent` [:1264](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/constraint.h#L1264), which only the members
  above and the printing calls, as does `Constraint::getDatabase`
  [:767](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/constraint.h#L767); and the members `d_congruenceManager`, `d_one` and `d_negOne` of
  `ConstraintDatabase` [:1108](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/constraint.h#L1108), [:1117-1118](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/constraint.h#L1117-L1118), which its constructor sets
  ([constraint.cpp:1050-1056](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/constraint.cpp#L1050-L1056)) and nothing
  reads. `Constraint::externalExplain(AssertionOrder)` [:857](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/constraint.h#L857) and
  `ConstraintDatabase::lookupConstraint` [:1188](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/constraint.h#L1188) are declared and never
  defined. In callbacks.h, the class `NodeCallBack`
  ([callbacks.h:64-69](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/callbacks.h#L64-L69)) has no implementation and
  no use. Suggested change: delete them, and the constructor parameter
  that sets `d_congruenceManager`. eikon leaves them out of
  `theory/arith/linear/constraint` and `callbacks`. Likewise,
  `ArithCongruenceManager` declares
  `watchedVariableCannotBeZero(ConstraintCP, ConstraintCP)`,
  `enableSharedTerms` and `dequeueLiterals` and never defines them
  ([congruence_manager.h:90](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/congruence_manager.h#L90),
  [:230-231](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/congruence_manager.h#L230-L231)); eikon leaves them out
  of `congruence_manager`.
- In the linear solver's simplex, members that nothing calls, sets or
  increments. Nothing calls `ErrorInformation::setRelaxed`
  ([error_set.h:153](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/error_set.h#L153)), so the
  relaxed state (`d_relaxed`, `isRelaxed`, `setUnrelaxed`, [:122](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/error_set.h#L122),
  [:152-162](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/error_set.h#L152-L162)) is always false, and the branch of
  `ErrorSet::transitionVariableOutOfError` that undoes it
  ([error_set.cpp:313-326](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/error_set.cpp#L313-L326)) never runs. Nothing calls
  `ErrorSet::signalIfInconsistent` [error_set.h:324](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/error_set.h#L324), the only
  caller of `signalUnderCnd` [:312](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/error_set.h#L312);
  `ComparatorPivotRule()` [:72](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/error_set.h#L72) is declared and never
  defined; and the six statistics `theory::arith::pqueue::enqueues*`
  [:409-415](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/error_set.h#L409-L415) are registered and never incremented, as are
  `theory::arith::dual::UpdateConflicts` and `dual::simplexConflicts`
  ([dual_simplex.h:104-106](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/dual_simplex.h#L104-L106)), whose increments are commented
  out ([dual_simplex.cpp:202-204](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/dual_simplex.cpp#L202-L204), [:222-224](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/dual_simplex.cpp#L222-L224)).
  Nothing calls `SimplexDecisionProcedure::maybeGenerateConflictForBasic`
  ([simplex.cpp:133](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/simplex.cpp#L133)), `LinearEqualityModule::noPreference`
  ([linear_equality.h:524](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/linear_equality.h#L524)) or `BinaryHeap::swapPointers`
  ([util/bin_heap.h:313](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/util/bin_heap.h#L313)). Suggested change: delete them, and the
  statistics. eikon leaves out the members, and keeps the statistics,
  which cvc5 reports with `--stats`, in `theory/arith/linear/error_set`,
  `simplex`, `dual_simplex`, `linear_equality` and `util/bin_heap`.
- In the linear solver's Diophantine solver, `DioSolver`, members that
  nothing calls, advances or reads. Nothing calls
  `hasMorePureSubstitutions` or `nextPureSubstitution`
  ([dio_solver.h:193-198](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/dio_solver.h#L193-L198)), and there would be none to
  return: nothing but the constructor sets `d_lastPureSubstitution`
  [:180](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/dio_solver.h#L180), so `d_pureSubstitionIter` [:181](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/dio_solver.h#L181) never
  moves. `decomposeIndex` sets `d_usedDecomposeIndex` [:178](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/dio_solver.h#L178), which
  nothing reads, and nothing calls `pushToQueueFront` [:353](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/dio_solver.h#L353).
  Suggested change: delete them. eikon leaves them out of
  `theory/arith/linear/dio_solver`.
- `listToSet` in the linear solver's static learner
  ([arith_static_learner.cpp:309](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/arith_static_learner.cpp#L309)), a free function that the
  header does not declare and that nothing calls. Suggested change: delete
  it. eikon leaves it out of `theory/arith/linear/arith_static_learner`.
- In the linear solver's `TheoryArithPrivate`, members that nothing calls
  or reads. Declared and never defined: `propagateArithVar`,
  `setupAuxiliary`, `isImpliedUpperBound`, `isImpliedLowerBound`,
  `internalExplain` and `branchVector`
  ([theory_arith_private.h:550](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/theory_arith_private.h#L550), [:617](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/theory_arith_private.h#L617), [:720-723](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/theory_arith_private.h#L720-L723), [:754](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/theory_arith_private.h#L754)). Defined and never
  called: `findShortestBasicRow`, `cautiousSetupPolynomial`, both
  `determineArithVar`, `canSafelyAvoidEqualitySetup`, `cutAllBounded` and
  `safeToReset` ([:711](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/theory_arith_private.h#L711), [:217](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/theory_arith_private.h#L217), [:555-556](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/theory_arith_private.h#L555-L556), [:694](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/theory_arith_private.h#L694),
  [theory_arith_private.cpp:4212](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/theory_arith_private.cpp#L4212), [:397](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/theory_arith_private.h#L397)). Written and never read: `d_restartsCounter`,
  `d_fullCheckCounter` and `d_tableauSizeHasBeenModified`, which only
  `safeToReset` asserts on ([:327](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/theory_arith_private.h#L327), [:751](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/theory_arith_private.h#L751), [:335](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/theory_arith_private.h#L335)). Never read
  at all: `d_tableauResetDensity`, `d_tableauResetPeriod`,
  `s_TABLEAU_RESET_INCREMENT`, `RESET_START`, `d_DELTA_ZERO` and
  `d_smallTableauCopy`, which only `safeToReset` reads ([:336-338](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/theory_arith_private.h#L336-L338),
  [:86](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/theory_arith_private.h#L86), [:547](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/theory_arith_private.h#L547), [:387](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/theory_arith_private.h#L387)); `d_cutInContext`, which only
  `cutAllBounded` reads and nothing fills ([:757](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/theory_arith_private.h#L757)). The statistics
  `d_currSetToSmaller` and `d_smallerSetToCurr` are registered and never
  updated ([:835-836](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/theory_arith_private.h#L835-L836)). Suggested change: delete them. eikon leaves
  them out of `theory/arith/linear/theory_arith_private`, and registers the
  two statistics, which cvc5 reports with `--stats`, without keeping them.
- In the linear solver's bound inference (`infer_bounds.h`), the parts that
  only the left-out simplex algorithm uses: `entailmentCheck` asks only for
  the lookup and row-sum algorithms
  ([theory_arith_private.cpp:5528-5529](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/theory_arith_private.cpp#L5528-L5529)), so nothing makes an `InferBoundAlgorithm` of
  `Simplex`, and `mkSimplex`, `getSimplexRounds`, `SimplexParamKind` and
  `InferBoundsResult` with its `operator<<` have no use
  ([infer_bounds.h:38-92](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/infer_bounds.h#L38-L92), [:156](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/infer_bounds.h#L156)).
  `entailmentCheck` makes an `ArithEntailmentCheckSideEffects` and never
  reads it ([theory_arith_private.cpp:5530](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/theory_arith_private.cpp#L5530)). Suggested change: delete them. eikon leaves them
  out of `theory/arith/linear/infer_bounds`.
- `ArithPreprocess::reduceAssertion` and `isReduced`
  ([arith_preprocess.h:66-72](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/arith_preprocess.h#L66-L72)): nothing calls them, and
  only they use the members `d_im` and `d_reduced`
  ([:76-80](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/arith_preprocess.h#L76-L80)). Suggested change: delete
  them. eikon leaves them out of `theory/arith/arith_preprocess`.
- `OperatorElim::d_arithSkolem`
  ([operator_elim.h:84](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/operator_elim.h#L84)), documented as a cache of the
  division-by-zero skolems: nothing reads or writes it, and
  `getArithSkolemApp` asks the skolem manager each time. Suggested change:
  delete it. eikon leaves it out of `theory/arith/operator_elim`.
- `TheoryArith::getProofEqEngine`
  ([theory_arith.h:153](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/theory_arith.h#L153), [theory_arith.cpp:595-598](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/theory_arith.cpp#L595-L598)),
  a private method that nothing calls. Suggested change: delete it. eikon
  leaves it out of `theory/arith/theory_arith`.
- `NlLemma::processLemma`
  ([nl_lemma_utils.cpp:23-30](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/nl/nl_lemma_utils.cpp#L23-L30)), which hands the secant
  points of a transcendental lemma to the transcendental solver, never
  runs: the arithmetic inference manager takes each lemma by copy as a
  `SimpleTheoryLemma`
  ([inference_manager.cpp:61-67](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/inference_manager.cpp#L61-L67)), which slices the
  `NlLemma`, and no caller passes it as a `unique_ptr<NlLemma>`. Were it to
  run, it would read `d_nlext`
  ([nl_lemma_utils.h:66](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/nl/nl_lemma_utils.h#L66)), which no constructor
  initializes and nothing sets. So the secant points that
  `TranscendentalState` records on a lemma
  ([transcendental_state.cpp:436](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/nl/transcendental/transcendental_state.cpp#L436),
  [:455-455](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/nl/transcendental/transcendental_state.cpp#L455-L455))
  are dropped, outside safe mode. Suggested change: send an `NlLemma` as a
  `unique_ptr<NlLemma>`, and initialize `d_nlext` to the extension that
  makes it (or record the secant points where the lemma is made). eikon,
  which has no transcendental solver, makes an `NlLemma` a
  `SimpleTheoryLemma` (`theory/arith/nl/nl_lemma_utils`), and leaves out
  `NonlinearExtension::processSideEffect`, which only `processLemma` calls.
- Members that nothing reads in the nonlinear extension and in
  `ExtTheory`: `ExtTheory::d_true`
  ([ext_theory.cpp:101](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/ext_theory.cpp#L101)), `MonomialDb::d_one`, which nothing
  sets either ([monomial.h:135](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/nl/ext/monomial.h#L135)), and
  `NlModel::d_false` and `d_null`
  ([nl_model.h:266-267](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/nl/nl_model.h#L266-L267)). Suggested change: delete
  them. eikon leaves them out of `theory/ext_theory`,
  `theory/arith/nl/ext/monomial` and `theory/arith/nl/nl_model`.
- The resolution bounds of the nonlinear extension never run, also when
  `--nl-ext-rbound` asks for them. The option's help promises
  "resolution-style inference for inferring new bounds", which
  `MonomialBoundsCheck::checkResBounds`
  ([monomial_bounds_check.cpp:446](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/nl/ext/monomial_bounds_check.cpp#L446)) implements and
  the strategy step `NL_RESOLUTION_BOUNDS` runs
  ([nonlinear_extension.cpp:642-643](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/nl/nonlinear_extension.cpp#L642-L643)); but
  `Strategy::initializeStrategy` adds `NL_MONOMIAL_INFER_BOUNDS` for the
  option, a second time ([strategy.cpp:179-182](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/nl/strategy.cpp#L179-L182)), and
  nothing adds `NL_RESOLUTION_BOUNDS`. With them,
  `ExtState::d_mono_diff` ([ext_state.h:77](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/nl/ext/ext_state.h#L77)),
  which `MonomialCheck::setMonomialFactor` fills
  ([monomial_check.cpp:929-941](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/nl/ext/monomial_check.cpp#L929-L941)), is read by
  nothing. Suggested change: add `NL_RESOLUTION_BOUNDS` for the option, if
  the schema is wanted, or delete the step, `checkResBounds` and
  `d_mono_diff`. The option is expert, so safe mode is not affected. eikon
  leaves out the step and `checkResBounds`, and keeps `d_mono_diff`, as the
  monomials `setMonomialFactor` makes take node ids
  (`theory/arith/nl/ext/monomial_check`).
- Other code of the nonlinear extension that nothing reaches:
  `Interleaving::resetCounter`
  ([strategy.cpp:84](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/nl/strategy.cpp#L84)),
  `NonlinearExtension::computeRelevantAssertions`
  ([nonlinear_extension.cpp:124-137](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/nl/nonlinear_extension.cpp#L124-L137)), which nothing
  calls, and `FactoringCheck::d_zero`
  ([factoring_check.h:58](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/nl/ext/factoring_check.h#L58)), which nothing sets or
  reads. Suggested change: delete them. eikon leaves them out of
  `theory/arith/nl/strategy`, `nonlinear_extension` and
  `ext/factoring_check`.
- Members of the bit-blaster template `TBitblaster<T>` that its only
  instance, `NodeBitblaster`, never uses: the model cache `d_modelCache`
  and `invalidateModelCache`, which nothing calls
  ([bitblaster.h:60](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/bv/bitblast/bitblaster.h#L60),
  [bitblaster.h:230-234](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/bv/bitblast/bitblaster.h#L230-L234)); the context
  `d_nullContext`, made in the constructor and never read, and the CNF
  stream `d_cnfStream`, never set
  ([bitblaster.h:62-63](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/bv/bitblast/bitblaster.h#L62-L63)); `getSatSolver`, which
  `NodeBitblaster` implements as `Unreachable()`
  ([node_bitblaster.h:58](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/bv/bitblast/node_bitblaster.h#L58)); and `getTermModel`,
  declared and never defined
  ([bitblaster.h:96](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/bv/bitblast/bitblaster.h#L96)). Of the strategies,
  `AdderUltBB` ([bitblast_strategies_template.h:70](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/bv/bitblast/bitblast_strategies_template.h#L70))
  is never registered, and `DefaultSdivBB`, `DefaultSremBB` and
  `DefaultSmodBB`
  ([bitblast_strategies_template.h:650-675](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/bv/bitblast/bitblast_strategies_template.h#L650-L675))
  are not either: `initTermBBStrategies` maps their kinds to
  `UndefinedTermBBStrategy`, as the rewriter eliminates them. Suggested
  change: delete them. eikon leaves them out of
  `theory/bv/bitblast/bitblaster` and `bitblast_strategies_template`.
- Code of the datatypes theory that nothing reaches. `TheoryDatatypes`
  declares the members `d_conflictNode` and `d_uc_to_fresh_var`, which
  nothing sets or reads
  ([theory_datatypes.h:149](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/datatypes/theory_datatypes.h#L149),
  [theory_datatypes.h:158](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/datatypes/theory_datatypes.h#L158)), and the methods
  `assertFact` and `addCarePairs`, which it never defines or calls
  ([theory_datatypes.h:168](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/datatypes/theory_datatypes.h#L168),
  [theory_datatypes.h:180-184](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/datatypes/theory_datatypes.h#L180-L184)):
  `computeCareGraph` uses `nodeTriePathPairProcess`. In
  `collectModelValues`, the locals `typ_enum_map` and `typ_enum` are
  declared and never used
  ([theory_datatypes.cpp:1170-1171](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/datatypes/theory_datatypes.cpp#L1170-L1171)),
  and in `checkSplit`, `fconsIndex` is set and never read
  ([theory_datatypes.cpp:1936-1968](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/datatypes/theory_datatypes.cpp#L1936-L1968)).
  In `InferProofCons::convert`, the case `DATATYPES_COLLAPSE_SEL` makes
  the node `asn` and never uses it
  ([infer_proof_cons.cpp:216](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/datatypes/infer_proof_cons.cpp#L216)). Suggested
  change: delete them. eikon leaves them out of
  `theory/datatypes/theory_datatypes` and `infer_proof_cons`.
- Code of the sets theory that nothing reaches. In the sets
  `InferenceManager`, `assertFactRec` handles an inference as a fact, by
  asserting its atoms to the equality engine, only when `inferType` is -1
  ([inference_manager.cpp:45-107](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/sets/inference_manager.cpp#L45-L107)), as
  `assertInference` documents
  ([inference_manager.h:50](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/sets/inference_manager.h#L50)); but no caller
  passes -1 (the callers in `theory_sets_private.cpp`,
  `cardinality_extension.cpp` and `theory_sets_rels.cpp` pass 0, by
  default, or 1), so every inference takes the first branch, and is sent
  as a lemma unless it is entailed, and 0 and 1 mean the same. The
  `SkolemCache` declares the identifier `SK_DISEQUAL`
  ([skolem_cache.h:50](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/sets/skolem_cache.h#L50)), which nothing uses (the
  disequality skolem is `SkolemId::SETS_DEQ_DIFF`), and defines
  `mkTypedSkolem`
  ([skolem_cache.cpp:65-70](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/sets/skolem_cache.cpp#L65-L70)), which nothing
  calls. Suggested change: delete them, and either drop `inferType` or let
  -1 reach the fact branch where it is meant to. eikon leaves them out of
  `theory/sets/inference_manager` and `skolem_cache`, and asserts that
  `inferType` is not -1.
- Code of the quantifiers utilities that nothing reaches.
  `TermDb` declares a context `d_termsContext` and a pointer
  `d_termsContextUse`
  ([term_database.h:234-236](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/term_database.h#L234-L236)), which
  nothing initialises or reads. `EqualityQuery` makes a context-dependent
  `d_eqi_counter`
  ([equality_query.h:74](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/equality_query.h#L74), [equality_query.cpp:33](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/equality_query.cpp#L33)),
  which nothing reads, and declares `processInferences`
  ([equality_query.h:81-83](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/equality_query.h#L81-L83)), which
  nothing defines or calls. `FirstOrderModel::getModelBasis`
  ([first_order_model.cpp:369](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/first_order_model.cpp#L369)) has no
  caller, and its map `d_model_basis_body`
  ([first_order_model.h:214](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/first_order_model.h#L214)) is never
  used. `Skolemize::getSkolemizationLemma`
  ([skolemize.cpp:165](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/skolemize.cpp#L165)) has no caller.
  The parameters `canonize` and `trackAssignedQuant` of `InstEvaluator`
  ([inst_evaluator.h:82-84](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/ieval/inst_evaluator.h#L82-L84))
  default to false, and the one place that makes an evaluator passes
  neither ([inst_evaluator_manager.cpp:75](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/ieval/inst_evaluator_manager.cpp#L75)),
  so the term canonizer, the tracking of fully assigned quantified
  formulas (with `FreeVarInfo` and the count of unassigned variables in
  `QuantInfo`) and the overload of `push` that returns them are never used.
  `QuantInfo::d_reqTerms`
  ([quant_info.h:105](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/ieval/quant_info.h#L105)) is never
  written. The `print` methods of `InstMatchTrie` and `CDInstMatchTrie`
  ([inst_match_trie.h:80](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/inst_match_trie.h#L80)) are called
  only by themselves. Suggested change: delete them. eikon leaves them out
  of `theory/quantifiers/term_database`, `equality_query`,
  `first_order_model`, `skolemize`, `ieval/*` and `inst_match_trie`.
- `QuantifiersEngine::d_pnm`
  ([quantifiers_engine.h:202](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers_engine.h#L202)):
  the constructor sets it from its parameter `pnm`
  ([quantifiers_engine.cpp:56](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers_engine.cpp#L56)),
  and nothing reads it; the modules that produce proofs take the proof node
  manager from `Env`. Suggested change: delete the member and the
  parameter. eikon leaves both out of `theory/quantifiers_engine`.
- Code of E-matching that nothing reaches. `PatternTermSelector` has a
  second constructor, which takes `purifyTriggers` and
  `relationalTriggers` as arguments
  ([pattern_term_selector.h:52-58](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/ematching/pattern_term_selector.h#L52-L58)),
  which nothing calls. `InstMatchGeneratorMultiLinear`'s constructor
  fills a local `pats_ordered_independent`
  ([inst_match_generator_multi_linear.cpp:44](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/ematching/inst_match_generator_multi_linear.cpp#L44)),
  and `InstMatchGeneratorMulti::addInstantiations` declares a local
  `newMatches`
  ([inst_match_generator_multi.cpp:160](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/ematching/inst_match_generator_multi.cpp#L160)),
  which nothing reads. `InstStrategyAutoGenTriggers` declares an enum
  `RELEVANCE_NONE`, `RELEVANCE_DEFAULT`
  ([inst_strategy_e_matching.h:34-38](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/ematching/inst_strategy_e_matching.h#L34-L38))
  and a map `d_patReqPol`
  ([inst_strategy_e_matching.h:70](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/ematching/inst_strategy_e_matching.h#L70)),
  which nothing uses, and `getAutoGenTrigger`
  ([inst_strategy_e_matching.h:113](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/ematching/inst_strategy_e_matching.h#L113)),
  which nothing defines or calls. `InstStrategyUserPatterns::d_counter`
  ([inst_strategy_e_matching_user.cpp:76](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/ematching/inst_strategy_e_matching_user.cpp#L76))
  is incremented and never read, and `QuantRelevance::d_relevance`
  ([quant_relevance.h:57](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/quant_relevance.h#L57)) is never used.
  Suggested change: delete them. eikon leaves them out of
  `theory/quantifiers/ematching/pattern_term_selector`,
  `inst_match_generator_multi_linear`, `inst_match_generator_multi`,
  `inst_strategy_e_matching` and `theory/quantifiers/quant_relevance`,
  and keeps `d_counter`, which a reader of the strategy may look for.
- Code of conflict-based instantiation that nothing reaches. In
  `MatchGen`, `isHandled`
  ([quant_conflict_find.cpp:2495](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/quant_conflict_find.cpp#L2495))
  is called only by itself; `d_tgt_orig`, `d_wasSet` and `d_matched_basis`
  ([quant_conflict_find.h:62-63](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/quant_conflict_find.h#L62-L63),
  [quant_conflict_find.h:121](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/quant_conflict_find.h#L121))
  are written and never read; `d_qni_bound_except`
  ([quant_conflict_find.h:117](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/quant_conflict_find.h#L117))
  is read and never written, so the search in it
  ([quant_conflict_find.cpp:1880-1882](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/quant_conflict_find.cpp#L1880-L1882))
  always fails; and `reset_round` stores, for each ground side of an
  equality, its entailed term in `d_ground_eval`
  ([quant_conflict_find.cpp:1685-1689](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/quant_conflict_find.cpp#L1685-L1689)),
  which is read only for a ground formula, at index 0
  ([quant_conflict_find.cpp:1723](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/quant_conflict_find.cpp#L1723)).
  In `QuantInfo`, `getInferenceManager`
  ([quant_conflict_find.cpp:169](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/quant_conflict_find.cpp#L169))
  and the overload of `addConstraint` that finds the variable of the term
  ([quant_conflict_find.cpp:443](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/quant_conflict_find.cpp#L443))
  have no caller. In `QuantConflictFind`, `setEffort`
  ([quant_conflict_find.h:274](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/quant_conflict_find.h#L274))
  has no caller, `isPropagatingInstance`
  ([quant_conflict_find.cpp:2999](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/quant_conflict_find.cpp#L2999))
  is called only in a debug build, whose result only chooses a trace
  message
  ([quant_conflict_find.cpp:849-863](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/quant_conflict_find.cpp#L849-L863)),
  and `d_quants` and `d_quant_id`
  ([quant_conflict_find.h:305-306](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/quant_conflict_find.h#L305-L306))
  are read only by tracing. Suggested change: delete them (and the stores
  into `d_ground_eval` for equalities, keeping the calls to
  `getEntailedTerm`, after which `reset_round` checks for a conflict).
  eikon leaves them out of `theory/quantifiers/quant_conflict_find`, but
  keeps the stores into `d_ground_eval`.

- Code of the full model checker and the model engine that nothing
  reaches. `QRepBoundExt::d_instMatch`
  ([quant_rep_bound_ext.h:70](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/quant_rep_bound_ext.h#L70))
  is built and never used. In `FullModelChecker`, `d_array_cond` and
  `d_array_term_cond`
  ([full_model_check.h:112-113](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/fmf/full_model_check.h#L112-L113))
  are never used; `normalizeArgReps` and `useSimpleModels`
  ([full_model_check.h:134](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/fmf/full_model_check.h#L134),
  [full_model_check.h:206](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/fmf/full_model_check.h#L206))
  are declared and never defined; and `d_rep_ids`
  ([full_model_check.h:100](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/fmf/full_model_check.h#L100))
  is read only by `debugPrintCond`, which only traces
  ([full_model_check.cpp:759-763](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/fmf/full_model_check.cpp#L759-L763)).
  `EntryTrie::d_complete`
  ([full_model_check.h:32](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/fmf/full_model_check.h#L32))
  is set to -1 and to nothing else, so its test for 0
  ([full_model_check.cpp:156-159](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/fmf/full_model_check.cpp#L156-L159))
  always fails. In `ModelEngine`, `d_triedLemmas` and `d_totalLemmas`
  ([model_engine.h:42-43](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/fmf/model_engine.h#L42-L43))
  are read only by tracing
  ([model_engine.cpp:292-293](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/fmf/model_engine.cpp#L292-L293)),
  and computing the latter loops over the asserted quantified formulas
  ([model_engine.cpp:211-230](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/fmf/model_engine.cpp#L211-L230)),
  though only when that trace is on. Suggested change: delete them. eikon
  leaves them out of `theory/quantifiers/quant_rep_bound_ext`,
  `theory/quantifiers/fmf/full_model_check` and
  `theory/quantifiers/fmf/model_engine`.

- Code of UF's cardinality extension that nothing reaches. In
  `SortModel`, `d_totality_lems`, `d_sym_break_terms`, `d_sym_break_index`
  and `d_cliques`
  ([cardinality_extension.h:51-53](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/uf/cardinality_extension.h#L51-L53),
  [cardinality_extension.h:284](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/uf/cardinality_extension.h#L284))
  are never used; `d_disequalities` and `d_disequalities_index`
  ([cardinality_extension.h:241-243](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/uf/cardinality_extension.h#L241-L243))
  are written by `assertDisequal` and never read
  ([cardinality_extension.cpp:747-755](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/uf/cardinality_extension.cpp#L747-L755));
  `setSplitScore`
  ([cardinality_extension.cpp:967](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/uf/cardinality_extension.cpp#L967)),
  which alone uses `d_split_score`, has no caller but itself, nor have
  `getNumRegions`, `getType` and `getCardinality`
  ([cardinality_extension.h:318-342](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/uf/cardinality_extension.h#L318-L342))
  but the uncalled methods below and tracing. In `Region`,
  `getNumExternalDisequalities`
  ([cardinality_extension.cpp:474](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/uf/cardinality_extension.cpp#L474))
  has no caller and `sortExternalDegree`
  ([cardinality_extension.cpp:268](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/uf/cardinality_extension.cpp#L268))
  no user. In `CardinalityExtension`, `d_card_assertions_eqv_lemma`,
  `d_min_pos_tn_master_card` and `d_min_pos_tn_master_card_set`
  ([cardinality_extension.h:462-466](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/uf/cardinality_extension.h#L462-L466))
  are constructed and never used; `ensureEqcRec`
  ([cardinality_extension.cpp:1480](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/uf/cardinality_extension.cpp#L1480))
  has no caller but itself, and with it `ensureEqc`, `hasEqc` and
  `d_rel_eqc` serve nothing; `areDisequal`, the two `getCardinality` and
  `identify`
  ([cardinality_extension.h:385-401](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/uf/cardinality_extension.h#L385-L401))
  have no caller, and `SortModel::areDisequal` is called only by the
  former. The statistic `d_clique_conflicts`
  ([cardinality_extension.cpp:1954-1955](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/uf/cardinality_extension.cpp#L1954-L1955))
  is registered and never incremented, so
  `CardinalityExtension::Clique_Conflicts` is always 0. Suggested change:
  delete them, and either count the conflicts or delete the statistic.
  eikon leaves them out of `theory/uf/cardinality_extension`, but keeps the
  statistic, which `--stats-internal` prints.

- Members of bounded integers that nothing uses. `d_setm_choice`
  ([bounded_integers.h:79](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/fmf/bounded_integers.h#L79))
  is never used, and `d_bound_quants`
  ([bounded_integers.h:96](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/fmf/bounded_integers.h#L96))
  is written
  ([bounded_integers.cpp:677](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/fmf/bounded_integers.cpp#L677))
  and never read. Suggested change: delete them. eikon leaves them out of
  `theory/quantifiers/fmf/bounded_integers`.

- Members of counterexample-guided instantiation that nothing reads or
  calls. `CegInstantiator::getNumCEAtoms` and `getCEAtom`
  ([ceg_instantiator.h:130-135](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/cegqi/ceg_instantiator.h#L130-L135)) have no
  caller. `ArithInstantiator::d_mbp_lit`
  ([ceg_arith_instantiator.h:146](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/cegqi/ceg_arith_instantiator.h#L146)) is
  cleared and appended to
  ([ceg_arith_instantiator.cpp:57](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/cegqi/ceg_arith_instantiator.cpp#L57),
  [:293](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/cegqi/ceg_arith_instantiator.cpp#L293)) and never read. In
  `InstStrategyCegqi`, `d_cbqi_set_quant_inactive`
  ([inst_strategy_cegqi.h:124](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/cegqi/inst_strategy_cegqi.h#L124)) is set
  ([inst_strategy_cegqi.cpp:201](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/cegqi/inst_strategy_cegqi.cpp#L201),
  [:236](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/cegqi/inst_strategy_cegqi.cpp#L236),
  [:319](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/cegqi/inst_strategy_cegqi.cpp#L319)) and `d_curr_quant`
  ([inst_strategy_cegqi.h:150](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/cegqi/inst_strategy_cegqi.h#L150)) is set
  around each check
  ([inst_strategy_cegqi.cpp:480-485](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/cegqi/inst_strategy_cegqi.cpp#L480-L485)),
  and neither is read. Suggested change: delete them. eikon leaves them out
  of `theory/quantifiers/cegqi`.

- Members of the SyGuS term database and its helpers that nothing defines,
  sets, reads or calls. `TermDbSygus` declares
  `computeMinTypeDepthInternal`
  ([term_database_sygus.h:359-362](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/sygus/term_database_sygus.h#L359-L362)),
  `getSygusNormalized` and `getNormalized`
  ([term_database_sygus.h:411-414](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/sygus/term_database_sygus.h#L411-L414))
  and defines none of them. It reads `d_enum_to_using_sym_cons`
  ([term_database_sygus.cpp:584-591](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/sygus/term_database_sygus.cpp#L584-L591))
  but nothing writes it
  ([term_database_sygus.h:326](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/sygus/term_database_sygus.h#L326)),
  so `usingSymbolicConsForEnumerator` is always false. In
  `SygusTypeInfo`, `d_sel_weight`
  ([type_info.h:236](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/sygus/type_info.h#L236)) is never used,
  and `getMinTypeDepth`
  ([type_info.cpp:337-346](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/sygus/type_info.cpp#L337-L346)),
  which has no caller, tests the wrong way round: it fails on a type it
  knows and dereferences the end of the map for one it does not. The
  overload of `SygusExplain::getExplanationFor` that takes `vnr` and `sz`
  without `var_count`
  ([sygus_explain.h:198-203](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/sygus/sygus_explain.h#L198-L203))
  has no caller. `SygusEvalUnfold::registerModelValue` builds `antec` and
  `vars`
  ([sygus_eval_unfold.cpp:108-111](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/sygus/sygus_eval_unfold.cpp#L108-L111),
  [:131-136](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/sygus/sygus_eval_unfold.cpp#L131-L136)) and
  reads neither. In `SygusExtension`, `getSearchSizeFor`
  ([sygus_extension.cpp:1508-1514](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/datatypes/sygus_extension.cpp#L1508-L1514))
  and `getGuardStatus`
  ([sygus_extension.cpp:1899-1917](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/datatypes/sygus_extension.cpp#L1899-L1917))
  have no caller, `d_anchor_to_active_guard` is written
  ([sygus_extension.cpp:1388](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/datatypes/sygus_extension.cpp#L1388)) and
  never read, as is `SygusSizeDecisionStrategy::d_anchors`
  ([sygus_extension.h:561](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/datatypes/sygus_extension.h#L561),
  written at [sygus_extension.cpp:1420](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/datatypes/sygus_extension.cpp#L1420)),
  and `d_zero` is made
  ([sygus_extension.cpp:56](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/datatypes/sygus_extension.cpp#L56)) and
  never read. Suggested change: delete them (or, for symbolic
  constructors, set `d_enum_to_using_sym_cons` where the enumerator is
  registered, if it is still meant to be used). eikon leaves them out of
  `theory/quantifiers/sygus` and `theory/datatypes`; it computes `antec`
  and makes `d_zero`, as both make nodes that change the ids of later
  terms (docs/porting.md, "Nodes that left-out code makes"), and leaves
  out the rest.

- In the strings solver:
  - `InferStep::CHECK_REGISTER_TERMS_NF`
    ([strategy.h:61](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/strings/strategy.h#L61)): `Strategy::initializeStrategy`
    never adds it ([strategy.cpp:113-184](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/strings/strategy.cpp#L113-L184)), and
    `addStrategyStep` is private with no other caller. With it,
    `TheoryStrings::runInferStep`'s case
    ([theory_strings.cpp:1306-1308](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/strings/theory_strings.cpp#L1306-L1308)) and
    `CoreSolver::checkRegisterTermsNormalForms`
    ([core_solver.cpp:2610-2625](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/strings/core_solver.cpp#L2610-L2625)) are never run.
  - `StringsFmf::StringSumLengthDecisionStrategy::isInitialized`
    ([strings_fmf.cpp:64-67](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/strings/strings_fmf.cpp#L64-L67)): nothing calls it.
  - `TheoryStrings::d_zero`, `d_neg_one`, `d_true` and `d_false`
    ([theory_strings.cpp:105-109](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/strings/theory_strings.cpp#L105-L109)): set in the
    constructor, never read; only `d_one` is. `RegExpSolver::d_true`
    ([regexp_solver.cpp:47](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/strings/regexp_solver.cpp#L47)) likewise, and
    `CoreSolver::d_zero`, `d_neg_one`
    ([core_solver.cpp:54-56](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/strings/core_solver.cpp#L54-L56))
    and `d_emptyVec`
    ([core_solver.h:475](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/strings/core_solver.h#L475)).
  - The local vectors `argTypes` in the reductions of `str.from_int` and
    `str.to_int` ([theory_strings_preprocess.cpp:352-353](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/strings/theory_strings_preprocess.cpp#L352-L353),
    [theory_strings_preprocess.cpp:457-458](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/strings/theory_strings_preprocess.cpp#L457-L458)): filled and
    never read. The local `negone` of the `str.indexof` reduction
    ([theory_strings_preprocess.cpp:190](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/strings/theory_strings_preprocess.cpp#L190)) repeats the
    function's `negOne` ([theory_strings_preprocess.cpp:55](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/strings/theory_strings_preprocess.cpp#L55)).
  - `TheoryStrings` always constructs `d_regexp_elim`
    ([theory_strings.cpp:88-91](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/strings/theory_strings.cpp#L88-L91)), whose constructor
    makes an `EagerProofGenerator` when proofs are on
    ([regexp_elim.cpp:35-37](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/strings/regexp_elim.cpp#L35-L37)). Its one user is
    `ppRewrite`, under `--re-elim`, which the safe build refuses ("cannot
    set option re-elim in safe mode, as this option does not support
    proofs"). The same holds for the other members that only expert options
    reach: the array solver (`--seq-array`), `RegExpSolver::checkEqcIntersect`
    past its first line (`--re-inter-mode`), `checkMembershipsEager`
    (`--strings-re-posc-eager`) and `deriveRegExp` (`--strings-re-derive-conf`).

  **Suggested change:** delete the step, the methods and the members, and
  build the modules behind refused options only when their option is set.
  eikon leaves all of these out.

- In model-based instantiation (`--mbqi`, `--mbqi-enum`) and the sygus
  enumerator it uses:
  - `SygusEnumerator::TermCache::d_cToCIndices`
    ([sygus_enumerator.h:218-219](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/sygus/sygus_enumerator.h#L218-L219)),
    documented as constructor to indices: nothing reads or writes it.
    `TermCache::d_enum`
    ([sygus_enumerator.h:191-192](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/sygus/sygus_enumerator.h#L191-L192)) is
    set by `initialize`
    ([sygus_enumerator.cpp:194](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/sygus/sygus_enumerator.cpp#L194))
    and never read; the enumerator's own `d_enum` is what is used.
  - `MQuantInfo::d_quant`
    ([mbqi_enum.h:123-124](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/mbqi_enum.h#L123-L124)),
    documented as the quantified formula: `initialize` takes `q` as a
    parameter and never stores it, and nothing reads the member.
  - The locals `disj` and `visit` at the top of `InstStrategyMbqi::check`
    ([inst_strategy_mbqi.cpp:135-136](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/inst_strategy_mbqi.cpp#L135-L136)):
    declared and never used (`process` has its own `disj`).
  - `QuantifiersEngine::ppNotifyAssertions` notifies the MBQI module twice:
    once in its loop over `d_modules`, to which `QuantifiersModules`
    adds it
    ([quantifiers_modules.cpp:122-126](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/quantifiers_modules.cpp#L122-L126)),
    and again under `options().quantifiers.mbqi`, "for mbqi-enum"
    ([quantifiers_engine.cpp:179-189](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers_engine.cpp#L179-L189)).
    The second call inserts the same symbols and the same (cached)
    skolems into `d_globalSyms`, a set, and so changes nothing.

  **Suggested change:** delete the members and locals, and the second
  notification with its comment. eikon leaves out the members and locals;
  it keeps the second notification, which has no effect, so that
  `ppNotifyAssertions` reads as cvc5's.

- In the SyGuS solver:
  - `SynthConjectureProcess::isArgRelevant`
    ([sygus_process_conj.h:295-296](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/sygus/sygus_process_conj.h#L295-L296))
    has no caller, and `SynthConjectureProcess::debugPrint`
    ([sygus_process_conj.cpp:789](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/sygus/sygus_process_conj.cpp#L789))
    has an empty body and no caller.
  - `EnumValueManager::d_samplerRrV`
    ([enum_value_manager.h:81-82](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/sygus/enum_value_manager.h#L81-L82)),
    documented as the sampler for `--sygus-rr-verify`: nothing makes or
    reads it.
  - `SynthConjecture::d_feasible_strategy`
    ([synth_conjecture.h:204-205](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/sygus/synth_conjecture.h#L204-L205)),
    documented as the decision strategy for the feasible guard: nothing
    makes or reads it.
  - `SygusRepairConst::d_unsatQueries`
    ([sygus_repair_const.h:120-121](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/sygus/sygus_repair_const.h#L120-L121)):
    `repairSolution` inserts each unsatisfiable query
    ([sygus_repair_const.cpp:229](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/sygus/sygus_repair_const.cpp#L229))
    and nothing reads the set.
  - `CegisCoreConnective::d_false`
    ([cegis_core_connective.h:181](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/sygus/cegis_core_connective.h#L181)):
    the constructor sets it
    ([cegis_core_connective.cpp:41](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/sygus/cegis_core_connective.cpp#L41))
    and nothing reads it.
  - `SynthConjecture::getPbe`
    ([synth_conjecture.h:130](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/sygus/synth_conjecture.h#L130)) has no caller.
  - `ExampleInfer::isExamples` and `d_isExamples`
    ([example_infer.h:54](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/sygus/example_infer.h#L54),
    [example_infer.h:113](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/sygus/example_infer.h#L113)): the constructor sets
    the member to false, nothing else writes it, and nothing calls the
    method.
  - `SygusPbe::isPbe`, `d_is_pbe`, `d_true` and `d_false`
    ([sygus_pbe.h:145-152](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/sygus/sygus_pbe.h#L145-L152)): `initialize` sets
    `d_is_pbe` and nothing calls `isPbe`; the constructor makes `d_true` and
    `d_false` and nothing reads them.
  - `SygusUnif::getExplanationForEnumeratorExclude` and
    `SygusUnif::useStrContainsEnumeratorExclude`, declared and never defined,
    and `SygusUnif::d_use_str_contains_eexc`, never used
    ([sygus_unif.h:116-134](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/sygus/sygus_unif.h#L116-L134)): `SygusUnifIo`
    declares and defines its own.
  - `CegisUnif::d_null`, `CegisUnif::d_cenum_to_strat_pt` and
    `CegisUnifEnumDecisionStrategy::d_null`
    ([cegis_unif.h:118](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/sygus/cegis_unif.h#L118),
    [cegis_unif.h:319-327](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/sygus/cegis_unif.h#L319-L327)): nothing reads or
    writes them.
  - The alias `NodePairMap`
    ([sygus_unif_rl.h:34](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/sygus/sygus_unif_rl.h#L34)), never used.
  - `UnifContextIo::d_nm`
    ([sygus_unif_io.h:126](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/sygus/sygus_unif_io.h#L126)): only the constructor
    reads it.
  - The local `cop_to_cindex` of `SygusUnifStrategy::buildStrategyGraph`
    ([sygus_unif_strat.cpp:222](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/sygus/sygus_unif_strat.cpp#L222)), never used,
    and `StrategyRestrictions::d_iteCondOnlyAtoms`
    ([sygus_unif_strat.h:249-261](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/sygus/sygus_unif_strat.h#L249-L261)), which
    the constructor sets to true and nothing changes.
  - The local `cost_lit` of `CegisUnif::getEnumValues`
    ([cegis_unif.cpp:130](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/sygus/cegis_unif.cpp#L130)), never used.
  - `SygusInterpol::getIncludeCons` and the branch of
    `SygusInterpol::setSynthGrammar` that builds a default grammar
    restricted to the operators of the axioms or the conjecture
    ([sygus_interpol.cpp:106-226](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/sygus/sygus_interpol.cpp#L106-L226)),
    and `expr::getOperatorsMap`, which only they call
    ([node_algorithm.cpp:701-738](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/expr/node_algorithm.cpp#L701-L738)).
    They run only when `--interpolants-mode` is not `default` and
    interpolants are produced. Both `--interpolants-mode` and
    `--produce-interpolants` are regular options
    ([smt_options.toml:462-492](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/options/smt_options.toml#L462-L492)),
    nothing sets either internally, and safe mode lets the user set only one
    regular option
    ([solver_engine.cpp:2461-2490](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/solver_engine.cpp#L2461-L2490)).
    With

    ```smt2
    (set-logic LIA)
    (set-option :produce-interpolants true)
    (declare-fun x () Int)
    (declare-fun y () Int)
    (assert (and (> x 0) (= y x)))
    (get-interpolant A (> y 0))
    ```

    the safe build prints `(define-fun A () Bool (>= y 1))`; with
    `--interpolants-mode=all` added, or with
    `(set-option :interpolants-mode all)` before the other option, it prints
    `(error "Fatal error in option parsing: cannot set two regular options
    (interpolants-mode and produce-interpolants) in safe mode.")`. So in safe
    mode `--interpolants-mode` can be set but never takes effect. (Were it
    reached, `getOperatorsMap` never adds to its `visited` set, so it would
    walk a shared subterm once per path to it.)

    **Suggested change:** make `--interpolants-mode` a `common` option, so
    that it can be given with `--produce-interpolants`, or else make it
    expert, which is what safe mode now enforces. In `getOperatorsMap`,
    insert `cur` into `visited`. eikon leaves out `getIncludeCons`, the
    default-grammar branch and `getOperatorsMap`, and keeps the option, as
    `get-option` reads it.

  - `CandidateRewriteDatabase::initializeSygus`, `enableExtendedRewriter`
    and `wasVerified`
    ([candidate_rewrite_database.cpp:65-85](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/candidate_rewrite_database.cpp#L65-L85),
    [candidate_rewrite_database.cpp:292-295](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/candidate_rewrite_database.cpp#L292-L295))
    have no caller, so `d_using_sygus` and `d_useExtRewriter` stay false
    and what only they enable never runs: the sygus analogs of terms
    (`d_tds`, `d_candidate`), the extended rewriter, and the set
    `d_verified`. The constructor's `rewAccel` is false at both callers
    ([rcons_type_info.cpp:41](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/sygus/rcons_type_info.cpp#L41),
    [synth_finder.cpp:150-155](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/sygus/synth_finder.cpp#L150-L155)),
    and the branch it guards also needs `d_using_sygus`
    ([candidate_rewrite_database.cpp:235](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/candidate_rewrite_database.cpp#L235)).
    The expert option `--sygus-rr-synth-accel`, which the header names for
    it
    ([candidate_rewrite_database.h:46-50](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/candidate_rewrite_database.h#L46-L50)),
    is read by nothing
    ([quantifiers_options.toml:1494-1500](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/options/quantifiers_options.toml#L1494-L1500)).
  - The preprocessing pass `synth-rr`, `SynthRewRulesPass`: the registry
    registers it
    ([preprocessing_pass_registry.cpp:136](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/preprocessing/preprocessing_pass_registry.cpp#L136)),
    nothing applies it, and its `applyInternal` does nothing
    ([synth_rew_rules.cpp:44-48](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/preprocessing/passes/synth_rew_rules.cpp#L44-L48)).
    Only its static `getGrammarsFrom` is used, by `find-synth :rewrite_input`
    ([solver_engine.cpp:1092-1093](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/solver_engine.cpp#L1092-L1093)).
    Its class comment still describes the pass it was: it rewrites the input
    into a sygus conjecture and names an option
    `--sygus-rr-synth-input-bool`, which no longer exists
    ([synth_rew_rules.h:23-58](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/preprocessing/passes/synth_rew_rules.h#L23-L58)).
    eikon registers the pass, as the registry is cvc5's, and keeps the
    comment.

  **Suggested change:** delete them (for `--interpolants-mode`, as said
  above; for `synth-rr`, move `getGrammarsFrom` and
  `constructTopLevelGrammar` to free functions and fix the comment). eikon
  leaves them out, except `synth-rr`.

## A misspelt argument name in an error message

`Solver::declareDatatype` checks each constructor declaration with
`CVC5_API_SOLVER_CHECK_DTCTORDECL_AT_INDEX(ctors[i], ctorsr, i)`. The macro
only stringifies its second argument, so the misspelling compiles, and the
message names an argument `ctorsr` that does not exist. With the safe
build's library:

```cpp
cvc5::TermManager tm;
cvc5::Solver slv(tm);
std::vector<cvc5::DatatypeConstructorDecl> ctors(1);  // a null declaration
slv.declareDatatype("D", ctors);
```

throws `CVC5ApiException`:

```
invalid null datatype constructor declaration in 'ctorsr' at index 0
```

[cvc5.cpp:7031](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/api/cpp/cvc5.cpp#L7031) ·
[the macro](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/api/cpp/cvc5_checks.h#L934-L946)

**Suggested change:** pass `ctors`. eikon does; its message names `ctors`.

## The comment on `RemoveTermFormulas::run` describes an older interface

The comment lists lambda lifting, witness elimination, `iteSkolemMap` and
`reportDeps`. The implementation purifies non-Boolean ITEs and Boolean
terms in term positions, and it appends the defining lemmas and their
skolems to `newAsserts`. Lambda lifting belongs to `LambdaLift`, and
`runCurrentInternal` asserts that its input is never a witness.
[Comment](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/term_formula_removal.h#L42-L93) · [Implementation](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/term_formula_removal.cpp#L264-L372) · [Lambda lifting](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/uf/lambda_lift.cpp#L438-L452)

Update the comment to describe those two transformations and the output
vector. The Rust port documents the current interface.

## Dead BV constant-evaluation rules

`EvalAnd`, `EvalOr` and `EvalXor` in
[theory_bv_rewrite_rules_constant_evaluation.h:28-87](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/bv/theory_bv_rewrite_rules_constant_evaluation.h#L28-L87)
start both `applies` and `apply` with `Unreachable()`. `EvalRotateLeft` and
`EvalRotateRight` have identifiers, printer cases and empty objects in
`AllRewriteRules`, but no specialization of either method. Their primary
methods also abort. Searching `src/`, `include/` and `test/` finds no rule
execution using these five identifiers. Their only non-printer references
are empty members of `AllRewriteRules`, itself never used outside its
declaration. Active bitwise rewriting uses
`AndSimplify`, `OrSimplify` and `XorSimplify`; rotations use
`RotateLeftEliminate`/`RotateRightEliminate` instead.

There is no supported input that reaches these five rule implementations.
On the safe binary, simplifying `(bvand #x01 #x02)`, `(bvor #x01 #x02)`,
`(bvxor #x01 #x02)` and `((_ rotate_left 1) #b10)` produces `#b00000000`,
`#b00000011`, `#b00000011` and `#b01`, respectively, through the active rules.

`UdivEliminate` is likewise declared only in the rule enum, with no
specialization or callers anywhere in `src/`, `include/` or `test/`.
eikon omits it when porting the active operator-elimination rules.

The same audit of all five rule headers finds nine more identifiers with
no specializations or execution: `NegEliminate`, `OrEliminate`,
`XorEliminate`, `OrZero`, `OrOne`, `SltZero`, `DoubleNeg`, `NotConcat` and
`ConcatToMult`. Their exact names occur only in the enum, its printer and
the unused `AllRewriteRules` aggregate; searching the source, public headers
and tests finds no other references. eikon omits them too. Its enum now
contains every active specialization (122 rules plus `EmptyRule`) in the
source headers' order.

**Suggested change:** remove the five dead identifiers, their printer and
unused `AllRewriteRules` aggregate, the undefined `UdivEliminate`, and the
additional nine obsolete identifiers and their printer entries, and the
three aborting specializations, along
with the commented-out evaluation definitions. eikon omits them; its
incremental rule enum contains only implementations already ported. These
omissions change neither rule results nor answers on safe inputs.

## The BV rewrite-rule printer omits EvalUltBv

`EvalUltBv` is declared in
[theory_bv_rewrite_rules.h:92](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/bv/theory_bv_rewrite_rules.h#L92),
and has active `applies`/`apply` specializations in
[theory_bv_rewrite_rules_constant_evaluation.h:310-330](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/bv/theory_bv_rewrite_rules_constant_evaluation.h#L310-L330).
But the enum's `operator<<` has no case for it and reaches
[the default `Unreachable()`](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/bv/theory_bv_rewrite_rules.h#L321).

A program built against the pinned safe build, including that header and
executing `std::cout << theory::bv::EvalUltBv`, exits with SIGABRT and prints:

```text
Fatal failure within ... operator<<(std::ostream &, RewriteRuleId) ...
Unreachable code reached
```

This is observable when printing the internal enum; tracing is disabled in
the safe build, so its normal rewrite execution does not print the rule.

The same printer also omits `NegoEliminate` and `SdivoEliminate`, both of
which have active specializations in the operator-elimination header, and
`SltSelf` and `UltSelf`, which have active simplification specializations.
The equivalent program printing either identifier also exits with SIGABRT
at that default case; all four were checked against the safe build's objects.
Its [`UsuboEliminate` case](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/bv/theory_bv_rewrite_rules.h#L287)
also prints `SsuboEliminate`, conflating unsigned
and signed subtraction-overflow rules.

**Suggested change:** add the five missing cases, e.g.
`case EvalUltBv: out << "EvalUltBv"; return out;`.
Correct the `UsuboEliminate` case to print its own name as well. eikon prints
all six names and tests them. `compare-generated` applies this
correction when comparing the printer table; direct rule comparisons do
not print internal rule identifiers. No solver answer changes.

## Arithmetic safe approximation builds a null operand

The `ARITH_STRING_PRED_SAFE_APPROX` case of
[arith_rewriter.cpp:182-209](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/arith_rewriter.cpp#L182-L209)
checks only whether `findApprox(n[0], true)` differs from `n[0]`. Failure is
represented by a null node, which differs from every valid operand. For an
unconstrained integer `x`, applying the rule to `(>= x 0)` therefore attempts
to construct `GEQ(null, 0)` and the safe build's code crashes with SIGSEGV.
It should report that the rule does not apply.

`scripts/compare-nodes --arith-entail` builds the driver against the pinned
safe build and reproduces this in an isolated process. Its minimal driver
input is:

```text
RI arith
B approx_x I
Z 0
N GEQ 0 1
SE new -
SE safeguard 0 2
```

The first five operations finish; the sixth exits on signal 11 without
returning a node. This invokes the pinned `ArithRewriter::rewriteViaRule`
itself, with no changes to cvc5. `findApprox(x, true)` returns null, as its
failure contract requires
([arith_entail.cpp:301-311](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/strings/arith_entail.cpp#L301-L311)).

**Suggested change:** require `!approx.isNull() && approx != n[0]` before
constructing the result. eikon does this. The comparison expects the
reference process to crash and Rust to report `null:t nullchild:f`; native
tests also cover failure, unchanged approximations and successful ones.

## Recursive arithmetic entailment loops between nonlinear product forms

With an arithmetic rewriter and `recApprox = true`, checking whether an
unconstrained integer product is nonnegative can recurse until stack
overflow. The arithmetic rewriter uses `NONLINEAR_MULT(x, y)`; PolyNorm
reconstructs the same product with `MULT`. Consequently, the approximation
loop treats the representation change as an approximation. Its progress
check compares the polynomial form with the original rewritten form before
calling `check`, which invokes the rewriter and restores the original
`NONLINEAR_MULT`. The original cache entry is not installed until that
recursive call returns.

The relevant code is
[findApprox and findApproxInternal](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/strings/arith_entail.cpp#L301-L418),
and the progress check and recursive call are at
[arith_entail.cpp:576-592](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/strings/arith_entail.cpp#L576-L592).
The guard explicitly intends to avoid an infinite loop, but misses the
change made by the rewriter inside `check`.

The same comparison driver reproduces this in an isolated process:

```text
RI arith
B cycle_x I
B cycle_y I
N NONLINEAR_MULT 0 1
Z 0
N GEQ 2 3
SE pred r1 4 -
```

Here `r1` supplies the registered arithmetic rewriter and enables recursive
approximation. The first six operations finish; the last crashes with
SIGSEGV in the pinned safe build. No string theory rewriter is required.
Neither nonnegativity nor negativity follows for arbitrary `x` and `y`, so
failure is the appropriate result.

**Suggested change:** when recursive checking will use a rewriter, rewrite
the candidate approximation before comparing it with the original term;
return failure if rewriting restores the original. `check` would then
rewrite it again, so call `findApprox` on it instead, as `check` does after
rewriting. eikon does this before recursing. The comparison expects the reference crash and a null Rust
predicate result. A native regression repeats the check to cover both the
initial failure and the cached failure. Polynomial-only and simple checks
retain their existing normalization.

## Regular expression inclusion in a star forgets the intersection case

`RegExpEntail::regExpIncludes(r1, r2)` shows that `r1` includes an
intersection `r2` when `r1` includes one of its operands
([regexp_entail.cpp:941-953](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/strings/regexp_entail.cpp#L941-L953)).
If `r1` is a star, the next branch assigns `ret` again without looking at
what the first one found
([regexp_entail.cpp:954-967](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/strings/regexp_entail.cpp#L954-L967)).
It tests whether the body of `r1` includes `r2`, which usually fails, so
the inclusion is lost: `R*` is not shown to include `(re.inter R* S)`.

The rewriter asks for such an inclusion to find that an intersection with a
complement is empty. Here `x R y` includes `x (R ∩ S) y`, first with a
star for `R` and then with a union:

```smt2
(set-logic ALL)
(simplify (re.inter
  (re.comp (re.++ (str.to_re "x") (re.* (str.to_re "ab")) (str.to_re "y")))
  (re.++ (str.to_re "x")
         (re.inter (re.* (str.to_re "ab")) (re.++ (re.range "a" "c") (re.* (re.range "a" "c"))))
         (str.to_re "y"))))
(simplify (re.inter
  (re.comp (re.++ (str.to_re "x") (re.union (str.to_re "ab") (re.range "d" "e")) (str.to_re "y")))
  (re.++ (str.to_re "x")
         (re.inter (re.union (str.to_re "ab") (re.range "d" "e")) (re.++ (re.range "a" "c") (re.* (re.range "a" "c"))))
         (str.to_re "y"))))
```

The safe build returns the first intersection as it is, and rewrites the
second to `re.none`:

```text
(let ((_let_1 (str.to_re "y"))) (let ((_let_2 (re.range "a" "c"))) (let ((_let_3 (re.* (str.to_re "ab")))) (let ((_let_4 (str.to_re "x"))) (re.inter (re.comp (re.++ _let_4 _let_3 _let_1)) (re.++ _let_4 (re.inter _let_3 (re.++ _let_2 (re.* _let_2))) _let_1))))))
re.none
```

No answer is wrong, since `false` only means that the inclusion was not
shown; the rewriter and the regular expression solver miss a
simplification or a conflict. The union branch before has no such problem:
the intersection branch runs only if the union's has found nothing. The
proof checker needs no change, as `$str_re_includes_base` accepts the
inclusion if any of the cases holds.

**Suggested change:** keep what was found, by making the test of the star's
body `if (ret || r1[0].getKind() == Kind::REGEXP_ALLCHAR)`. eikon tries the
star only if nothing was found, which is the same.
`scripts/compare-nodes --regexp-entail` compares eikon both with cvc5's file
so changed, where every inclusion agrees, and with the file at the pin,
where eikon may show inclusions that cvc5 does not, but none the other way.

## The overlap rules take any term for a concatenation

`SequencesRewriter::rewriteViaOverlap` implements
`STR_OVERLAP_SPLIT_CTN`, `STR_OVERLAP_ENDPOINTS_CTN`,
`STR_OVERLAP_ENDPOINTS_INDEXOF` and `STR_OVERLAP_ENDPOINTS_REPLACE`, which
are about concatenations with a given number of children. It checks the
number, but not that the term is a concatenation
([sequences_rewriter.cpp:2070-2115](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/strings/sequences_rewriter.cpp#L2070-L2115)).
A `str.replace` and a `str.substr` have three children too, and a `str.at` has
two. With these the rules are wrong:

- `STR_OVERLAP_ENDPOINTS_CTN` rewrites

  ```smt2
  (str.contains (str.replace "A" s1 "B") (str.++ "C" s2 "D"))
  ```

  to `(str.contains s1 (str.++ "C" s2 "D"))`. With `s1` = `"CD"` and `s2` =
  `""`, the first is false and the second true.
- `STR_OVERLAP_SPLIT_CTN` on `(str.contains (str.substr s 3 i) "A")` asks
  `Word::hasOverlap` about the integer 3, which aborts
  ([word.cpp:410](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/strings/word.cpp#L410)):

  ```text
  Fatal failure within static bool cvc5::internal::theory::strings::Word::hasOverlap(TNode, TNode, bool) at .../src/theory/strings/word.cpp:410
  Unimplemented code encountered
  ```

- If the integer comes second, as with `(str.substr "C" i 3)` for the second
  argument of `STR_OVERLAP_ENDPOINTS_CTN`, the assertion that it is a string
  is compiled out, and `hasOverlap` reads the integer's value as a string
  ([word.cpp:380-384](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/strings/word.cpp#L380-L384)).
  One of our runs crashed in this way.

We called `rewriteViaRule` from a small program linked with the safe build.
We know of no input to the binary that shows this. The rewriter does not
register these rules, and the proof elaborator, the one caller besides the
proof checker, makes the concatenations itself
([macro_rewrite_elaborator.cpp:1377-1379](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/strings/macro_rewrite_elaborator.cpp#L1377-L1379)).
But the internal proof checker runs a `THEORY_REWRITE` step through the same
method, so it would accept a wrong step. The Eunoia signature is right: it
matches `str.++`.

**Suggested change:** test `n[0].getKind() != Kind::STRING_CONCAT` in all four
cases, and the same of `n[1]` in all but `STR_OVERLAP_SPLIT_CTN`. eikon does.
`scripts/compare-nodes --strings-rewriter` tests this before it calls cvc5's
rule, and also runs the first two examples on cvc5 as it is.

## Stripping endpoints reads a character of the empty string

`StringsEntail::stripConstantEndpoints` compares the components at the ends
of two concatenations. When the component of the first is `(str.from_int i)`,
that of the second is a string constant, and the first has more than one
component, it reads the first or last character of the constant to see
whether it is a digit
([strings_entail.cpp:642-658](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/strings/strings_entail.cpp#L642-L658)).
It asserts that the constant is not empty, which the safe build compiles out,
and for the empty string reads `tvec[0]` or `tvec[size() - 1]` of an empty
vector. A program linked with the safe build that calls

```c++
std::vector<Node> n1{x, (str.from_int i)}, n2{""}, nb, ne;
StringsEntail::stripConstantEndpoints(n1, n2, nb, ne, -1);
```

crashes:

```text
Segmentation fault (core dumped)
```

`MACRO_STR_STRIP_ENDPOINTS` gets there through
`rewriteViaMacroStrStripEndpoints`
([sequences_rewriter.cpp:1645-1729](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/strings/sequences_rewriter.cpp#L1645-L1729)),
for example on `(str.contains (str.++ x (str.from_int i)) "")`, which
strips from the end first because the pattern is a constant.
`scripts/compare-nodes --strings-rewriter` found it on
`(str.contains (str.++ s2 s1 "ABC" (str.to_lower s2) (str.from_int i2)) "")`.

We know of no input to the binary that shows this. The rewriter answers
`str.contains`, `str.indexof` and `str.replace` with an empty pattern before
it strips endpoints (for `str.contains`,
[sequences_rewriter.cpp:3035-3043](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/strings/sequences_rewriter.cpp#L3035-L3043)),
a rewritten concatenation has no empty component, and RARE proves those
rewrites (`str-contains-emp`, `str-indexof-find-emp`, `str-replace-empty`).
But proof reconstruction tries the rule on rewrites that RARE does not prove:
`BasicRewriteRCons::postProve` has `findRule` apply each rule registered for
`POST_DSL`, as this one is
([sequences_rewriter.cpp:90-91](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/strings/sequences_rewriter.cpp#L90-L91)),
to the left side
([basic_rewrite_rcons.cpp:113-134](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/rewriter/basic_rewrite_rcons.cpp#L113-L134),
[theory_rewriter.cpp:98-111](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/theory_rewriter.cpp#L98-L111)). And
the internal proof checker runs a `THEORY_REWRITE` step through the same
method.

**Suggested change:** the empty string has no first or last character, so
nothing follows from it: drop the assertion and test
`!tvec.empty() && !String::isDigit(tvec[i])`. The function then strips
nothing, as it already does for the empty string against a constant
component. eikon does. `scripts/compare-nodes --strings-rewriter` compiles
cvc5's function with this change, and checks that the pinned function still
crashes on the example.

## The evaluator takes the start of `str.indexof` modulo 2^32

`Evaluator::evalInternal` converts the start position of `str.indexof` to a
32-bit integer without comparing it with the length of the string
([evaluator.cpp:786-810](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/evaluator.cpp#L786-L810)),
so it evaluates `(str.indexof "B" "B" 4294967296)` as if the start were 0:
to 0, where the value is -1. The length is there, as `s_len`, but nothing
uses it; the cases of `str.substr`, `str.update` and `str.at` compare theirs.

The rewriter gets this right, and the evaluator is usually given terms that
have been rewritten, or is followed by it, so that the safe build's answer is
right for

```smt2
(set-logic QF_SLIA)
(assert (= (str.indexof "B" "B" 4294967296) 0))
(check-sat)
```

But its proof has a hole. With
`--dump-proofs --proof-granularity=dsl-rewrite`, the safe build prints
`unsat` and

```text
; WARNING: add trust step for TRUST_THEORY_REWRITE
; trust TRUST_THEORY_REWRITE
(step @p4 :rule trust :premises () :args ((= @t1 -1)))
```

where with 5 for 4294967296 it prints

```text
(step @p4 :rule evaluate :args (@t1))
```

The reconstruction evaluates the term without the rewriter, gets 0, and so
cannot use the rule `evaluate`. The internal proof checker, which uses the
same evaluator for that rule, would accept a step that proves the wrong
value.

**Suggested change:** return -1 if `i.strictlyNegative() || i > s_len`. A start
equal to the length stays with `String::find`, as the empty string occurs
there. eikon does this. `scripts/compare-nodes` links cvc5's side with the
suggested change, and `--evaluator` also runs the evaluator at the pin, and
expects it to differ for such a start only.

## Subsumption in an equality chain depends on which clause is older

The extended rewriter simplifies an equality of two clauses if the atoms of
one are among the other's: `x | y = ( x | y | z ) ---> ( x | y | ~z )`. It
finds such pairs with `SimpSubsumeTrie`, which returns the clauses added so
far whose atoms are a subset of the new one's. So smaller clauses must be
added first, as its comment says
([extended_rewrite.cpp:1163-1164](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/extended_rewrite.cpp#L1163-L1164)).
`extendedRewriteEqChain` sorts the clauses by their number of atoms for this,
in `atom_count`
([1366-1368](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/extended_rewrite.cpp#L1366-L1368)),
but then adds them in the order of `cstatus`, a `std::map` by node id
([1378-1392](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/extended_rewrite.cpp#L1378-L1392)).
Only the trace output uses `atom_count`. A larger clause that was made before
the smaller one is added before it, and the pair is missed.

`get-qe` applies the extended rewriter to its answer, and shows it. The two
inputs differ only in which disjunction is written first:

```smt2
(set-logic ALL)
(declare-const a Bool)
(declare-const b Bool)
(declare-const c Bool)
(get-qe (exists ((x Int)) (and (> x 0) (= (or a b) (or a b c)))))
```

```smt2
(set-logic ALL)
(declare-const a Bool)
(declare-const b Bool)
(declare-const c Bool)
(get-qe (exists ((x Int)) (and (> x 0) (= (or a b c) (or a b)))))
```

The safe build simplifies the first but not the second:

```text
(or a b (not c))
```

```text
(let ((_let_1 (not b))) (let ((_let_2 (not a))) (= (and _let_2 _let_1 (not c)) (and _let_2 _let_1))))
```

Both answers are right. But the extended rewriter is there to recognize
equivalent terms, so that SyGuS enumerates fewer, and here it depends on the
order in which terms happened to be made.

**Suggested change:** loop over `atom_count` instead of `cstatus`, testing
`cstatus[c]` for what has been eliminated, and sort it with
`std::stable_sort`, so that clauses with as many atoms stay in a fixed order.
eikon does this. `scripts/compare-nodes` links cvc5's side with the suggested
change, and `--extended-rewriter` also runs the code at the pin on the two
orders.

## Statistics stay at their first value after reset-assertions

A `ReferenceStat` refers to a value that its owner keeps. When it is destroyed,
it copies the value into the registry, as `d_committed`
([statistics_stats.h:142-149](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/util/statistics_stats.h#L142-L149),
[statistics_value.h:273-279](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/util/statistics_value.h#L273-L279)).
From then on the registry reports `d_committed`, "even if the reference is
still valid"
([203-206](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/util/statistics_value.h#L203-L206)),
and `set` does not clear it
([statistics_stats.h:123-132](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/util/statistics_stats.h#L123-L132)).

`reset-assertions` destroys the `PropEngine` and makes another, so that the
new SAT solver registers the same statistics again
([smt_solver.cpp:104-109](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/smt_solver.cpp#L104-L109)).
All that MiniSat counts is in `ReferenceStat`s
([minisat.cpp:339-356](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/minisat/minisat.cpp#L339-L356)),
which keep reporting the first solver:

```smt2
(set-logic QF_UF)
(declare-const a Bool)
(declare-const b Bool)
(declare-const c Bool)
(declare-const d Bool)
(declare-const e Bool)
(declare-const f Bool)
(assert (or a b))
(assert (or a (not b)))
(check-sat)
(reset-assertions)
(assert (or a b))
(assert (or c d))
(assert (or e f))
(assert (not (and a c)))
(assert (not (and a e)))
(assert (not (and c e)))
(assert (not (and b d)))
(assert (not (and b f)))
(assert (not (and d f)))
(check-sat)
```

With `--incremental --stats --stats-internal`, the safe build answers `sat` and
`unsat`, and prints, among others:

```text
sat::conflicts = 1
sat::decisions = 2
sat::propagations = 5
```

Those are the numbers of the first query. The second, in a file of its own,
takes 2 conflicts, 1 decision and 12 propagations. The larger the second query,
the more misleading the result: with six pigeons in five holes in place of
three in two, it takes 166 conflicts, and cvc5 still reports 1. Counters held
by the registry itself, such as `resource::spendResourceCalls`, go on counting
in both queries.

**Suggested change:** let `set` clear `d_committed`, in `ReferenceStat` and in
`SizeStat`, so that the statistic follows what it now refers to. That reports
the last solver. To report the sum, as the other counters do, the SAT solver
would have to count in `IntStat`s, or `set` keep the committed value to add to
it. eikon does the former.

## Popping a proof step leaves its symmetric conclusion in the uniqueness set

`ProofStepBuffer` can discard speculative proof steps. With `ensureUnique` and
`autoSym` enabled, adding a step records both its conclusion and its symmetric
(dis)equality. `popStep` removes only the original conclusion
([proof_step_buffer.cpp:99-121](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/proof/proof_step_buffer.cpp#L99-L121),
[144-156](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/proof/proof_step_buffer.cpp#L144-L156)).
The stale symmetric entry then rejects a step although the buffer is empty.

This reproducer uses cvc5's classes from the pinned safe build, where `xy` and
`yx` are the nodes `(= x y)` and `(= y x)` for distinct integer variables:

```cpp
ProofStepBuffer b(nullptr, true, true);
b.addStep(ProofRule::REFL, {}, {}, xy); // unchecked buffering, conclusion xy
b.popStep();
std::cout << b.addStep(ProofRule::REFL, {}, {}, yx)
          << " " << b.getNumSteps();
```

The output is `0 0`; it should be `1 1`. The rule and its arguments are
irrelevant here: `addStep` is explicitly the unchecked buffering interface.
The same failure occurs for disequalities. This matters to the safe string
and set proof reconstruction, which use unique theory proof buffers;
`TheoryProofStepBuffer::applyEqIntro` and `applyPredElim` call `popStep` when
abandoning a speculative result
([theory_proof_step_buffer.cpp:45-59](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/proof/theory_proof_step_buffer.cpp#L45-L59),
[126-138](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/proof/theory_proof_step_buffer.cpp#L126-L138)).

Remove the symmetric conclusion as well when popping, under the same
`d_autoSym` guard used for insertion. Since uniqueness excludes having both
orientations in separate buffered steps, neither entry can belong to another
remaining step. eikon makes that correction. `--proof-database` compares the
corrected implementation and separately checks the pinned failure.

## Buffered proof generation assigns a reversed conclusion to the original step

`BufferedProofGenerator::getProofFor` promises symmetry-aware lookup. If only
a step for `x = z` exists and `z = x` is requested, it finds the stored step
but calls `CDProof::addStep` with the requested conclusion and the original
rule, premises and arguments
([buffered_proof_generator.cpp:58-116](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/proof/buffered_proof_generator.cpp#L58-L116)).
With the default `proof-check=none`, this labels a step with a conclusion it
does not prove.

Using an initialized `Env` and its proof-node manager from the pinned safe
build, construct `xy = (= x y)`, `yz = (= y z)`, `xz = (= x z)` and
`zx = (= z x)`, then:

```cpp
context::Context ctx;
BufferedProofGenerator g(env, &ctx, false, true);
g.addStep(xz, ProofStep(ProofRule::TRANS, {xy, yz}, {}));
auto p = g.getProofFor(zx);
```

The returned node is `TRANS` with premises `xy`, `yz` and cached conclusion
`zx`. Replaying that step with cvc5's actual `UfProofRuleChecker` derives
`xz`, so it disagrees with `p->getResult()`. The comparison harness prints
`bgguard= rule:TRANS consistent:false`. This is a malformed internal proof;
this reproducer does not establish an incorrect SMT verdict.

Add the stored step using `it->first` as its conclusion, then return
`cdp.getProofFor(fact)` as before. `CDProof` will supply the required `SYMM`
step, and eager checking can check both steps against their actual conclusions.
eikon does this. Its result is `SYMM(TRANS(ASSUME(xy), ASSUME(yz)))`, concluding
`zx`; the harness replays its root with cvc5's UF checker and prints
`bgguard= rule:SYMM consistent:true`. `--proof-database` retains the original
implementation under a separate name and checks this difference explicitly.

## An eager conflict with premises is cached under a different conclusion

The rule-based overload of `EagerProofGenerator::mkTrustNode` mishandles
`isConflict=true` with nonempty `exp`
([eager_proof_generator.cpp:100-136](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/proof/eager_proof_generator.cpp#L100-L136)).
It labels the rule's step with `conc`, constructs a scoped proof of
`exp => conc`, then passes that scoped conclusion to the conflict wrapper.
The wrapper stores the proof under the negation of its actual conclusion.

With an initialized `Env` and proof-node manager from the pinned safe build,
default `proof-check=none`, and distinct Boolean nodes `p` and `q`:

```cpp
EagerProofGenerator g(env);
auto t = g.mkTrustNodeTrusted(p, TrustId::THEORY_LEMMA, {q}, {}, true);
std::cout << (t.toProofNode()->getResult() == t.getProven());
```

This prints `0`; the differential fixture prints
`eagerguard= consistent:false`. The returned proof concludes `(=> q p)`,
where the trust node claims `(not (=> q p))`. Its inner TRUST step also has
cached conclusion `p` while its arguments specify `(not p)`.

This is an internal proof-construction defect, not an established incorrect
SMT verdict. The current bitblast caller uses empty `exp`
([bv_solver_bitblast.cpp:263-266](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/bv/bv_solver_bitblast.cpp#L263-L266));
no solver caller of the affected combination was found.

Either reject that combination explicitly or construct the conflict it
describes: derive `not conc` from `exp`, combine it with `ASSUME conc` using
`CONTRA(ASSUME conc, proofOfNotConc)`, then close over `exp` followed by
`conc`. The resulting proof concludes `not(and exp conc)`, matching a
conflict trust node for `and exp conc`. eikon implements this construction.
`--proof-database` compares the corrected helper, checks its contradiction
with cvc5's actual Boolean rule checker, and separately retains the original
helper to reproduce the mismatch. Native regressions check closure and
matching conclusions in all four proof-check modes.

## Reparsing a logic name keeps old arithmetic settings

`setLogicString` clears the theory list but can keep old arithmetic flags.
On the pinned safe build, this prints `1 0` even though both objects describe
`QF_NRA`. [Logic reset](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/logic_info.cpp#L458-L474) · [NRA clause](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/logic_info.cpp#L667-L679)

```cpp
LogicInfo reused;
reused.setLogicString("QF_NRA");
reused.lock();
LogicInfo fresh("QF_NRA");
std::cout << reused.areTranscendentalsUsed() << ' '
          << fresh.areTranscendentalsUsed() << '\n';
```

Suggested change and eikon behavior. Parse into a fresh state and install it
after parsing succeeds.

## Disabling all theories unexpectedly locks the logic

`disableEverything` assigns from a constructor that locks the object. On the
pinned safe build, this prints `1`, then `enableTheory` throws
`IllegalArgumentException`. [Mutator](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/logic_info.cpp#L748-L753) · [Constructor](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/logic_info.cpp#L65-L80)

```cpp
LogicInfo logic;
logic.disableEverything();
std::cout << logic.isLocked() << '\n';
logic.enableTheory(theory::THEORY_UF);
```

Suggested change and eikon behavior. Leave the logic unlocked so the caller
can enable theories and then lock it.

## Theory disequality expansion misses false on the left

In an initialized eager proof environment, convert a `MERGED_THROUGH_TRANS`
`EqProof` with conclusion `(= false (= x y))` and assumption children
`(= x 1)` and `(= y 2)`. The pinned build aborts when checking `TRANS`,
because the two equalities do not form a chain. [Index calculation](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/uf/eq_proof.cpp#L543-L558)

Suggested change and eikon behavior. Use `1 - i` to locate the inner
equality, then orient the predicate equality before adding its proof steps.

## Reversed disequality substitution builds a mismatched TRANS step

In an eager proof environment, convert a `MERGED_THROUGH_TRANS` `EqProof`
for `d != c` with assumption children `a != b`, `a = e`, `e = c`, and
`b = d`. The pinned build aborts. `TRANS` derives `(= (= c d) false)`
while the requested step concludes `(= (= d c) false)`.
[Substitution retry](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/uf/eq_proof.cpp#L293-L314) · [Final step](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/uf/eq_proof.cpp#L484-L508)

Suggested change and eikon behavior. Compare the substituted equality with
the requested orientation and apply the predicate transform when they differ.

## A buffered equality-engine fact leaves helper steps open

In an eager proof environment, buffer two congruence steps that derive
`f(f(a)) = f(f(b))` via `f(a) = f(b)` from `a = b`. Assert the final equality
with `ProofEqEngine::assertFact` using the buffer and `a = b` as the reason.
The pinned build aborts in `explain` because it encounters the intermediate
equality as a free assumption. [Buffer registration](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/uf/proof_equality_engine.cpp#L137-L149) · [Lazy expansion](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/proof/lazy_proof.cpp#L142-L146)

Suggested change and eikon behavior. Assemble the buffer in a fact-local
proof before registering its generator.

## An unconditional equality-engine conflict has a different proof conclusion

Call `ProofEqEngine::assertConflict` with a zero-premise proof of `false`
such as a `TRUST` step with arguments `THEORY_LEMMA, false`. On the pinned
safe build the trust node says `(not true)` and its proof concludes `false`.
[Scope handling](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/uf/proof_equality_engine.cpp#L376-L393)

Suggested change and eikon behavior. Give an unconditional conflict an
explicit `true` scope, so the proof concludes `(not true)`.

## A refuting equality-engine lemma has a different proof conclusion

Call `ProofEqEngine::assertLemma` with conclusion `false`, the premise
`(not p)` for a Boolean variable `p`, the same premise as the only
`noExplain` literal, and a `TRUST` step. The pinned safe build returns a
lemma trust node proving `p`, but its proof concludes `(not (not p))`.
`ensureProofForFact` builds the lemma with `exp.negate()`, which removes the
negation, while `SCOPE` concludes `exp.notNode()`. With assertions enabled,
`EagerProofGenerator::setProofFor` would reject the mismatch; the safe build
stores the proof under the wrong formula.
[Lemma formula](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/uf/proof_equality_engine.cpp#L403-L406) · [Scope conclusion](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/proof/proof_node_manager.cpp#L283-L286) · [Negation](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/expr/node.h#L1230-L1236) · [Check](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/proof/eager_proof_generator.cpp#L33)

Answers are not affected: `p` is equivalent to `(not (not p))`, and without
proofs `mkLemmaExp` builds the lemma itself and never reaches this code. The
proof is affected. A `LazyCDProof` that links the lemma's generator, as a
consumer of the lemma does, gets only `(ASSUME p)`: `updateNode` refuses a
proof with a different result, and the lazy proof ignores the refusal. So
the lemma remains an open assumption of the final proof. In safe mode, the
only caller that passes `noExplain` literals with conclusion `false` is the
strings inference manager, for an inference concluding `false` that has
literals it does not explain. No SMT-LIB input reaching this case has been
found; the reproducer calls `ProofEqEngine` directly.
[No-proof lemma](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/theory_inference_manager.cpp#L336-L343) · [Result check](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/proof/proof_node_manager.cpp#L312-L315) · [Ignored refusal](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/proof/lazy_proof.cpp#L129-L134) · [Strings lemma](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/strings/inference_manager.cpp#L411) · [Strings conflict test](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/strings/infer_info.cpp#L49-L53)

Suggested change and eikon behavior. Build the lemma with `exp.notNode()`, so
it matches the conclusion of `SCOPE`; here the lemma is `(not (not p))`.

## A reflexive equality-engine fact leaks its premises

In an eager proof environment, with `b` not yet a term of the equality
engine, call `ProofEqEngine::assertFact` for `(= b b)` with a `TRUST` step
from the premise `(not p)`, then `ProofEqEngine::explain((= b b))`. The
pinned build aborts in `mkScope`: "Generated a proof that is not closed by
the scope: Free assumption: (not p_1)". `holds` is false while `b` has no
term, so the fact is registered as a lazy step of `d_proof`. `explainWithProof`
returns early for a reflexive equality and adds nothing, expecting `mkScope`
to close it by rewriting to `true`, as it does when no fact was asserted
(`explain((= a a))` gives `(=> true (= a a))` over `MACRO_SR_PRED_INTRO`).
Here the lazy proof expands the leaf with the fact's own proof instead, so
its premise becomes a free assumption that no explanation contains. The
same function's opening comment describes this hazard for other internal
facts.
[Assert fact](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/uf/proof_equality_engine.cpp#L48-L78) · [Holds](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/uf/proof_equality_engine.cpp#L473-L490) · [Hazard comment](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/uf/proof_equality_engine.cpp#L496-L500) · [Early return](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/uf/proof_equality_engine.cpp#L509-L512) · [Scope check](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/proof/proof_node_manager.cpp#L245-L246)

Answers are not affected without proofs. With proofs, a caller would have to
assert a reflexive equality as an internal fact, then explain it. Datatype
unification asserts `(= s t)` only when `s` and `t` are not already equal
([Unification](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/datatypes/theory_datatypes.cpp#L549-L554)).
Strings drops only inferences that conclude `true`
([Trivial test](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/strings/infer_info.cpp#L43-L47)).
Whether a strings inference can conclude a reflexive equality has not been
checked, and no SMT-LIB input reaching this case has been found. The
reproducer calls `ProofEqEngine` directly, and `scripts/compare-nodes
--equality-engine` reaches it with random facts.

Suggested change and eikon behavior. Justify a positive reflexive equality in
`explainWithProof` with a `REFL` step in `curr`, which the lazy proof uses
instead of a generator. `explain((= a a))` then has a `REFL` step under its
`true` scope.

## A theory's care graph points to a local of its caller

`Theory::getCareGraph(CareGraph* careGraph)` stores its argument in the
member `d_careGraph`, calls `computeCareGraph()`, and sets the member back
to null. The argument is a local of `CombinationCareGraph::combineTheories`.
`addCarePair` and `addCarePairArgs`, which `computeCareGraph` and its
overrides call, insert through the member.
[Member](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/theory.h#L814) ·
[getCareGraph](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/theory.cpp#L497-L506) ·
[addCarePair](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/theory.cpp#L423-L450) ·
[Caller](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/combination_care_graph.cpp#L37-L44)

So the member is an argument in disguise. Outside `getCareGraph` it is null,
and only an assertion, absent from production builds, keeps a call to
`addCarePair` from dereferencing it. No caller makes one today, so nothing
goes wrong and no input shows it. But every other pointer among the theory
engine's components points to its holder's owner or to another object of
that owner (`TheoryEngine::d_propEngine`); this one points into a caller's
stack frame, which a port to a language that checks lifetimes cannot keep
as a link.

Suggested change and eikon behavior. Let the theory own the graph it fills:
`CareGraph d_careGraph;` in place of the pointer, and in `getCareGraph`

```cpp
d_careGraph.clear();
computeCareGraph();
careGraph->insert(d_careGraph.begin(), d_careGraph.end());
```

`addCarePair` inserts into `d_careGraph` as before, without the assertion.
The caller gets the same pairs, in a set, which has no order of insertion to
keep; a `CarePair` holds `TNode`s, so no node lives longer. Only theory.h and
theory.cpp change. eikon makes this change
([src/theory/theory.rs](../src/theory/theory.rs)).


## The builtin proof checker reads other constants as Booleans

`MACRO_SR_PRED_INTRO` proves its argument `F` when `F`, substituted and
rewritten, rewrites to `true`. Its checker tests the result with
`res.isConst() && res.getConst<bool>()` and never asks whether `F` is a
formula. When `F` is an integer term that rewrites to a constant, the check
reads the integer's value as a `bool`: `getConst<T>` reinterprets the
constant's payload as a `T`, with the kind check commented out. Checking the
steps `MACRO_SR_PRED_INTRO` with argument `(+ 1 2)`, `(+ 0 0)`, `1` or `0`
with the pinned checker (`ProofChecker::checkDebug`, as `scripts/compare-nodes
--equality-engine` calls it) concludes each of them, an integer as a proven
fact. `SCOPE` reads its premise the same way, to tell whether it is `false`.
[MACRO_SR_PRED_INTRO](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/builtin/proof_checker.cpp#L348-L377) ·
[SCOPE](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/builtin/proof_checker.cpp#L227-L232) ·
[getConst](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/expr/mkmetakind.py#L126-L135)

cvc5 makes these steps itself, with formulas, so no input shows this, and
answers do not change. But the checker exists to reject a wrong step, and
here it accepts one by reading memory of another type, which is undefined
behaviour. `MACRO_SR_PRED_TRANSFORM` and `TRUST_THEORY_REWRITE` assert that
their argument is a formula; `MACRO_SR_PRED_INTRO` does not.

Suggested change and eikon behavior. Read a constant as a Boolean only if it
is one: in `MACRO_SR_PRED_INTRO`,

```cpp
if (!res.isConst() || !res.getType().isBoolean() || !res.getConst<bool>())
```

and in `SCOPE`, `children[0].isConst() && children[0].getType().isBoolean()
&& !children[0].getConst<bool>()`. eikon's checker does this; the pinned and
corrected checkers agree on every step whose terms are formulas.

## Quantifier proof steps can capture variables

The internal checker uses a syntactic simultaneous substitution for
`INSTANTIATE` and `ALPHA_EQUIV`. The pinned `checkDebug` accepts these two
steps, covered by `scripts/compare-nodes --equality-engine`.

- Instantiating `forall x. exists y. x != y` at a free occurrence of the
  bound-variable node `y` concludes `exists y. y != y`. Over integers, the
  premise is true and the conclusion is false. The inner binder captured
  the instantiation argument.
  [Instantiation checker](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/proof_checker.cpp#L73-L96)
- Renaming `x` to `y` in `forall x. x = y`, where `y` occurs free, produces
  `forall y. y = y`. The first formula is false over integers and the
  second is true. The rule's API description already notes the missing
  check for free occurrences of the renaming targets.
  [Alpha-equivalence checker](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/proof_checker.cpp#L98-L129) · [Rule contract](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/include/cvc5/cvc5_proof_rule.h#L1555-L1570)

Check argument sorts and scoping before substituting. eikon rejects an
instantiation if its raw substitution would cross a shadowing binder or
capture an argument's free variable. For alpha equivalence, it checks the
renaming's sorts, that changed variables occur only bound, and that their
new names are fresh in the formula. CPC already enforces the analogous
side conditions when checking printed proofs.
[CPC rules](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/proofs/eo/cpc/rules/Quantifiers.eo#L5-L32) · [CPC renaming rule](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/proofs/eo/cpc/rules/Quantifiers.eo#L115-L135) · [CPC binder handling](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/proofs/eo/cpc/programs/Quantifiers.eo#L96-L126)

## Proof merging can make a node its own child

Give `ProofNodeUpdater` a proof of `(= p p)` by `REFL` and enable merging.
Have its post-visit callback replace the root with an empty `SCOPE` around a
separate `REFL` proof of the same fact. The empty scope preserves the
conclusion. With eager proof checking, the pinned safe build aborts with
`attempting to make cyclic proof!` while updating the `SCOPE` step.

`runFinalize` registers the current node as the representative for its
conclusion before it looks up replacement children. The lookup for the
new child finds that same representative and inserts a self-edge.
[Representative insertion](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/proof/proof_node_updater.cpp#L444-L459) · [Child replacement](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/proof/proof_node_updater.cpp#L478-L513) · [Cycle check](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/proof/proof_node_manager.cpp#L396-L419)

**Suggested change**

Keep the existing child when the representative is the node being finalized.
eikon uses this guard. `--proof-database` compares the repaired replacement
under eager checking.

## A symmetry step is its own premise

In the case of several variables, `ensureProofMacroQuantVarElimIneq` proves
`(= HY H')` by `QUANT_MERGE_PRENEX` and then wants the symmetric equality
`(= H' HY)`. It reassigns `equiv` before it adds the `SYMM` step, so the
step names its own conclusion as its premise:

```cpp
equiv = bcLhs.eqNode(bcLhsm);
cdp->addTheoryRewriteStep(equiv, ProofRewriteRule::QUANT_MERGE_PRENEX);
equiv = bcLhsm.eqNode(bcLhs);
cdp->addStep(equiv, ProofRule::SYMM, {equiv}, {});
```

[basic_rewrite_rcons.cpp:1284-1288](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/rewriter/basic_rewrite_rcons.cpp#L1284-L1288)

No input shows it at the pin. A `CDProof` adds symmetry by default
([proof.h:148](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/proof/proof.h#L148)),
so `addStep` first finds `(= H' HY)` as the symmetric form of the rewrite
step. That proof is not an assumption, so `addStep` adds nothing
([proof.cpp:141-149](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/proof/proof.cpp#L141-L149)).
Without automatic symmetry, the conclusion would rest on an assumption of
itself.

**Suggested change**

Keep the rewrite step's equality for the premise, as in
`ensureProofMacroQuantVarElimEq`:

```cpp
Node equivs = bcLhsm.eqNode(bcLhs);
cdp->addStep(equivs, ProofRule::SYMM, {equiv}, {});
```

eikon does this. Its proofs are the same, since the step is never added.

## The cardinality extension's options have no effect in safe mode

UF's cardinality extension reads three regular options: `--uf-ss` (its
mode), `--uf-ss-fair` and `--uf-ss-abort-card`
([uf_options.toml:14-45](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/options/uf_options.toml#L14-L45)). They act
only through the extension, and TheoryUF makes the extension only with finite
model finding
([theory_uf.cpp:112-119](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/uf/theory_uf.cpp#L112-L119)). In
safe mode, finite model finding comes only from `--finite-model-find`, itself
a regular option. Its other sources are refused: `--fmf-fun` is expert, and
logics with cardinality constraints are refused
([set_defaults.cpp:1552-1559](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/set_defaults.cpp#L1552-L1559),
[1617-1621](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/set_defaults.cpp#L1617-L1621)). Safe mode allows one
regular option, so none of the three can be given with it:

```smt2
(set-logic UF)
(declare-sort U 0)
(declare-fun a () U)
(declare-fun b () U)
(assert (forall ((x U)) (or (= x a) (= x b))))
(check-sat)
```

```
$ cvc5 --finite-model-find in.smt2
sat
$ cvc5 --finite-model-find --uf-ss=no-minimal in.smt2
(error "Fatal error in option parsing: cannot set two regular options (finite-model-find and uf-ss) in safe mode.")
$ cvc5 --uf-ss=no-minimal in.smt2
unknown
```

`--no-uf-ss-fair` and `--uf-ss-abort-card=1` behave the same way. Alone,
each option is accepted and changes nothing. So the code for their
non-default values, in
[cardinality_extension.cpp](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/uf/cardinality_extension.cpp)
(lines 595, 797, 1024-1031, 1445-1446, 1551, 1662-1741, 1781 and
1902-1903), is not reachable in safe mode. The same holds for TheoryUF's test of `--uf-ss=none`
([theory_uf.cpp:77-78](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/uf/theory_uf.cpp#L77-L78)).

**Suggested change**

Make the three options expert, as other options without effect in safe
mode are. Alternatively, let a sub-option of `--finite-model-find` be given
with it.

eikon keeps the options, since safe mode accepts them. It leaves out the
branches for their other values: both decision strategies are always made,
the `no-minimal` splitting is gone, and the cardinality bound is not
checked.

## CNF conversion can look up an unmapped nested negation

Call `CnfStream::convertAndAssert` with `(or (not (not p)) q)` on a fresh
stream. The pinned safe build segfaults before it submits the disjunction to
the SAT solver. The `NOT` branch in `toCNF` checks its child's mapping and
assumes the current term was mapped at the same time. Allocating `p` only
adds reverse polarity for `(not p)`, leaving `(not (not p))` unmapped.
[Pair insertion](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/cnf_stream.cpp#L179-L205) · [NOT branch and lookup](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/cnf_stream.cpp#L536-L563)

Give an unmapped `NOT` the complement of its child's literal when finishing
its visit. `ensureLiteral` should also cache the requested negated term if
it stripped the outer `NOT` and the term still lacks a mapping. eikon uses
the existing SAT variable and submits the same clause as for `(or p q)`.

## Lazy CNF reverse mapping can retain an expired term

On a stream with the `INTERNAL` policy, call `ensureLiteral` twice on
`(not p)`. In the pinned safe build `getNode(getLiteral(p))` prints
`(not (not p))` and compares unequal to `p`. The second call fills the
reverse cache by applying `notNode()` to `(not p)`. The double negation is
absent from the owning forward cache, so the reverse `TNode` has no owning
reference once the temporary is released.
[Reverse mapping](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/cnf_stream.cpp#L107-L134)

Use `negate()` to remove an outer `NOT` when computing the complement. eikon
returns `p`, which the forward cache owns.

## CNF proof post-processing re-enters imported proofs

Register a lazy CNF proof of `p` by `NOT_NOT_ELIM` from `(not (not p))`.
Also register a CNF proof of `(not (not p))` by `NOT_NOT_ELIM` from four
negations of `p`. Run `prop::ProofPostprocess` twice on the same SAT leaf
`(ASSUME p)`. After the first run its child is `ASSUME`, the premise of the
imported proof. After the second run the pinned safe build changes that child
to `NOT_NOT_ELIM`. This also mutates the shared premise of the external proof.

The callback blocks the CNF proof returned by the database. The updater copies
its step into the existing SAT proof node, which has a different identity and
remains eligible for traversal on the next run.
[Blocking in the callback](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/proof_post_processor.cpp#L79-L109) · [In-place proof update](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/proof/proof_node_updater.cpp#L385-L399)

**Suggested change**

Block the updated SAT node as well as the imported proof whenever the callback
installs a step. eikon does this in the active user context. The
`--proof-database` comparison exercises the two passes and checks both outcomes.

The pinned build does not reach this. `PropPfManager::getProof`, the only
caller of `ProofPostprocess::process`, clones the SAT proof before each run.
With `isBlocked` instrumented, 107 incremental and proof-producing inputs
never found a blocked node.
[Clone before processing](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/prop_proof_manager.cpp#L274-L280)
The defect appears once a caller processes the same proof twice. eikon's
`PropPfManager` clones as cvc5 does
([src/prop/prop_proof_manager.rs](../src/prop/prop_proof_manager.rs)).

## Illegal assertions can pass a second check

In the pinned safe build, create an `Assertions` store in `QF_AUFLIA`, assert
`(= a ((as const (Array Int Int)) 0))`, and call `IllegalChecker::checkAssertions`
twice on that store, catching the first exception. The first call rejects
`STORE_ALL`. The second accepts the same assertion. The same happens if the
store defines `f` as the identity function and asserts `(= f g)` for another
function `g`. The first call rejects a defined function used as an equality
operand, and the second returns successfully. Both cases are exercised by
`scripts/compare-nodes --equality-engine` using the internal assertion store.

`checkInternal` caches a parent before exploring its children, and
`checkFunctionTerms` caches a term before testing its operands. A failed
check leaves those entries in the user context. Retrying then skips the
cached terms. eikon keeps new entries local to each traversal and publishes
them only on success, so either input is rejected on each attempt.
[Kind traversal](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/illegal_checker.cpp#L276-L306) · [Function traversal](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/illegal_checker.cpp#L238-L274)

## MiniSat can lose a root conflict when its budget expires

In the pinned safe build, take the internal `Minisat::Solver` with a Boolean
theory proxy and SAT proofs disabled. Allocate `p` and `q`, add the four
clauses `(p or q)`, `(p or not q)`, `(not p or q)`, and `(not p or not q)`,
then call `setConfBudget(2)` and `solveLimited` with no assumptions. Both
variables use the default phases. The call returns `l_Undef`. Now call
unrestricted `solve()` on the same instance with no changes. It returns
`l_True` with `p = q = true`, which violates the fourth clause.

The second conflict is at decision level zero. [`Solver::search` returns
`l_False`](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/minisat/core/Solver.cc#L1497-L1514),
but the last budget check in [`Solver::solve_`](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/minisat/core/Solver.cc#L1758-L1787)
changes the result to `l_Undef` before setting `ok` to false. Propagation
has already drained the root queue, so the retry skips the conflicting
clause. Record the root conflict before applying the budget to the result.
eikon records it as soon as it is found, returns unknown for the limited
call, and keeps the conflict for the next call.

In a run, nothing sets a conflict or propagation budget:
`MinisatSatSolver::solve(unsigned long&)`, the only caller of
`setConfBudget`, has no caller itself ("Code that nothing reaches"). So the
budget check fails only when a resource limit or an interrupt sets
`asynch_interrupt`, through `spendResource` in `withinBudget`. With
`--rlimit-per` from 1 to 80 on a small unsatisfiable input, we did not get a
wrong answer.
[`withinBudget`](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/minisat/core/Solver.cc#L2164-L2174)

## MiniSat reports a decision after backtracking over it

In the pinned safe build, use `Minisat::Solver` with an internal decision
strategy and a Boolean theory proxy. Allocate `p`, propagate the root trail,
call `newDecisionLevel()`, then `enqueue(mkLit(p))`. `isDecision(p)` returns
true. After `cancelUntil(0)`, `value(mkLit(p))` returns `l_Undef` and
`isDecision(p)` still returns true.

[`Solver::cancelUntil`](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/minisat/core/Solver.cc#L685-L712)
clears the assignment and trail index but retains the old decision level.
[`Solver::isDecision`](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/minisat/core/Solver.h#L640-L646)
checks the retained level and reason. Require a live assignment in
`isDecision`. eikon clears the assignment level and reason on backtrack,
so the query returns false for a variable removed from the trail.

## A theory explanation keeps the literals it means to drop

Run the pinned safe build, with `--incremental --sat-solver=minisat
--decision=internal --simplification=none`, on

```
(set-logic QF_UF)
(declare-sort U 0)
(declare-const a U)
(declare-const b U)
(declare-const c U)
(declare-const y Bool)
(declare-const s0 Bool) (declare-const s1 Bool) (declare-const s2 Bool)
(declare-const s3 Bool) (declare-const s4 Bool) (declare-const s5 Bool)
(declare-const s6 Bool) (declare-const s7 Bool)
(assert (or (= a c) (= b c) (not y)))
(assert (= a b))
(assert (or (= b c) y))
(assert (or s0 s1 s2 s3 s4 s5 s6 s7))
(check-sat)
```

The answer is `sat`. MiniSat first decides `(not (= a c))`, and UF
propagates `(not (= b c))` from `(= a b)`, which is fixed at level 0 and
user level 0. The third assertion then propagates `y`, and the first
becomes false. Conflict analysis needs
the reason for `(not (= b c))`, so `Solver::reason` makes a clause from UF's
explanation. We read MiniSat's clauses after `check-sat`, through a driver
that links the safe build's objects. The padding clause keeps `simplify`
from deleting the reason, which is satisfied by then. The only removable
clause is the reason:

```
(not (= b c)) (= a c) (not (= a b))
```

The loop that builds it means to leave out literals fixed at the root
("Ignore zero level literals"). A misplaced parenthesis makes the test
`user_level(var(explanation[i]) == 0)`, the user level of variable 0 or
1. These are `varTrue` and `varFalse`, whose user level is always 0, so the
test never holds and every root literal stays.
[The test](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/minisat/core/Solver.cc#L358-L363) · [The same filter in `addClause_`](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/minisat/core/Solver.cc#L428-L441)

The answers are right either way. The clause is only longer than meant. But
correcting the parenthesis alone would drop these literals with proofs and
unsat cores too. `addClause_` drops root-false literals only when neither is
on. With proofs, `PropPfManager::notifyExplainedPropagation` registers the
explanation's clause with every premise, "as it will be saved in the SAT
solver".
[Registered clause](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/prop_proof_manager.cpp#L497-L531)

**Suggested change**

Delete the test, which keeps today's behaviour. If dropping the literals
is wanted, write `user_level(var(explanation[i])) == 0` and add the guard of
`addClause_`, `!options().smt.produceUnsatCores && !needProof()`. That
changes the search, and so the models, on some inputs. eikon keeps the
literals, as the binary does (`Solver::resolveReason`).

## MiniSat writes its progress table to standard output

Run the pinned safe build with `--incremental -v` on

```
(set-logic QF_UF)
(declare-const p Bool)
(assert p)
(check-sat)
(push 1)
(assert (not p))
(check-sat)
(pop 1)
```

Standard output, with standard error discarded, is

```
============================[ Search Statistics ]==============================
| Conflicts |          ORIGINAL         |          LEARNT          | Progress |
|           |    Vars  Clauses Literals |    Limit  Clauses Lit/Cl |          |
===============================================================================
===============================================================================
sat
unsat
```

The same happens with `--sat-solver=minisat` without `--incremental`.
`MinisatSatSolver::setupOptions` sets MiniSat's verbosity to 1 for any
`--verbosity` above 0. `Solver::solve_` and `Solver::search` then print with
`printf`, to standard output, where the responses go. cvc5's own verbose
messages go to `Env::verbose`, which writes to the error stream. A client
that reads the responses gets the table first.
[Verbosity](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/minisat/minisat.cpp#L148-L153) · [Header and footer](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/minisat/core/Solver.cc#L1752-L1774) · [Progress lines](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/minisat/core/Solver.cc#L1568-L1586) · [`Env::verbose`](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/env.cpp#L187-L194)

**Suggested change**

Write the table to `verbose(1)`, or leave it out. `SimpSolver` prints in
the same way. eikon does not print it. Verbose output is not compared,
and eikon writes nothing of MiniSat's to standard output.

## MiniSat keeps queued lemmas across a user pop

While MiniSat searches, `addClause_` queues each new clause in `lemmas`,
and `updateLemmas` adds the queue at the next `propagate`. A restart can
leave lemmas in the queue. It backtracks to level 0, which reregisters
literals with the theories, and notifies the restart. Then `solve_` stops if
the budget is spent. `Solver::pop` removes the popped level's clauses and
variables (`resizeVars`) but not the queue. A lemma queued during a
`check-sat` can then refer to variables that no longer exist, and
`updateLemmas` adds it at the next solve.
[Queue](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/minisat/core/Solver.cc#L450-L463) · [Restart](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/minisat/core/Solver.cc#L1618-L1628) · [Budget](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/minisat/core/Solver.cc#L1761-L1767) · [`Solver::pop`](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/minisat/core/Solver.cc#L1944-L1994) · [`updateLemmas`](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/minisat/core/Solver.cc#L1996-L2140)

We found no input that reaches this in the safe build, but
[cvc5 issue #13345](https://github.com/cvc5/cvc5/issues/13345) reports one:
after `check-sat-assuming` is cut off by `--tlimit-per`, with
`--incremental --produce-unsat-assumptions`, the next `check-sat` corrupts
the heap in release builds, and fails `var(p) < nVars()` in debug builds.
[Pull request #13347](https://github.com/cvc5/cvc5/pull/13347) (open)
takes the second change suggested below: it empties the queue before
`solve_` returns, by adding the lemmas still queued, at level zero. Only
arithmetic implements
`notifyRestart`, and it sends no lemma. The lemmas a theory sends
when a term is preregistered (strings' `RE_EQ_ELIM` equivalence and constant
sequence purification, sets' `set.choose` axiom, quantifier preregistration)
are cached for the user context. Reregistration after a backtrack sends
them again, and the cache drops them. Any theory that sends a fresh lemma
from `preRegisterTerm` or `notifyRestart` would reach it.
[`notifyBacktrack`](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/theory_preregistrar.cpp#L87-L121) · [`notifyRestart`](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/linear/theory_arith_private.cpp#L4777-L4789) · [Lemma cache](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/theory_inference_manager.cpp#L561-L570)

To show what follows, we drove the safe build's objects from C++. We set
MiniSat's `minisat_busy` around one `addClause_` call, as the restart
leaves it, with options `incremental`, `sat-solver=minisat` and
`simplification=none`:

```
(set-logic QF_UF)
(declare-const a Bool) (declare-const b Bool)
(assert (or a b))
(check-sat)
(push 1)
(declare-const p Bool) (declare-const q Bool)
(assert (or p q))
(check-sat)
; reset the trail, then queue (or (not p) (not q)) while busy
(pop 1)
(push 1)
(declare-const r Bool) (declare-const t Bool)
(assert (and r t))
(check-sat)
```

It printed, with variables numbered as in MiniSat (`@` gives the level):

```
before pop: 6 variables, 1 queued lemma over variables 4 and 5
after pop: 4 variables, 1 queued lemma over variables 4 5
sat
trail: 0@0 -1@0 4@0 -5@0 5@0 -2@1 3@1
r is variable 4, t is variable 5
removable clause: -5 -4
```

After the pop, `r` takes variable 4. Adding the unit `r` runs
`propagate`, which first adds the queued lemma. Variable 5 does not exist
yet, but the lemma propagates `(not 5)`. `uncheckedEnqueue` writes past the
end of `assigns`, since `vec::operator[]` checks no bounds. `t` then takes
variable 5, `newVar` resets its value, and the unit `t` goes on the trail.
The trail holds both `t` and `(not t)` at level 0. The lemma about `p` and
`q` stays as the clause `(or (not r) (not t))`. The answer `sat` happens to
be right.
[`vec::operator[]`](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/minisat/mtl/Vec.h#L124-L125)

**Suggested change**

In `Solver::pop`, drop the queued lemmas that mention a variable the pop
removes. They were sent in the popped user context, whose lemma caches are
popped too, so a theory sends again any lemma that still matters. Or, if
the queue is meant to be empty there, assert it and empty it before
`solve_` returns. eikon drops the queued lemmas whose clause level is above
the popped level, which include every one that mentions a removed
variable (`Solver::pop`).

## A parametric constructor clashes with its own ascription

`utils::checkClash` decides that two constructor applications clash when
their operators are different nodes. A constructor of a parametric datatype
can appear bare or with a type ascription. Rewriting adds the ascription
before it compares (`DatatypesRewriter::preRewrite`), but the proof rewrite
rules that call `checkClash` get terms as they are. We built, with the API of
the safe build,

```
(declare-datatypes ((P 1)) ((par (X) ((nil) (cons (hd X) (tl (P X)))))))
(declare-const i Int)
(declare-const d (P Int))
(= (cons i d) ((as cons (P Int)) i d))
```

where the first `cons` is the bare constructor (`getTerm`) and the second
the instantiated one (`getInstantiatedTerm`). We then called
`Rewriter::rewriteViaRule` from a driver linked with the safe build's
objects. It printed:

```
simplify: true
macro-dt-cons-eq: false
dt-cons-eq-clash: false
dt-cons-eq: null
```

The equality is true, but `MACRO_DT_CONS_EQ` and `DT_CONS_EQ_CLASH` rewrite
it to `false`. The proof checker accepts a `THEORY_REWRITE` step whenever
`rewriteViaRule` gives its right-hand side. The steps are reached from
proof reconstruction (`BasicRewriteRCons`, `RewriteDbProofCons`), datatype
inference proofs, and `TheoryDatatypes::ppStaticRewrite`. On the binary,
inputs arrive rewritten. We found none that answers wrongly or prints such
a step (`(= (cons i d) ((as cons (P Int)) j d))` is `sat`, with and without
`--simplification=none`, `--produce-proofs` and `--incremental`).
eikon's daily comparison found it, with seed 20261213 of
`--datatypes-rewriter`. That comparison checks that each rewrite keeps the
value of a term, using cvc5's own answers.
[`checkClash`](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/datatypes/theory_datatypes_utils.cpp#L200-L244) · [Ascription](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/datatypes/datatypes_rewriter.cpp#L580-L610) · [The rules](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/datatypes/datatypes_rewriter.cpp#L142-L203) · [Checker](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/builtin/proof_checker.cpp#L517-L535) · [`ppStaticRewrite`](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/datatypes/theory_datatypes.cpp#L450-L462)

**Suggested change**

Compare constructors, not operator nodes:
`if (indexOf(n1.getOperator()) != indexOf(n2.getOperator()))`. Both terms
have the same type, and `DType::indexOf` looks through an ascription. On
rewritten terms, which always carry the ascription, nothing changes.
`DT_CONS_EQ` has the same operator test and returns null for such a pair,
which only loses a rewrite. eikon compares the indices, and the comparison
links cvc5 with this change (`scripts/compare-nodes`, `CORRECTED`).

## A SyGuS assertion of an equality skips the free-variable check

Run the pinned safe build on this SyGuS file:

```
(set-logic LIA)
(synth-fun f ((y Int)) Int)
(declare-var x Int)
(assert (= x 0))
(constraint (= (f x) x))
(check-synth)
```

It prints `(define-fun f ((y Int)) Int 0)`. That is not a solution: the
constraint holds for every `x`, and `x` is not fixed by `(assert (= x 0))`.
With `(assert (= 0 x))`, with `(assert (> x 0))`, or with `--incremental`,
it prints `(error "Cannot process assertion with free variable. Perhaps you
meant `constraint` instead of `assert`?")`. With `(assert (= x 1))` and
`(assert (= x 2))` it prints `infeasible`, although `f(y) = y` is a
solution.

Outside incremental mode, `Assertions::addFormula` treats an equality whose
left side is a variable as a possible definition. If it is not one, it
returns early. That return skips the free-variable check at the end of the
function, which is what refuses `assert` over a `declare-var`. The
assertion stays in the list, and the variable is solved for as if it were a
constant.
[Shortcut](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/assertions.cpp#L121-L134) · [Free-variable check](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/assertions.cpp#L262-L288)

**Suggested change**

Run the free-variable check before that early return. Do not move the whole
check ahead of the shortcut: a SyGuS `define-fun` may use a `declare-var`,
which the substitution then replaces, and the safe build accepts that
today. eikon checks before returning (`Assertions::addFormula`). It keeps
only the message for assertions: every definition becomes a substitution,
so the message for a definition with a free variable cannot be reached.

## Safe mode checks the assertions before global definitions join them

Run the pinned safe build with `--global-declarations` on

```
(set-logic ALL)
(declare-const x Real)
(define-fun g () Real (exp x))
(assert (distinct g g))
(check-sat)
```

It prints `unsat`. Without the option it prints `(error "Logic restricted in
safe mode. Cannot handle assertion with term of kind exp in this
configuration.")`. With `(define-fun g () Int (int.pow2 y))` and
`(assert (= x g))` it prints `sat`. With an array constant in a definition,
and with `--incremental`, the first `check-sat` answers `unsat` and the
second refuses the same input (`STORE_ALL`).

`SmtDriver::checkSat` calls `IllegalChecker::checkAssertions` after setting
the assumptions. Global definitions enter the assertion list later, in
`Assertions::refresh`, which `getNextAssertionsInternal` calls when
preprocessing starts. The checker covers only the assertions it has not
seen, counted before the refresh. The next `check-sat` sees the definitions.
`SmtDriver::refreshAssertions` preprocesses without any check. It serves
`get-timeout-core`, `get-interpolant`, `get-abduct`, `simplify` with
substitutions, and `push`:

```
(set-logic ALL)
(set-option :produce-unsat-cores true)
(declare-const x Int)
(assert (! (= x (int.pow2 3)) :named A1))
(assert (! (= x 9) :named A2))
(get-timeout-core)
```

prints `unsat` and the core `(A1 A2)`, where `check-sat` refuses the input.
Through these paths, the hints of "Safe-mode errors suggest options that
safe mode refuses" are printed. That entry says `IllegalChecker` prevents
them: `(define-fun g () Int (int.pow2 y))` with `(assert (> g 5))` under
`--global-declarations` prints `... not available in this configuration,
try --arith-exp.`
[Check](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/smt_driver.cpp#L60-L67) · [Refresh](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/smt_driver.cpp#L198-L215) · [Global definitions](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/assertions.cpp#L50-L61) · [Checked range](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/illegal_checker.cpp#L178-L236)

**Suggested change**, which eikon makes
([src/smt/smt_driver.rs](../src/smt/smt_driver.rs)): call the checker after
`refresh`, in `getNextAssertionsInternal`, so that `refreshAssertions`
checks too:

```cpp
void SmtDriver::getNextAssertionsInternal(preprocessing::AssertionPipeline& ap)
{
  ap.clear();
  // must first refresh the assertions, in the case global declarations is true
  Assertions& as = d_smt.getAssertions();
  as.refresh();
  // the assertions are now finalized, we call the illegal checker to verify
  // that any new assertions are legal
  d_illegalChecker.checkAssertions(as);
  // get the next assertions based on the implementation of this driver
  getNextAssertions(ap);
}
```

and drop the call in `checkSat`.

What eikon does: the suggested change. It refuses the inputs above, with
or without `--global-declarations`, and `get-timeout-core` refuses the
input with `int.pow2`.

## `simplify` and `get-value` accept operators safe mode refuses

`IllegalChecker` sees only assertions. In the pinned safe build,
`(simplify (^ 2 3))` prints `(^ 2 3)`. Terms with `exp`, `sqrt`, `sin`,
`(_ iand 4)`, `match`, `rel.transpose` and `set.card` also come back
unchanged. After
`(check-sat)` with `:produce-models`,
`(get-value ((^ 2 3) ((_ iand 4) 3 5) (int.log2 8)))` prints
`(((^ 2 3) (^ 2 3)) (((_ iand 4) 3 5) ((_ iand 4) 3 5)) ((int.log2 8) 3))`.
The first two are not values. With `S` a `(Set Int)` and
`(assert (set.member 3 S))`, `(get-value ((set.card S)))` prints
`(((set.card S) (set.card (set.singleton 3))))`, which is not a value
either.

**Suggested change**, which eikon makes
([src/smt/illegal_checker.rs](../src/smt/illegal_checker.rs),
[src/smt/solver_engine.rs](../src/smt/solver_engine.rs)): check the terms of
`simplify` and `get-value` as assertions are checked, with a method of
`IllegalChecker` that runs `checkInternal` and `checkFunctionTerms` on one
term, called at the start of `SolverEngine::simplify` and of
`SolverEngine::getValue` when `fromUser` is true. The other commands that
take terms assert them, or give them to a subsolver that asserts them.

What eikon does: the suggested change. It has deleted most of these kinds,
so it refuses them when it reads them; `(simplify (int.pow2 3))` and
`(get-value ((int.pow2 3) (int.log2 8)))`, which the safe build answers
with `8` and `3`, give the error of an assertion with these terms.

## Excluded sorts get past safe mode inside constants

`IllegalChecker::checkInternal` collects the component types of variables
only. A sort that safe mode disables gets through inside a constant of
another sort. In the pinned safe build:

- `(assert (= (seq.len (as seq.empty (Seq RoundingMode))) 1))` gives `unsat`.
- `(declare-const i Int)` and
  `(assert (= (seq.len (seq.unit (seq.nth (as seq.empty (Seq RoundingMode)) i))) 1))`
  give `sat`, with a term of sort `RoundingMode` in the assertion.
- `(Seq (Bag Int))` and `(Set (_ FiniteField 3))` in the same way give
  `sat` and `unsat`.

`(declare-const r RoundingMode)` with `(assert (= r RNE))` is refused, by
the kind of `RNE`.
[Types of variables](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/illegal_checker.cpp#L288-L300)

A constant that no assertion uses is not checked at all, as
`checkAssertions` looks only at the assertions
([illegal_checker.cpp:169-186](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/illegal_checker.cpp#L169-L186)).
So the safe build answers, and builds a model value of the excluded sort:

```smt2
(set-logic ALL)
(set-option :produce-models true)
(declare-const x (_ FiniteField 13))
(check-sat)
(get-value (x))
```

gives `sat` and `((x #f0m13))`; with `RoundingMode` it gives
`((r roundNearestTiesToEven))`, and with `(Bag Int)`, `get-model` defines
`b` as `(as bag.empty (Bag Int))`. The regression
`regress0/ff/proj-issue704.smt2` answers `sat` this way before its
`get-value` is refused.

**Suggested change**

Collect the component types of every term's type, not only of variables,
and check the sorts of declared constants as well as the assertions, for
instance when `declare-const` and `declare-fun` are invoked, as the parser
already knows them. eikon has deleted these sorts, so it refuses them when
it reads them.

## Pre-simplification loops on AND_ELIM over a one-child AND_INTRO

`AND_INTRO` with one premise concludes that premise. Take `p` proving
`(and a b)`, `(AND_INTRO p)` proving `(and a b)`, and `(AND_ELIM 0)` over it,
which proves `a`. Run the pinned build's `ProofNodeUpdater` with
`mergeSubproofs` on that proof, through a driver that links libcvc5. With
merging off it ends with `AND_ELIM a`. With merging on it never ends; we
stopped it after 10 seconds. A `smt::ProofPostprocess` with
`--proof-pp-merge` (expert, true by default) and the trust-rule elaboration
in `ProofPostprocessDsl` both merge.

`preSimplify` takes the `i`-th premise of the `AND_INTRO` as `toMerge`
without checking that it proves the `AND_ELIM`'s conclusion. In this case it
proves `(and a b)`, not `a`. `ProofNodeManager::updateNode` refuses to
change a node's conclusion and returns false. The loop ignores that and
repeats while `toMerge` is not null, so it takes the same premise again.
`toMerge == cur` would loop in the same way.
[AND_ELIM case](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/proof/proof_node_updater.cpp#L256-L280) · [Loop](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/proof/proof_node_updater.cpp#L356-L361) · [Refusal](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/proof/proof_node_manager.cpp#L303-L318)

We did not find an input that makes such a proof. cvc5 builds `AND_INTRO`
with one premise in no place we found, and the `AND` of its conclusion needs
two children.

**Suggested change**

Take `cc[i]` only if it proves `cur`'s conclusion, and fall through to the
lookahead otherwise. Stop the loop if `updateNode` returns false. eikon
checks the conclusion and treats a failed update as unreachable.

## The zero-level learner learns nothing after a user push

Run the pinned safe build with `--incremental` on

```
(set-logic QF_UF)
(set-option :produce-learned-literals true)
(declare-sort U 0)
(declare-const x U)
(declare-const y U)
(declare-const z U)
(declare-const p Bool)
(assert (or (= x y) p))
(assert (or (= x y) (not p)))
(assert (or (= y z) (= x z)))
(check-sat)
(get-learned-literals)
```

It prints `sat` and `( (= x z) (= y z) (= x y) )`. With `(push 1)` before
`(check-sat)`, which changes nothing else, it prints `sat` and `( )`. So
does `(check-sat-assuming (true))` in place of `(check-sat)`, without the
push.

`TheoryProxy::enqueueTheoryLiteral` passes `context()->getLevel() - 1` as
the decision level, with the comment "Decision level = SAT context level - 1
due to global push()". That global push is `ContextManager::push`, which
pushes both the user context and the SAT context. In incremental mode, a
user push, and a `check-sat-assuming`, go through
`ContextManager::internalPush`: it pushes the user context, and
`SmtSolver::pushPropContext` then reaches MiniSat's `Solver::push`, which
pushes the SAT context too. After such a push, a literal asserted at
decision level 0 arrives with a nonzero level.
`ZeroLevelLearner::notifyAsserted` then sets `d_nonZeroAssert` and learns
nothing more.
[Level](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/theory_proxy.cpp#L385-L394) · [Learner](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/zero_level_learner.cpp#L186-L198) · [Global push](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/context_manager.cpp#L122-L126) · [User push](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/context_manager.cpp#L142-L154) · [Prop push](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/smt_solver.cpp#L231-L236) · [MiniSat push](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/minisat/core/Solver.cc#L1930-L1940)

**Suggested change**

Pass the SAT solver's decision level, or subtract the number of user pushes.
Every push of the user context comes with one push of the SAT context, so
`context()->getLevel() - userContext()->getLevel()` is the decision level;
`PropPfManager::notifyClauseInsertedAtLevel` relies on the same coupling
([prop_proof_manager.cpp:536-545](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/prop_proof_manager.cpp#L536-L545)).

eikon computes the level that way
([src/prop/theory_proxy.rs](../src/prop/theory_proxy.rs),
`enqueueTheoryLiteral`). The unit test
`mini_sat_learns_literals_propagated_at_level_zero_after_a_user_push` in
[test/unit/prop/theory_proxy.rs](../test/unit/prop/theory_proxy.rs)
learns a literal that MiniSat propagates at level 0 after a user push. With
cvc5's level, it learns nothing.

## Proof-producing clausification spends no resources

Run the pinned safe build with `--sat-solver=minisat --stats-internal` on

```
(set-logic QF_UF)
(declare-const p Bool)
(declare-const q Bool)
(declare-const r Bool)
(assert (and (or p q) (or (not p) r) (or (not q) (not r))))
(check-sat)
```

The resources spent include `CnfStep: 4`. With `--produce-proofs` there is
no `CnfStep` at all. `CnfStream::convertAndAssert` spends a `CnfStep` per
call, and `ProofCnfStream::convertAndAssert`, which replaces it when proofs
are on, spends none. So `--rlimit` and `--rlimit-per` allow more work with
proofs than without.
[CnfStream](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/cnf_stream.cpp#L770-L776) · [ProofCnfStream](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/proof_cnf_stream.cpp#L62-L120)

Why it is wrong: a resource limit is meant to bound the solver's work, and
the clausification is the same work with proofs as without. Today a limit
that stops a check without proofs may let the same check run on with them,
and `--stats` reports no clausification at all when proofs are on.

**Suggested change**, which eikon makes
([src/prop/proof_cnf_stream.rs](../src/prop/proof_cnf_stream.rs)): spend
`Resource::CnfStep` in `ProofCnfStream::convertAndAssert` too, once per
call, as `CnfStream::convertAndAssert` does:

```cpp
void ProofCnfStream::convertAndAssert(TNode node, bool negated)
{
  Trace("cnf") << ...;
  resourceManager()->spendResource(Resource::CnfStep);
  switch (node.getKind())
  ...
```

What eikon does: the suggested change. On the input above it spends
`CnfStep: 7` with proofs: the 4 of the run without proofs, and 3 for the
facts `true` and `(not false)`, which `PropEngine::finishInit` asserts
through the proof CNF stream only when proofs are on. Its other resource
counts are cvc5's, with proofs and without.

## A user pop leaves retired variables in MiniSat's decision heap

`Solver::pop` calls `insertVarOrder` on every variable it unassigns,
including those that `resizeVars` then retires. `resizeVars` shrinks
`activity` and the other per-variable vectors, but not `order_heap`. The
heap's comparator then reads `activity[x]` beyond the vector's size.
`vec::operator[]` does not check bounds, so it reads the old values. When
`newVar` creates a variable with the same index, it pushes activity 0, and
`insertVarOrder` finds the index already in the heap and leaves it where
its old activity put it. The heap order is then wrong.
`pickBranchLit` skips indices at or above `nVars()`, so a retired variable
is never decided.
[pop](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/minisat/core/Solver.cc#L1957-L1990) · [resizeVars](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/minisat/core/Solver.cc#L255-L281) · [insertVarOrder](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/minisat/core/Solver.h#L672-L676) · [Unchecked index](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/minisat/mtl/Vec.h#L124-L125)

A driver that runs this sequence on cvc5's own `Heap.h` and `Vec.h` uses
activities 3 and 5 for variables 2 and 3, and 7 and 100 for variables 4 and
5. It retires 4 and 5, then creates them again with activity 0.
`removeMin` returns 5, 3, 2, 4, so a variable with activity 0 comes out
before variables with activities 5 and 3. The heap is rebuilt only when
`simplify` runs `rebuildOrderHeap`, so a short incremental check after a pop
decides in this order. We have not shown a whole run whose answer or model
depends on it.

Why it is wrong: the comparator reads past the end of `activity`, which is
undefined behaviour that works only because `vec::shrink` keeps the
memory, and the heap no longer orders the variables by activity, so after
a pop MiniSat decides by scores of variables that no longer exist. The
test `next >= nVars()` in `pickBranchLit` works around one symptom. This
is a sibling of "MiniSat keeps queued lemmas across a user pop" (below):
in both, a user pop leaves the removed variables in a structure of the
solver.

**Suggested change**, which eikon makes
([src/prop/minisat/core/solver.rs](../src/prop/minisat/core/solver.rs),
`Solver::pop`): in `resizeVars`, before `activity` shrinks, rebuild
`order_heap` from the variables in it that remain:

```cpp
if (newSize < nVars()) {
  // remove the variables that go from the decision heap
  vec<int> kept;
  for (int i = 0; i < order_heap.size(); i++)
  {
    if (order_heap[i] < newSize)
    {
      kept.push(order_heap[i]);
    }
  }
  if (kept.size() < order_heap.size())
  {
    order_heap.build(kept);
  }
  ...
```

The comparator then reads only the scores of variables that remain, and a
new variable is inserted with its own score. The test `next >= nVars()` in
`pickBranchLit` can become an assertion. A pop costs one pass over the
heap.

What eikon does: the suggested change. No output changes on the 1060
regressions of regress0 and regress1 that pop, check assumptions or run
incrementally, with `--sat-solver=minisat`, with and without
`--check-proofs`: as noted above, the wrong order lasts only
until the next `rebuildOrderHeap`.

## Comments in the strings solver say something else

- `Strategy::addStrategyStep`'s comment
  ([strategy.h:110-116](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/strings/strategy.h#L110-L116)) names `d_infer_step_effort`,
  which does not exist; the effort is the second member of each pair in
  `d_infer_steps`.
- `StringSumLengthDecisionStrategy`'s comment
  ([strings_fmf.h:55-61](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/strings/strings_fmf.h#L55-L61)) says "x_1, ..., x_n" for the
  variables, where it means x_k, and names `option::stringsFmf()`, where the
  option is `stringFMF`.
- `StringsPreprocess`'s class comment
  ([theory_strings_preprocess.h:32-37](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/strings/theory_strings_preprocess.h#L32-L37)) says it is used
  as a preprocessor with `--no-strings-lazy-pp`, an option the safe build
  refuses.
- In the reduction of `str.indexof_re`, the comment
  ([theory_strings_preprocess.cpp:309-310](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/strings/theory_strings_preprocess.cpp#L309-L310)) states
  `0 <= l < len(s) - skk`, but the formula above it
  ([theory_strings_preprocess.cpp:300-307](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/strings/theory_strings_preprocess.cpp#L300-L307)) bounds `l`
  by `l <= len(s) - skk`. In the reduction of `str.replace_re_all`, the
  comments on the shortest-match formula
  ([theory_strings_preprocess.cpp:831-832](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/strings/theory_strings_preprocess.cpp#L831-L832),
  [theory_strings_preprocess.cpp:859-860](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/strings/theory_strings_preprocess.cpp#L859-L860))
  say `~in_re(..., y')`, but the formula
  ([theory_strings_preprocess.cpp:823-830](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/strings/theory_strings_preprocess.cpp#L823-L830))
  uses `y`. As `l > 0` there, the two agree, so only the comment is off.

**Suggested change:** correct the comments.

## Messages and comments in the CNF stream and theory proxy say something else

- `CnfStream::ensureLiteral` fails with "ProofCnfStream::ensureLiteral()
  requires a node of Boolean type", and `ProofCnfStream::ensureLiteral` has
  no such check.
  [Check](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/cnf_stream.cpp#L118-L127)
- `CnfStream::newLiteral` traces "node already registered" in the branch
  for a node that has no literal yet.
  [Trace](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/cnf_stream.cpp#L178-L180)
- The comment before `CnfStream::convertAndAssert` says that at the top
  level no clause except a direct assertion is unit. A lemma that is an
  atom, or a conjunction of atoms, is asserted as unit clauses.
  [Comment](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/cnf_stream.cpp#L758-L760)
- `TheoryProxy::notifyAssertion` is documented as called after the lemma
  is pushed to the SAT solver. For input formulas, `PropEngine` calls it,
  through `notifyInputFormulas`, before.
  [Comment](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/theory_proxy.h#L94-L98) · [Caller](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/prop_engine.cpp#L176-L188)
- theory_proxy.cpp still has the placeholder file comment "[[ Add one-line
  brief description here ]]".
  [Header](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/theory_proxy.cpp#L9-L14)

**Suggested change**

Correct the message, the trace and the comments. eikon's messages name its
own functions.

## Comments in `Assertions` describe an older interface

- `assertFormula` is said to return false when the formula is
  inconsistent. It returns `void`.
  [Comment](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/assertions.h#L68-L76)
- `getAssumptions` is said to return the assumptions registered "on
  initializeCheckSat". No such function exists; `setAssumptions` registers
  them.
  [Comment](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/assertions.h#L104-L108)
- `addFormula` is said to take `isInput` and `isAssumption` for unsat
  cores. It takes `isFunDef` and `maybeHasFv`. Its comment also says the
  formula may be preprocessed or pushed to the propositional layer, but
  it only records it or turns it into a substitution.
  [Comment](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/assertions.h#L118-L132)

**Suggested change**

Bring the comments up to date. eikon's comments describe what its port
does.

## SimpSolver indexes the positive occurrences with a clause reference

`SimpSolver::eliminateVar` decides whether a resolvent is removable with
`ca[pos[i]].removable() && ca[pos[neg[j]]].removable()`. `neg[j]` is a
clause reference, a word offset into the clause arena, so `pos[neg[j]]`
reads `pos` far beyond its size, and `ca[...]` then reads the arena at
whatever it found. The second operand was meant to be `ca[neg[j]]`.
[Resolvents](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/minisat/simp/SimpSolver.cc#L569-L579)

The pinned build does not reach the read. A clause enters an occurrence
list only when `SimpSolver::addClause_` sees `clauses_persistent` grow, and
`Solver::addClause_` gives that vector only clauses that it allocates as not
removable. So `ca[pos[i]].removable()` is false, `&&` skips the second
operand, and no resolvent is removable.
[Occurrences](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/minisat/simp/SimpSolver.cc#L185-L204) · [Allocation](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/minisat/core/Solver.cc#L491-L499)

**Suggested change**

Read `ca[neg[j]]`, or pass `false`, since no clause in an occurrence list is
removable. eikon reads `ca[neg[j]]` (src/prop/minisat/simp/simp_solver.rs,
`eliminateVar`), which gives the same resolvents.

## `--prop-proof-mode` changes nothing

Run the pinned safe build with `--prop-proof-mode=proof`, and then with
`--prop-proof-mode=sat-external-prove`, on

```
(set-logic QF_UF)
(set-option :produce-proofs true)
(declare-const x Bool)
(declare-const y Bool)
(declare-const z Bool)
(assert (or x y z))
(assert (or y (not z)))
(assert (or z (not y)))
(assert (or (not y) (not z)))
(assert (not x))
(check-sat)
(get-proof)
```

Both print `unsat` and the same proof, byte for byte, with
`--sat-solver=minisat` and with `--sat-solver=cadical`. Neither proof has
a `SAT_EXTERNAL_PROVE` step, although the help of `sat-external-prove`
promises "a proof containing a step that will be proven externally".

Nothing in cvc5 reads `propProofMode`, a regular option, nor
`satProofMinDimacs` (`--sat-proof-min-dimacs`, expert), whose help refers
to that mode: a search of the source for the option names, the
`PropProofMode` type and `prop-proof-mode` finds only the options file, a
comment on `SatSolver::getProof`, and a regression,
`issue13273-pop-check-proof-in-place.smt2`, which runs with and without
`--prop-proof-mode=sat-external-prove` and so checks the same thing twice.
[Options](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/options/proof_options.toml#L231-L253) · [Comment](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/sat_solver.h#L166-L170) · [Regression](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/test/regress/cli/regress0/proofs/issue13273-pop-check-proof-in-place.smt2#L1-L2)

**Suggested change**

Either restore what the mode is meant to do, or remove both options (with
the comment and the regression's second command line). Until then, a user
who asks for an external SAT step is not told that the option is ignored.
eikon keeps both options, so that the safe build's command line is
accepted and refused as cvc5's is, and ignores them as cvc5 does.

## Comments in the SAT proof manager describe something else

- The comment on `SatProofManager::endResChain` says it builds a
  `CHAIN_RESOLUTION` step, whose conclusion the proof checker computes and
  `TheoryProofStepBuffer` then normalizes into the clause. The method builds
  one `CHAIN_M_RESOLUTION` step, which takes the clause as its first
  argument, and normalizes nothing.
  [Comment](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/minisat/sat_proof_manager.h#L393-L439) · [Step](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/minisat/sat_proof_manager.cpp#L304-L314)
- The comments on `explainLit` and `finalizeProof` also describe
  `CHAIN_RESOLUTION` steps. Both build `CHAIN_M_RESOLUTION` steps.
  [explainLit](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/minisat/sat_proof_manager.h#L485-L528) · [finalizeProof](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/minisat/sat_proof_manager.h#L530-L556) · [Steps](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/minisat/sat_proof_manager.cpp#L521-L531) · [and](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/minisat/sat_proof_manager.cpp#L673-L681)
- In `endResChain`, "note that we must tell the proof generator to
  overwrite if repeated" precedes `d_resChainPg.addStep(conclusion, ps)`,
  which passes no policy and so gets the default, `NEVER`: a repeated step
  would be kept, not overwritten. None is repeated there. The method has
  already returned if `d_resChains` has a generator for the conclusion,
  and it has one whenever `d_resChainPg` has a step for it, since each
  step added to `d_resChainPg` is added as a lazy step of `d_resChains`
  as well, and both depend on the user context.
  [Comment](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/minisat/sat_proof_manager.cpp#L310-L314) · [Default](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/proof/buffered_proof_generator.h#L52-L58) · [Return](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/minisat/sat_proof_manager.cpp#L196-L211) · [Contexts](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/minisat/sat_proof_manager.cpp#L33-L40)

**Suggested change**

Describe the `CHAIN_M_RESOLUTION` steps, and drop the note on
overwriting, or say why the policy does not matter. eikon passes `NEVER`
explicitly and says why (src/prop/minisat/sat_proof_manager.rs,
`endResChain_node`).

## The difficulty manager walks a lemma as a tree

With `--produce-difficulty` (or `--dump-difficulty`), every lemma goes to
`DifficultyManager::notifyLemma`, which puts the literals of the lemma in a
vector and, for each element that is a Boolean connective, appends its
children, without remembering which formulas it has already expanded. It
walks the lemma as a tree: a subformula that the lemma shares is expanded
again for each path to it, and each leaf on each path asks the relevance
manager for its reason and increments a difficulty. Safe mode bit-blasts
into the main SAT solver (`--bv-solver=bitblast-internal`), with lemmas
that share their circuits, and the circuit of `bvurem` reuses each
remainder in the next step, so the number of paths grows exponentially with
the width. With the safe build:

```smt2
(set-logic QF_BV)
(declare-const x (_ BitVec 6))
(declare-const y (_ BitVec 6))
(assert (= (bvurem x y) (_ bv1 6)))
(check-sat)
```

prints `sat` in 0.02 s with 15 MB without options, in 0.08 s with 71 MB
with `--produce-difficulty` at 5 bits, and in 2.7 s with 2.2 GB at 6 bits.
At 7 bits it passes 5 GB within 7 s (we stopped it there).
regress0/aufbv/bug509.smtv1.smt2 with `--produce-difficulty` passes 5 GB in
11 s, and answers `sat` in 0.04 s with 19 MB without it.
[Loop](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/difficulty_manager.cpp#L112-L131)

**Suggested change**

Expand each subformula once. To keep the difficulties that cvc5 reports
now, count the paths to each subformula (in topological order, from the
number of times the lemma's top-level literals occur) and increment the
reason of each literal by its count. That is what eikon does: it meets the
literals in the order in which cvc5's walk first meets them, and its
difficulties are cvc5's unless the reason of an atom changes between two of
cvc5's meetings of it (when justifying an input for another literal visits
the atom under the other polarity and records that input as its reason);
the comparisons have shown no difference. If counting a literal once per
lemma is good enough, a set of visited formulas is simpler, but changes
the difficulties where a lemma repeats a literal. eikon:
`DifficultyManager::notifyLemma` in src/theory/difficulty_manager.rs, and
docs/porting.md, "What must match".

## Comments in the difficulty manager say something else

- In `DifficultyManager::notifyLemma`, the comment says that for a lemma
  `(or a_1 ... a_n)`, the difficulty of an assertion is incremented "if a_i
  is a literal that is not true in the valuation". The loop below it does
  not look at the value of `a_i`: it increments the difficulty of the
  assertion that explains why the atom of each literal is relevant, true or
  false.
  [Comment](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/difficulty_manager.cpp#L96-L97) · [Loop](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/difficulty_manager.cpp#L112-L131)
- The documentation of `notifyLemma` says that it increments difficulties
  "if the difficulty mode is LEMMA_LITERAL". It does so in the default
  mode, `LEMMA_LITERAL_ALL`, too, for every lemma; `LEMMA_LITERAL` is the
  mode that counts only the lemmas of a full effort check.
  [Documentation](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/difficulty_manager.h#L56-L71) · [Modes](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/difficulty_manager.cpp#L78-L93)
- The file comment of difficulty_manager.h says "Relevance manager.", and
  `TheoryEngine::getDifficultyMap` points to "theory/difficuly_manager.h".
  [File comment](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/difficulty_manager.h#L10) · [Pointer](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/theory_engine.h#L432)

**Suggested change**

Say that every literal with a reason counts, or check the literal's value
if only those that are not true were meant to (which would change the
difficulties that cvc5 reports); name both lemma modes; correct the file
comment and the file name. eikon ports the loop as it is, and keeps the
comments of `notifyLemma` as cvc5 has them (src/theory/difficulty_manager.rs).

## The context manager notifies a push as a pop, and a pop as a push

`ContextManager::userPush` calls `SolverEngineState::notifyUserPop`, and
`userPop` calls `notifyUserPush`. The two notifications do the same thing
but name the command in their error: "Cannot push when not solving
incrementally" and "Cannot pop when not solving incrementally". Nothing
shows it today: the API refuses `push` and `pop` without `--incremental`
first, with its own messages, so the state's checks never fail. On
`(set-logic QF_UF) (push 1)` the safe build prints
`(error "cannot push when not solving incrementally (use --incremental)")`,
from the API. A caller of `SolverEngine::push` that skipped the API's check
would be told that it could not pop.
[userPush](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/context_manager.cpp#L93-L108) · [Notifications](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/solver_engine_state.cpp#L175-L199) · [API check](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/api/cpp/cvc5.cpp#L8234-L8240)

**Suggested change:** call `notifyUserPush` from `userPush` and
`notifyUserPop` from `userPop`. eikon does.

## The model after `get-timeout-core` forgets the solved variables

`get-timeout-core` answers with a subsolver, which it gives the
preprocessed assertions, and from then on `get-model` and `get-value` ask
that subsolver. Preprocessing has removed what it solved into top-level
substitutions, and the subsolver is told nothing of them, so a solved
symbol takes any value in its model:

```smt2
(set-logic QF_UF)
(declare-const a Bool)
(assert a)
(get-timeout-core)
(get-value (a))
```

With `--produce-unsat-cores --produce-models`, the safe build prints

```text
sat
((a false))
```

although `a` is asserted. With `(check-sat)` in place of
`(get-timeout-core)` it prints `((a true))`, and so it does with
`--simplification=none` added, under which nothing is solved. `get-model`
prints `(define-fun a () Bool false)` in the same way, and `--check-models`
does not notice, as it checks no model of the subsolver.
[getTimeoutCore](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/solver_engine.cpp#L876-L921) · [The subsolver's assertions](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/timeout_core_manager.cpp#L245-L258) · [getValue](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/solver_engine.cpp#L1246-L1253) · [getModel](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/solver_engine.cpp#L1456-L1464)

**Suggested change**, which eikon makes
([src/smt/solver_engine.rs](../src/smt/solver_engine.rs)): apply the
parent's top-level substitutions before asking the status solver: in
`getValue` to the term, and in `getModel` to each declared symbol, whose
value is then that of its substituted form in the subsolver:

```cpp
// in SolverEngine::getValue
if (ssolver != nullptr)
{
  Node ts = d_smtSolver->getPreprocessor()->applySubstitutions(t);
  return ssolver->getValue(ts, fromUser);
}
// in SolverEngine::getModel, which passes the solved forms of declaredFuns
// to the status solver's model loop: there a symbol whose solved form
// differs from it takes the value of its solved form, getValue(solved[i])
```

What eikon does: the suggested change. On the input above it prints
`((a true))`, and `get-model` prints `(define-fun a () Bool true)`.

## `toSExpr` prints a Boolean twice

The generic `toSExpr(std::ostream&, const T&)` prints a Boolean as `true`
or `false` in a first `if constexpr`, but the second, on
`std::is_integral_v<T>`, is not its `else`, and `bool` is integral: it then
prints the value again as a number. Compiled against the pinned header
(`c++ -std=c++17 -D__BUILDING_CVC5LIB` with `src`, `src/include` and the
build's `src` and `include` on the include path),

```c++
std::cout << toSExpr(true) << " " << toSExpr(false) << " " << toSExpr(42);
```

prints `true1 false0 42`. No caller in `src/` renders a Boolean today
(`get-info` renders strings, integers and statistics), so the safe build
prints nothing wrong.
[sexpr.h](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/util/sexpr.h#L55-L69)

**Suggested change:** make the second test `else if constexpr`. eikon prints
`true` and `false`.

## A token without a name

`operator<<` for the parser's tokens has a case for every token but
`GET_MODEL_DOMAIN_ELEMENTS_TOK`
([tokens.h:86](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/parser/tokens.h#L86),
[tokens.cpp:20-127](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/parser/tokens.cpp#L20-L127)), which it prints
as `Unknown Token (57)`. Nothing shows it today: the command parser returns
the token only where it reads a command, and handles it there, so no error
names it.

**Suggested change:** add the case. eikon prints
`GET_MODEL_DOMAIN_ELEMENTS_TOK`.

## A parse error that names the wrong character

The smt2 lexer reads a rational literal `n/d` and, when no digit follows
the `/`, reports the error of a decimal literal
([smt2_lexer.cpp:237-245](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/parser/smt2/smt2_lexer.cpp#L237-L245)):

```
(set-logic QF_LRA)
(declare-const x Real)
(assert (= x 1/a))
```

gives `(error "Parse Error: r1.smt2:3.14: Error expected decimal string
following .")`, though the input has no `.`.

**Suggested change:** say "following /" in the second branch. eikon does.

## Two commands' results are not kept as their neighbours' are

`FindSynthCommand::invoke` sets no status when the call succeeds
([commands.cpp:740-756](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/parser/commands.cpp#L740-L756)), where every
other command sets `CommandSuccess::instance()`. `CheckSynthCommand::invoke`
calls `d_solution.clear()` to reset the solution it prints
([commands.cpp:654](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/parser/commands.cpp#L654)), which resets the
stream's error flags and keeps its text. Neither shows: `ok()` holds for a
command without a status and `FindSynthCommand` prints its own result, and
the parser invokes each command once.

**Suggested change:** set `CommandSuccess::instance()` in `FindSynthCommand`
and reset the solution with `d_solution.str("")`. eikon matches cvc5 in both
and says so where it does.

## Eliminating crowding literals resolves a single premise

`proof::eliminateCrowdingLits` expands a `CHAIN_M_RESOLUTION` step whose
plain chain resolution leaves "crowding" literals, by cutting the chain at
the premises that eliminate them and factoring in between. The first
segment runs from premise 1 to the premise before the first eliminator
([resolution_proofs_util.cpp:478-511](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/proof/resolution_proofs_util.cpp#L478-L511)).
When the first eliminator is premise 1, that segment is empty, and the
function checks and adds a `CHAIN_RESOLUTION` of premise 0 alone, with
empty polarities and pivots. The Boolean checker asserts at least two
premises and, without assertions, reads the first polarity and pivot of the
empty lists
([booleans/proof_checker.cpp:194-231](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/booleans/proof_checker.cpp#L194-L231)).
This happens on the example of the function's own comment
([resolution_proofs_util.h:30-79](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/proof/resolution_proofs_util.h#L30-L79)),
the premises `(or l0 l0 l0 l1 l2)`, `(or (not l0) l1)` and `(not l1)` with
pivots `l0` and `l1`, whose expansion the comment draws as figure (4):

```c++
// an Env whose d_proofNodeManager is pnm (as scripts/compare-proofs.inc
// sets it), a ProofChecker pc with BoolProofRuleChecker registered
Node tt = nm.mkConst(true);
std::vector<Node> children{nm.mkNode(Kind::OR, {l0, l0, l0, l1, l2}),
                           nm.mkNode(Kind::OR, l0.notNode(), l1),
                           l1.notNode()};
Node chain = pc.checkDebug(ProofRule::CHAIN_RESOLUTION, children,
                           {nm.mkNode(Kind::SEXPR, tt, tt),
                            nm.mkNode(Kind::SEXPR, l0, l1)}, Node::null(), "");
std::cout << "chain: " << chain << std::endl;
std::vector<Node> clauseLits(chain.begin(), chain.end());
CDProof cdp(env, nullptr, "probe", false);
Node res = proof::eliminateCrowdingLits(&nm, reorder, clauseLits, {l2},
                                        children, {l2, tt, l0, tt, l1},
                                        &cdp, &pnm);
```

Linked with the safe build's objects, this prints
`chain: (or l0_1 l0_1 l2_3 l1_2)` and then crashes, with `reorder` true
(the default of `--opt-res-recon-size`) or false:

```
Segmentation fault (core dumped)
#0  NodeTemplate<true>::operator[](int) const
#1  theory::booleans::BoolProofRuleChecker::checkInternal(...)
#2  ProofRuleChecker::check(...)
#3  ProofChecker::checkInternal(...)
#4  ProofChecker::checkDebug(...)
#5  proof::eliminateCrowdingLits(...)
```

The crowding literal `l0` is last brought in by premise 0 and eliminated by
premise 1, and moving eliminators does not move premise 1, which brings in
the other crowding literal `l1`. The empty segment can only be the first:
a later segment starts after the last one and ends before an eliminator
that follows the last inclusion of a crowding literal brought in after it.
The safe build reaches the function when it expands the `CHAIN_M_RESOLUTION`
steps of a SAT proof
([proof_post_processor.cpp:595](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/proof_post_processor.cpp#L595),
[sat_proof_manager.cpp:309](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/minisat/sat_proof_manager.cpp#L309)),
where premise 0 would have to repeat a literal that premise 1 eliminates
and nothing later brings in again. We have not found an input on which the
binary does so; the clauses of the SAT solver come from rewritten formulas,
which do not repeat a disjunct.

**Suggested change:** when the segment is empty, factor the clause
directly, as figure (4) does:

```diff
-    resPlaceHolder = pnm->getChecker()->checkDebug(
-        ProofRule::CHAIN_RESOLUTION, childrenRes, cargs, Node::null(), "");
-    ...
-    cdp->addStep(
-        resPlaceHolder, ProofRule::CHAIN_RESOLUTION, childrenRes, cargs);
+    if (childrenRes.size() == 1)
+    {
+      // the first eliminator is the second premise: there is nothing to
+      // resolve the first premise with before factoring it
+      resPlaceHolder = lastClause;
+    }
+    else
+    {
+      resPlaceHolder = pnm->getChecker()->checkDebug(
+          ProofRule::CHAIN_RESOLUTION, childrenRes, cargs, Node::null(), "");
+      ...
+      cdp->addStep(
+          resPlaceHolder, ProofRule::CHAIN_RESOLUTION, childrenRes, cargs);
+    }
```

With this change, the same program gives `l2` by the steps of figure (4):
factoring premise 0 to `(or l0 l1 l2)`, resolving it with premise 1 on
`l0`, factoring `(or l1 l2 l1)` to `(or l1 l2)` and resolving it with
premise 2 on `l1`. eikon makes the change
([src/proof/resolution_proofs_util.rs](../src/proof/resolution_proofs_util.rs));
test/unit/boolean_proofs.rs checks that its steps on this example, and on a
chain whose eliminator moves, are those of cvc5's function with the change.

## Instantiations dumped from a proof leave out the skolemizations

With proofs, `--dump-instantiations` takes the instantiations and
skolemizations of a refutation from its proof
(`UnsatCoreManager::getRelevantQuantTermVectors`,
[solver_engine.cpp:2077-2083](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/solver_engine.cpp#L2077-L2083)). For a
`SKOLEMIZE` step it tests its premise `q` with
`q.getKind() == Kind::NOT && q.getKind() == Kind::FORALL`, which is never
true, and then `q.getKind() == Kind::EXISTS`, which never is either: the
premise of `SKOLEMIZE` is always `(not (forall ...))`
([cvc5_proof_rule.h:1519-1534](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/include/cvc5/cvc5_proof_rule.h#L1519-L1534),
[unsat_core_manager.cpp:203-221](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/unsat_core_manager.cpp#L203-L221)).
So no skolemization is ever reported from a proof. With this input,

```
(set-logic UF)
(set-option :produce-proofs true)
(declare-sort U 0)
(declare-fun P (U) Bool)
(declare-fun R (U) Bool)
(assert (not (forall ((x U)) (! (P x) :qid nq))))
(assert (forall ((y U)) (! (or (P y) (R y)) :qid q)))
(assert (forall ((z U)) (! (not (R z)) :qid r)))
(check-sat)
```

the safe build, run with `--dump-instantiations`, prints

```
unsat
(instantiations q
  ( @quantifiers_skolemize_1 )
)
(instantiations r
  ( @quantifiers_skolemize_1 )
)
```

and without the `set-option` line (no proofs), where the quantifiers engine
reports what it did, it also prints `(skolem nq ( @quantifiers_skolemize_1 ))`
first. The same holds with `(exists ((x U)) (! (not (P x)) :qid nq))`, which
cvc5 rewrites to the negated `forall`. Were the branch taken, it would still
be wrong: `getSkolemConstants` asserts a `forall`
([skolemize.cpp:98-107](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/skolemize.cpp#L98-L107)),
the branch builds an `exists` for it, and the skolems of an `exists` are not
those of the step, whose indices are the `forall`. And the map is keyed by
the premise, where the path without proofs keys it by the `forall`
(`Skolemize::getSkolemTermVectors`), which is the formula
`getNameForQuant` knows by its `:qid`.

**Suggested change:**

```diff
-      Node exists;
-      if (q.getKind() == Kind::NOT && q.getKind() == Kind::FORALL)
-      {
-        std::vector<Node> echildren(q[0].begin(), q[0].end());
-        echildren[1] = echildren[1].notNode();
-        exists = nm->mkNode(Kind::EXISTS, echildren);
-      }
-      else if (q.getKind() == Kind::EXISTS)
-      {
-        exists = q;
-      }
-      if (!exists.isNull())
-      {
-        sks[q] = theory::quantifiers::Skolemize::getSkolemConstants(exists);
-      }
+      Assert(q.getKind() == Kind::NOT && q[0].getKind() == Kind::FORALL);
+      sks[q[0]] = theory::quantifiers::Skolemize::getSkolemConstants(q[0]);
```

eikon makes this change (src/smt/unsat_core_manager.rs). With proofs, it
prints `(skolem nq ( @quantifiers_skolemize_1 ))` on the input above, as
cvc5 does without them, and on regress1/quantifiers/dump-inst.smt2 and
dump-inst-i.smt2 it prints with proofs checked what cvc5 prints without
proofs, where cvc5 with `--check-proofs` leaves out their `skolem` lists.

## Signed overflow in the binary heap's unit test

`large_heap` in cvc5's unit test of `BinaryHeap` multiplies the values of
its elements by 4 and by 6 again and again
([binary_heap_black.cpp:210-212](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/test/unit/util/binary_heap_black.cpp#L210-L212)),
in `int32_t`, which overflows. Signed overflow is undefined in C++; the
compiled test passes only as the machine wraps, and a compiler may assume it
does not happen. The values do not depend on the heap, so this replays them:

```c++
#include <cstdint>
#include <vector>
int main()
{
  std::vector<int32_t> h;
  for (int32_t x = 0; x < 10000; ++x)
  {
    h.push_back(4 * ((x % 3 == 0) ? -x : x));
    if (x % 10 == 6) h.push_back(x / 10);
    h[x / 10] = 4 * h[x / 10];
    h[x / 105] = h[x / 4] - 294;
    h[x / 33] = 6 * h[x / 82] / 5 - 1;
  }
}
```

Built with `g++ -fsanitize=signed-integer-overflow`, it stops at
`runtime error: signed integer overflow: 536870912 * 4 cannot be
represented in type 'int'`. Suggested change: compute the new values in
`int64_t` and reduce them into a range, or update with values that do not
grow (`(4 * x) % 100003`). eikon's port of the test
(`test/unit/util/binary_heap_black.rs`) wraps explicitly, as the compiled
test does in practice, since Rust's debug builds stop on overflow.

## `--relevant-triggers` has no effect

`--relevant-triggers` (a regular option: "prefer triggers that are more
relevant based on SInE style analysis") sorts the single-trigger
candidates of a quantified formula by the number of quantified formulas
their function symbol occurs in, and keeps only those with the lowest
count
([inst_strategy_e_matching.cpp:274-287](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/ematching/inst_strategy_e_matching.cpp#L274-L287),
[inst_strategy_e_matching.cpp:665-683](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/ematching/inst_strategy_e_matching.cpp#L665-L683)).
The count is `QuantRelevance::getNumQuantifiersForSymbol`, which reads
the map `d_syms_quants`
([quant_relevance.cpp:53-61](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/quant_relevance.cpp#L53-L61)). Nothing
writes that map: `registerQuantifier` records only the symbols of each
quantified formula, in `d_syms`
([quant_relevance.cpp:25-31](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/quant_relevance.cpp#L25-L31)). Every
symbol then counts 0 quantified formulas, every candidate ties with the
best, and the option changes nothing.

```
(set-logic UF)
(declare-sort U 0)
(declare-fun f (U) U)
(declare-fun g (U) U)
(declare-fun P (U) Bool)
(declare-fun a () U)
(assert (forall ((x U)) (= (f x) (g x))))
(assert (forall ((x U)) (P (f x))))
(assert (forall ((x U)) (or (P x) (= (f x) x))))
(assert (not (P (g a))))
(check-sat)
```

`f` occurs in all three quantified formulas and `g` only in the first, so
the first should be given the trigger `(g x)` alone. The safe build prints
the same triggers with and without the option
(`cvc5 --no-cbqi --relevant-triggers -o trigger`):

```
(trigger (forall ((x U)) (= (f x) (g x))) ((f x)) :simple)
(trigger (forall ((x U)) (= (f x) (g x))) ((g x)) :simple)
(trigger (forall ((x U)) (P (f x))) ((f x)) :simple)
(trigger (forall ((x U)) (or (P x) (= x (f x)))) ((not (= (P x) true))) :simple)
(trigger (forall ((x U)) (or (P x) (= x (f x)))) ((f x)) :simple)
unsat
```

Suggested change: in `registerQuantifier`, also append the quantified
formula to `d_syms_quants[s]` for each symbol `s` it records. eikon does
this (`theory/quantifiers/quant_relevance`), and with the option prints

```
(trigger (forall ((x U)) (= (f x) (g x))) ((g x)) :simple)
(trigger (forall ((x U)) (P (f x))) ((f x)) :simple)
(trigger (forall ((x U)) (or (P x) (= x (f x)))) ((not (= (P x) true))) :simple)
unsat
```

The change costs time on the one regression that sets the option,
regress1/quantifiers/smtlibe99bbe.smt2 (`AUFLIRA`, 105 quantified
formulas). The safe build answers `unsat` in 0.1 second, after 367
instances in two full rounds and one last-call round. eikon, which makes
the change, answers `unsat` after 59 seconds; with the change undone, it
makes the same 367 instances in the same rounds as the safe build. So
keeping only the rarest symbols' triggers loses the instances that this
input needs, and a maintainer may prefer to remove the option, or to
change the regression, rather than make it take effect.

## A failed nested quantifier elimination negates the formula

`get-qe` first eliminates the quantified formulas nested in its argument,
with `NestedQe::doNestedQe`, which gives each innermost one to
`NestedQe::doQe`. `doQe` turns `(forall x B)` into `(exists x (not B))` and
asks a subsolver to eliminate that. When the subsolver fails, its answer
still has a bound variable, and `doQe` returns the formula it made,
`(exists x (not B))`, instead of its argument. `doNestedQe` takes an answer
equal to its argument for a failure, so it takes this one for a success and
puts `(exists x (not B))` in place of `(forall x B)`: the nested formula is
replaced by its negation.
[`doNestedQe`](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/cegqi/nested_qe.cpp#L70-L132) · [`doQe`](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/cegqi/nested_qe.cpp#L134-L155)

The subsolver copies the options, so a per-query limit makes it fail:

```
(set-logic UFLIA)
(declare-fun P (Int) Bool)
(get-qe (exists ((x Int)) (forall ((y Int)) (or (P y) (> y x)))))
```

`cvc5 --rlimit-per=2000` (or `--tlimit-per=500`) prints

```
(exists ((x Int)) (not (forall ((y Int)) (or (P y) (not (>= (+ x (* (- 1) y)) 0))))))
```

The input says that `P` holds of every `y` up to some `x`; the answer says
that `P` fails for some `y`. Where `P` holds everywhere, the input is true
and the answer false, but a `get-qe` answer must be equivalent to its
argument (here, with no assertions, outright). The outer query runs out of
resources too, and cvc5 then returns its argument after the nested
elimination, as on any failure. Without a limit, cvc5 does not answer within
20 seconds.

The failure that `doNestedQe` does recognize (line 108), when a nested
formula's own nested elimination failed, returns `q` (line 113). For an
existential input, `q` is by then the universal formula with the negated
body (lines 74-78), so it negates the input in the same way. No input
reaches it today, since `doQe` never returns its argument; the first change
below makes it reachable.

**Suggested change**

In `doQe`, return the argument on failure (keep it before line 138
reassigns `q`); in `doNestedQe`, return `qOrig` on failure. eikon does both
(`theory/quantifiers/cegqi/nested_qe`), and on the input above, with
`--rlimit-per=2000`, prints the input, rewritten:

```
(exists ((x Int)) (forall ((y Int)) (or (P y) (not (>= (+ x (* (- 1) y)) 0)))))
```

## A get-qe query stays asserted without `--incremental`

`get-qe` and `get-qe-disjunct` check their query, the negated quantified
formula tagged for elimination, as the assumption of a single call to the
engine's own SMT solver. The context is pushed around assumptions only with
`--incremental`; without it, an assumption is asserted for good. A
`check-sat` or `check-sat-assuming` cannot be followed by another query
without `--incremental`, so this does not matter for them, but `get-qe`
neither checks that no query was made nor counts as one. Its query stays
asserted for every later command.
[Query](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/quant_elim_solver.cpp#L106-L108) · [`notifyCheckSat`](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/context_manager.cpp#L51-L68) · [`internalPush`, `internalPop`](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/context_manager.cpp#L142-L167) · [`Solver::checkSat`](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/api/cpp/cvc5.cpp#L6970-L7013) · [`Solver::getQuantifierElimination`](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/api/cpp/cvc5.cpp#L7896-L7916) · [`SolverEngine::getQuantifierElimination`](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/solver_engine.cpp#L2200-L2206)

```
(set-logic LIA)
(declare-fun a () Int)
(get-qe (exists ((x Int)) (and (> x a) (< x 10))))
(assert (< a 0))
(check-sat)
```

The safe build prints, with and without `--check-proofs`,

```
(not (>= a 9))
unsat
```

`a = -1` satisfies the one assertion. The query left
`(forall ((x Int)) (not (and (> x a) (< x 10))))`, that is `a >= 9`,
asserted, and the proof is checked against the assertions, that one
included. A second `get-qe` is answered under the first's query:

```
(get-qe (exists ((x Int)) (and (> x a) (< x 10))))
(get-qe (exists ((y Int)) (and (> y 7) (< y a))))
```

prints `(not (>= a 9))` and `true`, where the second alone gives
`(>= a 9)`, as it does after the first with `-i`. So do closed formulas:

```
(set-logic LIA)
(get-qe (exists ((x Int)) (> x x)))
(get-qe (exists ((x Int)) (= x x)))
```

prints `false` twice. And a `get-qe` after `(check-sat-assuming ((< a 0)))`
is answered under that assumption: the first `get-qe` above then gives
`true`.

**Suggested change**

Count `get-qe` as a query: give `Solver::getQuantifierElimination` and
`Solver::getQuantifierEliminationDisjunct` the check of `Solver::checkSat`
("cannot make multiple queries unless incremental solving is enabled"), and
have `SolverEngine::getQuantifierElimination` record that a query was made
(`SolverEngineState::d_queryMade`) once its query has run, without changing
the mode or the status. This also refuses a `get-qe` after a `check-sat`,
which leaves nothing asserted and is answered right today. cvc5's unit tests
`getQuantifierElimination` and `getQuantifierEliminationDisjunct` already
expect that call to throw, though it throws there because the formula
belongs to another term manager
([api_solver_black.cpp:1672-1721](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/test/unit/api/cpp/api_solver_black.cpp#L1672-L1721)).
regress0/quantifiers/qe-closed-str-re.smt2, which makes two `get-qe`
queries without `--incremental`, would need the option. The other way is to
give each query to a subsolver with the assertions, as `NestedQe::doQe`
does, which allows any number of `get-qe` at the cost of a solver per
query. eikon makes the suggested change (`Solver::getQuantifierElimination`
in `api/cpp/cvc5`, `SolverEngineState::notifyQuantElim`), and at the second
query of each input above prints
`(error "cannot make multiple queries unless incremental solving is enabled (try --incremental)")`.

## Two bound variables of one name and sort are one in a CPC proof

When a binder reuses the name of a bound variable that occurs in a `let`
term in scope, the parser makes a fresh variable of the same name and sort,
so that the `let` term keeps its meaning
([parser_state.cpp:204-275](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/parser/parser_state.cpp#L204-L275)).
The CPC converter prints a bound variable by its name and sort, as
`(@var "x" T)`, under the comment "A variable x of type T can unambiguously
referred to as (@var "x" T)"
([eo_node_converter.cpp:120-145](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/proof/eo/eo_node_converter.cpp#L120-L145)).
In the proof, the two variables are then one:

```
; regress0/quantifiers/issue11066-fresh-binders-err.smt2
(set-logic ALL)
(assert (exists ((x Real))
          (let ((?y x))
          (and (<= 0 x) (exists ((x Real)) (forall ((v Real)) (> 0 ?y)))))))
(check-sat)
```

`cvc5 --check-proofs` prints `unsat`, after the parser's warning. In the
proof that `--dump-proofs` prints, step `@p17` is `quant-unused-vars` with
the argument `(= (forall ((x Real)) (>= x 0)) (>= x 0))`, where the bound
`x` is the fresh variable and the free one is the outer `x`. Printed, both
are `(@var "x" Real)`, and pathos at eikon's pin answers `incorrect` at that
step: the variable it drops is used. The regression says as much ("CPC
checking fails on quant-unused-vars because of aliased bound variables")
and turns off the CPC tester.

Why it is wrong: an `unsat` that safe mode gives with `--check-proofs` is
meant to come with a proof that a CPC checker accepts, and this one is
rejected for a reason in the printer, not in the reasoning. Only `let` and
shadowing, both plain SMT-LIB, are needed to meet it.

**Suggested change**, which eikon makes
([src/parser/parser_state.rs](../src/parser/parser_state.rs),
`bindBoundVarsCtx`): name the parser's fresh variable apart. With
`fresh-binders` false, as in safe mode, the parser makes one variable for
each name and sort (`d_varCache`), and the CPC printer relies on that; the
fresh variable is the one exception. Give it the first of `x@1`, `x@2`,
... whose name and sort no variable of the cache has, and add it to the
cache under that name, so that no other bound variable the parser makes
has its name and sort:

```cpp
// in ParserState::bindBoundVarsCtx, in place of
// v = bindBoundVar(i.first, i.second, reqFresh);
if (reqFresh)
{
  std::pair<std::string, Sort> key;
  for (size_t k = 1;; k++)
  {
    key = {i.first + "@" + std::to_string(k), i.second};
    if (d_varCache.find(key) == d_varCache.end())
    {
      break;
    }
  }
  v = d_tm.mkVar(i.second, key.first);
  d_varCache[key] = v;
  defineVar(i.first, v);
}
else
{
  v = bindBoundVar(i.first, i.second, false);
}
```

The symbol `x` still names the fresh variable in its scope; only the
variable's own name changes, so terms that print it also print it apart
from the variable it shadows, where today `(exists ((x Real)) (> 0 x))`,
printed from the input above, reads as if the inner binder captured the
outer `x`. Renaming in the CPC converter instead, the second variable of a
name and sort that it meets, is wrong: the signature itself builds the
variables that cvc5 makes for its own reductions by name, such as
`(@var "@var.str_index" Int)` for the string reductions, and pathos then
rejects proofs (regress0/proofs/proj-issue777-open-eqproof.smt2 is one).

What eikon does: the suggested change. Its proof of the input above binds
the fresh variable as `(@var "x@1" Real)`, pathos accepts it, and eikon
answers `unsat` as cvc5 does.

## Normalization remembers earlier benchmarks

Run with `-o normalize` and give cvc5 the same benchmark twice.

```smt2
(set-logic UF)
(declare-sort U 0)
(declare-fun P (U) Bool)
(assert (forall ((x U)) (! (P x) :qid A)))
(check-sat)
(reset)
(set-logic UF)
(declare-sort U 0)
(declare-fun P (U) Bool)
(assert (forall ((x U)) (! (P x) :qid A)))
(check-sat)
```

The two normalized assertions are

```smt2
(assert (forall ((u00000000 S00000000)) (! (v00000000 u00000000) :qid q00000001)))
(assert (forall ((u00000000 S00000000)) (! (v00000002 u00000000) :qid q00000002)))
```

The normalized benchmark should be independent of what the process ran
before it. The counters in
[rename](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/preprocessing/passes/normalize.cpp#L479)
and [renameQid](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/preprocessing/passes/normalize.cpp#L792)
are static. Use the sizes of the two renaming maps, which already live for
one pass, starting the qids at one. eikon has no `-o normalize` ("`-o
normalize` gets past safe mode", below).

## `-o normalize` gets past safe mode

Safe mode refuses the options that do not support proofs, such as
`--bv-to-bool` and `--learned-rewrite` ("cannot set option bv-to-bool in
safe mode, as this option does not support proofs"), and the safe options
of `SetDefaults` turn the others off
([set_defaults.cpp:134-198](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/set_defaults.cpp#L134-L198)).
The output tag `normalize` is a value of the regular option `-o`, and
nothing checks it, so the safe build accepts it:

```
(set-logic QF_UF)
(declare-const b Bool)
(declare-const a Bool)
(assert (and a (not b)))
(check-sat)
```

with `-o normalize`, and with `-o normalize --produce-proofs`, prints

```
;; normalize start
(set-logic QF_UF)
(declare-fun v00000000 () Bool)
(declare-fun v00000001 () Bool)
(assert (not v00000000))
(assert v00000001)
(check-sat)
;; normalize end
unknown
```

`-o normalize` sets `preprocessOnly`
([set_defaults.cpp:1063-1066](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/set_defaults.cpp#L1063-L1066))
and makes `ProcessAssertions` apply the top-level substitutions without
rewriting, beta-reduce, and apply the pass normalize
([process_assertions.cpp:130-153](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/process_assertions.cpp#L130-L153)).
That pass renames the symbols and sorts, and reorders and replaces the
assertions, with no proof
([normalize.cpp:1085](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/preprocessing/passes/normalize.cpp#L1085)).

Why it is wrong: the pass rewrites the benchmark without proofs, like the
passes whose options safe mode refuses. The normalized benchmark is printed
for the user, and no answer depends on it, as solving stops after
preprocessing. But it is a feature without proof support, and safe mode
lets it through only because an output tag is not an option that can be
marked as not supporting proofs.

**Suggested change:** in the safe options of `SetDefaults`, refuse
`-o normalize` with the message of the other options without proofs
("cannot use -o normalize in safe mode, as it does not support proofs").

What eikon does: it has no output tag `normalize`, no pass normalize and
no `BetaReduceNodeConverter`, which only that branch uses, so `-o
normalize` is an error ("unknown option for --output") where cvc5 prints the
normalized benchmark. compare-regress expects the difference on
regress0/printer/normalize.smt2.

## The API prints proofs in the formats that safe mode refuses

The option `--proof-format-mode` is expert, so safe mode refuses it, and
`get-proof` prints in its default format, CPC
([proof_options.toml:4-23](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/options/proof_options.toml#L4-L23)):

```
$ cvc5 --proof-format-mode=alethe input.smt2
(error "Fatal error in option parsing: expert option proof-format-mode cannot be set in safe mode.")
```

But `Solver::proofToString` takes the format as an argument, from
`modes::ProofFormat`, which has `DOT` and `ALETHE` too
([cvc5_types.h:472-484](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/include/cvc5/cvc5_types.h#L472-L484)), and
neither it nor `SolverEngine::printProof` checks it
([cvc5.cpp:7709-7727](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/api/cpp/cvc5.cpp#L7709-L7727),
[solver_engine.cpp:1624-1657](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/solver_engine.cpp#L1624-L1657)).
Linked with the safe build's library,

```c++
TermManager tm;
Solver s(tm);
s.setOption("produce-proofs", "true");
s.setLogic("QF_UF");
Term a = tm.mkConst(tm.getBooleanSort(), "a");
s.assertFormula(tm.mkTerm(Kind::AND, {a, tm.mkTerm(Kind::NOT, {a})}));
s.checkSat();
std::cout << s.proofToString(s.getProof()[0], modes::ProofFormat::ALETHE);
```

prints

```
(
(assume a0 (! (and a (! (not a) :named @p_1)) :named @p_2))
(step t0 (cl a) :rule and :premises (a0) :args (0))
(step t1 (cl @p_1) :rule and :premises (a0) :args (1))
(step t2 (cl) :rule resolution :premises (t0 t1))
)
```

and `modes::ProofFormat::DOT` prints the proof as a `digraph`. The C API's
`cvc5_proof_to_string` and the language bindings pass the format on the
same way.

Why it is wrong: what safe mode refuses as an option it should refuse
from the API too; otherwise the safe build runs, and must keep correct,
the Alethe post-processor and printer and the DOT printer, which the
command line cannot reach. `NONE` is different: `get-proof` of a
component (`:preprocess`, `:theory_lemmas`, ...) prints in it
([commands.cpp:1730-1748](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/parser/commands.cpp#L1730-L1748)),
so safe mode uses it.

**Suggested change:** in `Solver::proofToString`, in safe mode, refuse a
format other than `DEFAULT`, `CPC` and `NONE` with an API exception
("proof format alethe is not supported in safe mode").

What eikon does: its `modes::ProofFormat` has no `DOT` and no `ALETHE`, and
it has neither printer, so a program cannot ask for them.

## The nonlinear model check fixes a factor chosen in hash order

With MiniSat, the safe build gives no answer within 180 seconds on
[regress0/nl/issue10990-subst-model.smt2](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/test/regress/cli/regress0/nl/issue10990-subst-model.smt2),
whose expected answer is `sat`:

```
(set-logic ALL)
(set-option :check-models true)
(declare-fun a () Real)
(define-fun b () Real 1.0)
(declare-fun c () Real)
(assert (and (> b 0.0) (= 0.0 (* b (+ 1.0 (* a a c a))))))
(check-sat)
```

`cvc5 --sat-solver=minisat --tlimit=180000` prints `cvc5 interrupted by
timeout.` Declaring `c` before `a` makes it answer `sat` at once. With
CaDiCaL, the default, it answers `sat` at once in both orders, so cvc5's
test suite does not see this.

`-o lemmas` shows where the run is decided. After 16 lemmas, the model
check calls `NlModel::solveEqualitySimple` on the equality, whose monomial
`(* a a a c)` makes `a` and `c` the unconstrained factors. It collects
them in a `std::unordered_set` and fixes the first one it iterates to its
value in the model, then tries again
([nl_model.cpp:420-446](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/nl/nl_model.cpp#L420-L446),
[nl_model.cpp:505-528](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/arith/nl/nl_model.cpp#L505-L528)). Fixing `a` leaves
`1 + a0^3 * c = 0`, which is linear in `c` and is solved, and the model
check succeeds. Fixing `c` leaves `a^3`, which it cannot solve, so the
check fails, and the search goes on with tangent planes without end. On
the safe build the set iterates in the reverse of insertion, so the last
factor of the monomial, `c`, is fixed first. Declaring `c` first makes the
monomial `(* c a a a)`, so `a` is fixed first.

eikon, a port of this code whose hash table iterates in another order,
showed how much rides on that order before it made the change below. It
answered `sat` at once on the regression, but gave no answer when 1, 3, 5,
6 or 7 unused Boolean constants were declared first. A build of eikon that
fixed the last factor first gave cvc5's result on all 19 variants we
tried; one that fixed the first factor first answered `sat` on all of
them.

Why it is wrong: whether the model check succeeds depends on the
iteration order of a `std::unordered_set`, which the C++ standard leaves
unspecified, and here it decides between `sat` at once and no answer.
The choice also ignores which factor could be solved for once the others
are fixed.

**Suggested change**, which eikon makes
([src/theory/arith/nl/nl_model.rs](../src/theory/arith/nl/nl_model.rs),
`solveEqualitySimple`):

- Keep `unc_vars` and `unc_vars_factor` as vectors without repetition, in
  the order in which the loop over `msum` (a `std::map`) meets them.
- Before the loop that fixes a factor, stably sort `unc_vars_factor` by
  degree, highest first. A factor's degree is the most times it occurs in
  one `NONLINEAR_MULT` monomial of `msum`, and 1 if it occurs in none.
  Fixing the factors of higher degree first leaves a factor of degree one,
  when there is one, to be solved for.

```c++
std::vector<Node> unc_vars;         // was std::unordered_set<Node>
std::vector<Node> unc_vars_factor;  // was std::unordered_set<Node>
// insert: if (std::find(vs.begin(), vs.end(), v) == vs.end()) vs.push_back(v);
...
auto degree = [&msum](const Node& x) {
  size_t d = 1;
  for (const std::pair<const Node, Node>& m : msum)
  {
    if (!m.first.isNull() && m.first.getKind() == Kind::NONLINEAR_MULT)
    {
      d = std::max(d, static_cast<size_t>(std::count(m.first.begin(), m.first.end(), x)));
    }
  }
  return d;
};
std::stable_sort(unc_vars_factor.begin(), unc_vars_factor.end(),
                 [&](const Node& x, const Node& y) { return degree(x) > degree(y); });
```

On the input above this fixes `a` and solves for `c` whatever the
declaration order. With MiniSat, eikon answers `sat` at once on the
regression, on all 19 variants above (both declaration orders, 0 to 12
unused declarations, the conjunction dropped), and on
`(= 0.0 (+ 1.0 (* a a c d d e e)))` with 0 to 3 unused declarations,
where cvc5 gives no answer in 5 seconds.

What eikon does: the suggested change. compare-regress expects the
difference on this regression, where cvc5 runs out of time.

## `find-synth` orders the grammar's variables by hash order

`SolverEngine::findSynth` turns the free symbols of a grammar into
variables with `generalizeSygusType`, which collects them in a
`std::unordered_set` and makes the grammar's variable list in its order
([sygus_datatype_utils.cpp:574-590](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/datatypes/sygus_datatype_utils.cpp#L574-L590)). That
list is the sampler's order of variables
([sygus_sampler.cpp:155-163](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/sygus_sampler.cpp#L155-L163)), and with
`find-synth :rewrite` it decides which candidate rewrites are reported:
`CandidateRewriteFilter::filterPair` drops a pair when neither side has
its variables in that order
([sygus_sampler.cpp:335-365](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/sygus_sampler.cpp#L335-L365),
[candidate_rewrite_filter.cpp:73-117](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/candidate_rewrite_filter.cpp#L73-L117)).
On

```
(set-logic ALL)
(declare-fun x () Bool)
(declare-fun y () Bool)
(find-synth :rewrite ((S Bool)) ((S Bool (x y (and S S) (not S)))))
(find-synth-next)
(find-synth-next)
```

the safe build prints the same three rewrites with `x` and `y` declared
in either order, and with up to seven unused declarations before them (as
it does with a third variable `z`): there, a set this small iterates in
the reverse of the order the grammar first mentions the symbols. eikon,
whose hash table iterates in another order, reported three other rewrites,
each of them correct, and cvc5's when `y` was declared before `x`, before
it made the change below.

Why it is wrong: which rewrites `find-synth` reports depends on the
iteration order of a `std::unordered_set`, which the C++ standard leaves
unspecified, so another standard library, another hash function or a
larger grammar can change them.

**Suggested change**, which eikon makes
([src/theory/datatypes/sygus_datatype_utils.rs](../src/theory/datatypes/sygus_datatype_utils.rs),
`generalizeSygusType`): sort the symbols by node id, the order in which
they were made, before making the variables, as `PrintBenchmark` sorts the
symbols it declares:

```c++
std::vector<Node> svec(syms.begin(), syms.end());
std::sort(svec.begin(), svec.end());
for (const Node& s : svec)
{
  vars.push_back(NodeManager::mkBoundVar(s.getName(), s.getType()));
}
```

The variables then come in the order in which the symbols were declared.
This changes the rewrites reported on inputs like the one above.

What eikon does: the suggested change. Its output on the input above is
the same with up to seven unused declarations before it, with two or
three variables.

## Constant functions print with numbered variable names

```
(set-logic UFLIA)
(set-option :produce-models true)
(define-fun f ((x Int)) Int 7)
(check-sat)
(get-value (f))
```

prints `((f (lambda ((BOUND_VARIABLE_358 Int)) 7)))` on the safe build,
and `BOUND_VARIABLE_360` with two unused constants declared before `f`. A
function whose body is not constant keeps its variable: with
`(+ x 1)` it prints `(lambda ((x Int)) (+ 1 x))`. The rewriter turns a
constant lambda into a `FUNCTION_ARRAY_CONST`, and the printer prints that
through `FunctionConst::toLambda`
([smt2_printer.cpp:382-388](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/printer/smt2/smt2_printer.cpp#L382-L388)), which makes new
bound variables without names
([function_const.cpp:36-73](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/uf/function_const.cpp#L36-L73)); such a variable
prints as `BOUND_VARIABLE_` and its node id.

Why it is wrong: the printed model depends on how many nodes were made
before, so it changes with unrelated declarations and with changes to
cvc5's internals, such as a new kind. The regression
[regress0/define-fun-model.smt2](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/test/regress/cli/regress0/define-fun-model.smt2)
needs a scrubber for it. The models of declared functions name their
arguments `_arg_1`, `_arg_2`, ... instead
([theory_model.cpp:845-848](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/theory_model.cpp#L845-L848)).

**Suggested change**, which eikon makes
([src/theory/uf/function_const.rs](../src/theory/uf/function_const.rs),
`toLambda`): name the variables `_arg_1`, `_arg_2`, ... as the model
names the arguments of a function's value, with the overload of
`BoundVarManager::mkBoundVar` that takes a name:

```c++
Node v = bvm->mkBoundVar(BoundVarId::FUN_BOUND_VAR_LIST,
                         cacheVal,
                         "_arg_" + std::to_string(i + 1),
                         argTypes[i]);
```

What eikon does: the suggested change. It prints
`((f (lambda ((_arg_1 Int)) 7)))` for the input above, with or without
declarations before it. compare-regress expects the difference on
regress0/define-fun-model.smt2.

## Proofs declare their symbols in hash order

The CPC proof printer collects the symbols to declare with
`PrintBenchmark`, but asks it not to sort them, "to reduce overhead"
([eo_printer.cpp:995-1005](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/proof/eo/eo_printer.cpp#L995-L1005)).
`printDeclarationsFrom` then declares them in the order of a
`std::unordered_set`, which its own comment says should be avoided ("We
want to print declarations in a deterministic order, independent of the
implementation of data structures",
[print_benchmark.cpp:241-257](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/print_benchmark.cpp#L241-L257)). Every other user of
`PrintBenchmark` sorts. On

```
(set-logic QF_UF)
(declare-sort U 0)
(declare-fun p () U)
(declare-fun q () U)
(declare-fun r () U)
(declare-fun s () U)
(declare-fun f (U) U)
(assert (= p q))
(assert (= q r))
(assert (= r s))
(assert (not (= (f p) (f s))))
(check-sat)
(get-proof)
```

with `--produce-proofs`, the safe build's proof declares `s`, `r`, `f`,
`p`, `q`, in neither the input's order nor id order. eikon, whose hash
table iterates in another order, declared `q`, `f`, `s`, `r`, `p` before
it made the change below.

Why it is wrong: the text of a proof depends on the iteration order of a
`std::unordered_set`, which the C++ standard leaves unspecified, so it
can change with the standard library or the hash function. Tools that
compare or cache proofs see spurious differences.

**Suggested change**, which eikon makes
([src/proof/eo/eo_printer.rs](../src/proof/eo/eo_printer.rs)): construct
the printer's `PrintBenchmark` with sorting, its default
(`smt::PrintBenchmark pb(nodeManager(), &eprinter, true, &d_tproc);`). The
cost is one sort of the declared symbols per proof printed.

What eikon does: the suggested change. The proof of the input above
declares `p`, `q`, `r`, `s`, `f`, in the order of the input, with or
without declarations before it. On regress0/proofs/scope.smt2 and
regress0/proofs/issue10278-pf-clone.smt2 its proofs declare their symbols
in another order than cvc5's; compare-regress expects the difference.

## Congruence takes a prefix of an n-ary application for a term

The equality engine curries an application: it adds `(bvadd x y z)` as the
application of the prefix `(bvadd x y)` to `z`, and looks the prefix up as
it looks up any application, by its type and its two arguments. A prefix
has the type of the whole application, `APP_INTERPRETED` or
`APP_UNINTERPRETED`, so when the term `(bvadd x y)` is in the engine as
well, the lookup finds it and the two are merged by congruence. The
bit-vector theory registers three n-ary kinds for congruence in one engine,
`concat`, `bvmul` and `bvadd`. From `(bvadd x y) = (bvmul x y)` the engine
then concludes `(bvadd x y z) = (bvmul x y z)`.
[`addTermInternal`](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/uf/equality_engine.cpp#L381-L397) · [Application lookup](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/uf/equality_engine.cpp#L227-L250) · [`FunctionApplicationType`](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/uf/equality_engine_types.h#L269-L277) · [BV's congruence kinds](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/bv/theory_bv.cpp#L95-L106)

```
(set-logic QF_BV)
(declare-const x (_ BitVec 32))
(declare-const y (_ BitVec 32))
(declare-const z (_ BitVec 32))
(assert (= (bvadd x y) (bvmul x y)))
(assert (not (= (bvadd x y z) (bvmul x y z))))
(check-sat)
```

The safe build answers `unsat`, from the lemma
`(=> (= (bvadd x y) (bvmul x y)) (= (bvadd x y z) (bvmul x y z)))`
(`-o lemmas`, source `EXPLAINED_PROPAGATION`). The input is satisfiable,
with x = y = 0 and z = 1. With `--check-proofs` the safe build stops:
"The proof was incomplete due to an unhandled instance of proof rule
MACRO_SR_PRED_INTRO."

Why it is wrong: a proper prefix of an application is not a term. Merging
it with the term it spells is sound for one associative operator, but not
across two operators, whose prefixes of the same arguments are different
functions of the next argument.

No regression at the pin reaches it. With the engine instrumented, 181 of
the regressions merge a prefix with a term of its own operator (`str.++`,
`NONLINEAR_MULT`, `concat`, `bvmul`, `bvadd`), which is sound, and none
reaches a congruence between two operators.

We did not find this. It was reported as
[cvc5 issue #13435](https://github.com/cvc5/cvc5/issues/13435) and fixed by
[pull request #13437](https://github.com/cvc5/cvc5/pull/13437), merged on
2026-12-22 as
[bcb276a1](https://github.com/cvc5/cvc5/commit/bcb276a128df5db2523f3a764a3072250c59e616),
after the pin. The fix gives a proper prefix its own application type,
`APP_PREFIX_UNINTERPRETED` or `APP_PREFIX_INTERPRETED`, so that a prefix is
congruent only to prefixes. This entry goes when the pin moves past that
commit.

What eikon does: that fix (`FunctionApplicationType` in
[src/theory/uf/equality_engine_types.rs](../src/theory/uf/equality_engine_types.rs),
`addTermInternal` in
[src/theory/uf/equality_engine.rs](../src/theory/uf/equality_engine.rs)).
On the input above it answers `sat`, by default and with
`--no-check-proofs`. Before the fix eikon did what the safe build does:
`unsat` with `--no-check-proofs`, and by default the same incomplete-proof
error, so pathos was never asked. Like cvc5 after the fix, eikon no longer
concludes `(bvadd x y z) = (bvadd u v z)` from `(bvadd x y) = (bvadd u v)`
by congruence alone. The unit test
`prefixes_of_nary_applications_are_not_terms` checks both.
