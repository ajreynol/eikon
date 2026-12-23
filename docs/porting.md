# The rules of the port

These are the rules a port of a cvc5 file follows. Most are decided; the
questions still open are listed at the end of the section they belong to,
and are decided once, here, before the code depends on them.

## Current state

As of December 17, 2026, the safe-mode solver port is substantially complete
with MiniSat. All theories in scope are implemented, including arithmetic,
bit-vectors, datatypes, sets, strings and sequences, and quantifiers. The
solver includes both equality-engine modes, finite model finding, quantifier
elimination, SyGuS (including `find-synth`), abduction and interpolation,
model blocking, timeout cores and proof reconstruction. Proof checking
uses pathos in process by default.

### Regression comparison (2026-12-16)

With the pathos adapter extensions and `ProofNodeToSExpr`, none of the
3,053 regress0 command lines in 2,977 files stopped at unported code in
either proof mode. The comparison used MiniSat, eight workers and a
30-second limit per solver. Counting only runs on which cvc5 exited
successfully without an error, the results were

| Proof checking | cvc5 accepted | Identical output and exit | Expected differences | Other output differences | Slow |
| --- | ---: | ---: | ---: | ---: | ---: |
| On | 1,849 | 1,829 | 17 | 3 | 0 |
| Off | 1,889 | 1,870 | 15 | 3 | 1 |

The three output differences in each row were the declarations in two
printed proofs and the unnamed argument of a model value. The slow run,
`regress0/uf/iso_icl_repgen004.smtv1.smt2`, answered `unsat` in 71 seconds
on a longer run, as cvc5 did within the limit. No pair of returned verdicts
disagreed. The table excludes cvc5's rejected inputs, its 12 timeouts with
proofs and 8 without, and two proof failures in both solvers
(`tuple-project-proof.smt2` and `alpha-card-1-unsat.smt2`).

On December 17, eikon adopted stable declaration orders and variable names
for the three output differences, which `compare-regress` now expects.
Further fixes included checking global definitions and terms passed to
`simplify` and `get-value`, refusing `--strings-alpha-card`, and correcting
MiniSat's decision heap on user pop. Focused comparisons of the affected
regressions reported no unexpected differences. The table records the full
December 16 comparison, before those changes. See
[notes for cvc5 maintainers](cvc5-changes.md) and the
[expected differences](#what-must-match).

### Remaining work

- CaDiCaL is outstanding. Use `--sat-solver=minisat` for comparisons and
  ordinary non-incremental SMT solving until the CaDiCaL port is available.
- The pathos adapter has unsupported terms and types, and some proofs are
  refused. Broader CPC compatibility and the open questions about proof
  checking are described in [the rule for `unsat`](#the-rule-for-unsat).
  SyGuS synthesis and related commands require `--no-check-proofs` because
  cvc5 does not support full proof production for those queries.
- User plugins are unsupported, and the Rust API omits signal-safe
  statistics printing. The C, Java and Python bindings and features excluded
  by safe mode are outside the port's scope.
- Continue differential validation on larger corpora and other safe-mode
  configurations, fix regressions and improve performance and resource-count
  fidelity. The daily validation cadence is described below.

Earlier estimates and regression results are preserved in the
[progress assessment](#progress-assessment-2026-12-14).

## The reference

**cvc5 at the commit in [scripts/deps.lock](../scripts/deps.lock), built as
its `safe` build, is the ground truth.** eikon ports that revision's source
and is compared with that build's binary. When eikon and cvc5 differ, eikon
is wrong, unless cvc5 is: a bug in cvc5 is not copied (below).
[scripts/fetch-cvc5](../scripts/fetch-cvc5)
restores the source into `deps/cvc5` and builds `deps/cvc5/build/bin/cvc5`,
as [scripts/deps.json](../scripts/deps.json) says. Never edit `deps/cvc5`.

The current reference is cvc5 1.5.0, released on 2026-12-09 at
[`2a078f06`](https://github.com/cvc5/cvc5/tree/2a078f06930b52bdfaa46e31d8443504b2a98c63).

**pathos is pinned the same way.** scripts/deps.lock also pins
[pathos](https://github.com/daniel-larraz/pathos), whose verified checker
gives eikon's `unsat` ("The rule for `unsat`"), at `main` (decided by the
maintainer, 2026-12-14: the latest `main` when the pin moves, whose logos
agrees with cvc5's, below), now
[`98f7af80`](https://github.com/daniel-larraz/pathos/tree/98f7af801f10892a09e87abdfebd20b04c73c8ec)
of 2026-12-22. [scripts/fetch-pathos](../scripts/fetch-pathos) restores it
into `deps/pathos`, before eikon is built: Cargo.toml takes the checker,
the crate `pathos-compiled-checker`, from `deps/pathos/generated/cpc-checker`,
by path rather than from git, because pathos's repository has a second
package of that name (CpcMini's checker). fetch-pathos also builds the
`pathos` binary, which [scripts/check-pathos](../scripts/check-pathos) uses
to cross-check a proof's CPC text. check-pin checks that `deps/pathos` is at
the pin. Never edit `deps/pathos`.

**cvc5 and pathos agree on logos** (decided by the maintainer, 2026-12-23,
the discipline of telos's pin of cvc5). cvc5 proves in the CPC signature of
the [logos](https://github.com/cvc5/logos) commit it pins (`LOGOS_VERSION`
in `contrib/get-logos-checker`), and pathos's checker is compiled from the
signature of a logos commit (`generated/cpc-checker/GENERATED.md`).
scripts/deps.lock records both, as `cvc5.logos` and `pathos.logos`, and
check-pin requires pathos's to be cvc5's or a descendant of it with the
same signature (`install/defs/Cpc.cached.eo`); it fetches logos's history
into `deps/logos`, a bare repository, to check it. So the pins move
together: cvc5 to a commit of `main`, and pathos to a commit whose logos
agrees with the one that commit pins. At 2a078f06 they did not agree: cvc5
pinned logos 926cb3a1, and pathos 3782c7fc's checker was compiled from
03240ccd, whose signature has four more string rewrite rules, the
corrected `dt-collapse-tester` and `str.replace_all` evaluation that cvc5
took after 1.5.0.

**What is wrong in cvc5 is written down for cvc5.** Porting cvc5 file by file
is a close reading of it, and it finds things that are wrong: a bug, a check
that lets through what safe mode means to exclude, a message that suggests
an option safe mode refuses, code that nothing reaches. Each is recorded in
[cvc5-changes.md](cvc5-changes.md), which is addressed to cvc5's
maintainers: what happens at the pin, with an input that shows it, where in
cvc5's source, why it is wrong, and what we suggest.

**cvc5's bugs are not copied.** Once a bug is shown, on the binary or with
cvc5's own code, eikon does what cvc5 will do once it is fixed: usually the
change the entry suggests, as if cvc5 had made it. The place in eikon says
in a comment what cvc5 does, and names the entry; the entry says what eikon
does; the comparisons expect the difference; and it is listed below ("What
must match"). Behaviour that is only unusual, or that answers do not depend
on, is matched. What safe mode means to exclude but lets through is deleted
like the rest (below). When the pin moves, each difference is looked at
again: where cvc5 has fixed the bug, eikon follows cvc5's fix, and the entry
goes.

**Safe mode decides the scope, and what it excludes is deleted.** cvc5's
`safe` build (`configure.sh safe`) defines `CVC5_SAFE_MODE`: its
`--safe-mode` option defaults to `safe`, it is built without libpoly and
CoCoA, and some error messages differ. Safe mode turns off the theories and
extensions without full proof and model support, and allows at most one
regular option besides the defaults; the list at the pin is in
[`setDefaultsPre`](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/set_defaults.cpp#L134-L197),
and the kinds it rejects in input are in
[`IllegalChecker`](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/illegal_checker.cpp#L39-L167).

eikon is faithful to cvc5 within safe mode, and takes liberties in what it
deletes and simplifies because of safe mode, as ava6 does. What safe mode
excludes is not in eikon at all: not its solver, its kinds, type rules,
payload classes, type constructors, options, rewrites or tests. A cvc5
developer finds everything else where cvc5 has it. In detail:

- **Deleted:** the theories safe mode disables (floating point, finite
  fields, bags, separation logic), with their options modules, all of whose
  options are expert (process_assertions.cpp reads two of the finite
  fields' to run their preprocessing passes, `ff-disjunctive-bit` by
  default, which change nothing without finite-field terms); the extensions it rejects in any input
  (transcendental functions, `^`, `sqrt`, `iand`, `match`, nullables,
  relations, `set.map` and the other set operators that take a
  function, recursive function definitions, `declare-pool`, higher-order
  logic; cvc5 lets some through `simplify`, `get-value` and global
  definitions, see
  [cvc5-changes.md](cvc5-changes.md#simplify-and-get-value-accept-operators-safe-mode-refuses));
  oracles, whose option `--oracles` is expert; the extended set
  operators `set.universe`, `set.complement` and `set.comprehension`, which
  safe mode means to exclude (`--sets-exp` is expert) although cvc5 lets
  some inputs with them through
  ([cvc5-changes.md](cvc5-changes.md#extended-set-operators-get-past-safe-mode));
  codatatypes, likewise (`--datatypes-exp` is expert;
  [cvc5-changes.md](cvc5-changes.md#codatatypes-get-past-safe-mode));
  nested-recursive datatypes, likewise (`--dt-nested-rec` is expert), which
  eikon refuses when their sort is made
  ([cvc5-changes.md](cvc5-changes.md#nested-recursive-datatypes-get-past-safe-mode));
  set cardinality (`set.card` and the sets solver's cardinality extension),
  likewise (`--sets-card-exp` is expert), which cvc5's bounded integers
  build all the same
  ([cvc5-changes.md](cvc5-changes.md#bounded-integers-build-setcard-in-safe-mode));
  and code that only the libraries the safe build lacks reach (libpoly:
  irrational algebraic numbers, indexed root predicates, coverings; CoCoA;
  normaliz: `int.star-contains`). Kinds that nothing in cvc5 builds
  (`ARRAY_LAMBDA`, `BITVECTOR_ACKERMANNIZE_*`) go too. The API's kinds, sort kinds
  and methods for what is deleted go with it; the headers of
  [include/cvc5/cvc5_kind.rs](../include/cvc5/cvc5_kind.rs) and
  [include/cvc5/cvc5.rs](../include/cvc5/cvc5.rs) list them.
- **Not built:** tracing. The safe build is configured as the unrestricted
  one, with `ENABLE_TRACING` off
  ([ConfigUnrestricted.cmake](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/cmake/ConfigUnrestricted.cmake)),
  so `Trace(tag) << ...` evaluates nothing to its right and `TraceIsOn(tag)`
  is false
  ([output.h](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/base/output.h#L337-L348)),
  and the binary refuses `-t` ("cannot use trace messages in safe mode").
  Neither the `Trace` statements nor the code under `if (TraceIsOn(...))`
  are ported.
- **Simplified:** code that can run only under option values safe mode
  never has. An option that safe mode fixes (an expert option, an option
  that does not support proofs, one that `setDefaultsPre` sets) has its one
  value, and the branches for the others are deleted.
  **eikon has no expert option** (decided by the maintainer, 2026-12-16:
  never keep one). Safe mode refuses every expert option from the user, so
  in cvc5's safe build each is either fixed at its default or set by cvc5
  itself. A fixed one is not in eikon: the code that reads it uses its
  value, with a comment naming cvc5's option (`// eikon: --dio-turns is
  expert, so its value is its default.`), and its other values' branches
  go. One that cvc5 sets itself (the proof and unsat-core modes, the
  simplex pivot settings, `dt-share-sel`, `wf-checking`, ...) is an
  internal setting (decided by an assistant, 2026-12-16): an `undocumented` entry
  of its options file with no long name, help or alias, and a comment
  naming cvc5's option. No name reaches it (`set-option`, `get-option`,
  `getOptionInfo`, the command line, `--help`), mkoptions.py makes no
  conversion from a string for its modes, and SetDefaults sets it with
  `SET_INTERNAL!`, which notifies nothing, so `-v` and `-o options-auto`
  print no line for it. Its `WasSetByUser` is never true, except that the
  subsolvers that fix `dt-share-sel` set it, as cvc5's do. The three stream
  flags of the printer that are expert (`--flatten-ho-chains`,
  `--print-arith-lit-token`, `--print-skolem-definitions`) are internal
  settings too: the printers apply them to their streams (io_utils). Where a
  mode's type is needed without its option, it is declared where it is
  used: `ErrorSelectionRule` (src/theory/arith/linear/error_set.rs) and
  `ProofFormatMode` (src/smt/proof_manager.rs). mkoptions.py refuses the
  category `expert`, and the API's `OptionCategory` has no `EXPERT`. The
  option itself is otherwise kept, as `get-option` reads it, unless it belongs
  to what safe mode disables: the options of the expert extensions of
  theories that the safe options turn off (`--arith-exp`, `--uf-ho-exp`,
  ...), of the features without proof support that safe mode turns off
  (`--nl-cov`, `--bool-to-bv`, `--bv-to-bool`, `--solve-bv-as-int`,
  `--uf-symmetry-breaker`, `--cegqi-bv`, `--var-ent-eq-elim-quant`), and
  the options that only those, higher-order logic, codatatype
  bisimilarity or floating-point values (`--sygus-sample-fp-uniform`)
  read, are not in eikon, and neither is what cvc5's
  SetDefaults sets of them (decided by the maintainer, 2026-12-14: no
  trace of what safe mode excludes). So `-o options-auto` prints no line
  for them, and, as cvc5 prints the text of the value in its source, eikon
  prints eikon's (`true` where cvc5 prints `1`, `BVSolver::BITBLAST_INTERNAL`
  where cvc5 prints `options::BVSolver::BITBLAST_INTERNAL`); the one
  regression with that output, printer/print_options_auto, scrubs those
  lines, and compare-regress expects the difference. An option also goes when nothing
  reads it. The managed streams of `--out`, `--err` and `--in`, expert
  options, are the standard streams (`Env::output`, `Env::verbose`,
  `DriverOptions`), and managed_streams.{h,cpp} is not ported. Of what sets
  options, only what regular options reach is ported: `handleOption<double>`
  (every double option is expert), the opening of a managed stream, and
  the predicates of `--err`, `--trace`, `--rweight`, `--show-trace-tags`
  and `--strict-parsing` (which sets only the expert `--parsing-mode`) are
  not ([src/options/options_public_template.rs](../src/options/options_public_template.rs)).
  cvc5 sets `dt-share-sel` and `wf-checking` by name (the single invocation
  solver, the driver); eikon writes the internal settings.
  A branch for an option value that safe mode never has when the handler
  runs goes too (`checkBvSatSolver`'s check of a bit-vector solver other
  than `bitblast`, as `--bv-solver` does not support proofs). An option
  that takes effect only together with another regular option is fixed at
  its default too, as safe mode lets the user set one regular option:
  `--interpolants-mode` is `default` whenever `--produce-interpolants` is
  on, so the default grammars that `SygusInterpol` builds under its other
  values are not ported (cvc5-changes.md, "Code that nothing reaches"). In
  the parser,
  the lenient parsing mode (`--parsing-mode=lenient`) and the skolem
  symbols (`--parse-skolem-definitions`) go, as both options are expert;
  `--strict-parsing`, a common option, keeps the strict mode, which the
  parser reads from it where cvc5 reads `parsing-mode`. `--term-sort-overload`
  is expert and true, so the dummy terms that the symbol manager binds when
  it is false go, and `--fresh-binders` is expert and false.
  In the linear arithmetic solver (decided by an assistant, 2026-12-15, to
  confirm), only the dual simplex runs. The FC and SOI simplex procedures
  need `--use-fcsimplex` or `--use-soi`, and the approximate simplex
  `--use-approx` and GLPK, all expert; the attempt-solution simplex only
  imports the approximate simplex's solutions. At full effort,
  `solveRealRelaxation` runs the dual simplex with no pivot limit, which
  returns SAT or UNSAT, so `solveRelaxationOrPanic` never asks
  `selectSimplex(false)`, whose default is the SOI simplex, and
  `selectSimplex(true)` yields the dual simplex.
  So `fc_simplex`, `soi_simplex`, `attempt_solution_simplex`,
  `approx_simplex`, `simplex_update` and `tableau_sizes` are not ported,
  nor what only they use in the files that are (listed in each file's
  header), and the error set's selection rules are the minimum amount (the
  expert option's default) and the variable order. Their statistics are
  not registered, which changes only `--stats` (not compared). In
  TheoryArith, `--arith-exp` is off in safe mode, so a `POW2` term always
  raises the error that asks for it (without the hint), and the
  transcendental, `POW`, `IAND`, `PIAND` and `STAR_CONTAINS` kinds, which
  eikon does not have, are left out of the operator elimination, the
  equality solver's function kinds and TheoryArith's checks.
  With `--ee-mode=central`,
  [SetDefaults](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/set_defaults.cpp#L902-L908)
  enables the arithmetic equality solver. Safe mode refuses the expert
  option `--arith-eq-solver`, so the user cannot override this setting.
  Every theory that requests an equality engine then shares the central
  engine, including quantifiers, which use it as the master.
  [EqEngineManagerCentral](../src/theory/ee_manager_central.rs) therefore
  needs no separate master or per-theory engines. Arithmetic and arrays
  still explain their own propagations.
  In the theory of strings, these options fix what runs: `--seq-array` is
  `none`, so the array solver (`array_solver`, `array_core_solver`) and
  its strategy steps and model construction are not ported;
  `--re-elim` and `--strings-lazy-pp` do not support proofs, so regular
  expression elimination (`regexp_elim`) and the eager preprocessing of
  `StringsPreprocess` are not ported; `--re-inter-mode` is `none`, so
  `RegExpOpr::intersect` and what only it uses, and `RegExpSolver`'s
  intersection, are not; `--strings-re-derive-conf` and
  `--strings-re-posc-eager` are off, so the derivative conflicts and the
  eager unfolding of memberships in concatenations are not;
  `--strings-eager-len-re` is off, so the eager solver's length bounds from
  memberships are not; and `--strings-eager-reg`, `--strings-ff`,
  `--strings-len-norm`, `--strings-infer-sym` and
  `--strings-rexplain-lemmas` are on, and `--strings-infer-as-lemmas` and
  `--strings-rec-arith-approx` off, so only their branches are kept. The
  header of each file in `src/theory/strings/` lists what it leaves out.
- **BV inversion is restricted.** Safe mode forces `cegqiBv` and
  `varEntEqElimQuant` off, and eikon has neither option
  ([set_defaults.cpp:179-182](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/set_defaults.cpp#L179-L182)).
  The CEGQI inverter in `TermRegistry`, its model queries, witness generation,
  nonlinear projection and inequality solving are excluded. Equality inversion
  remains reachable through `QuantifiersRewriter::getVarElimEqBv`, the Boolean
  `MACRO_BOOL_BV_INVERT_SOLVE` rule and its proof reconstruction. These all call
  `TheoryBoolRewriter::getBvInvertSolve` on positive equalities, exclude CONCAT
  and construct `BvInverter` without a rewriter or witness query. Only those
  paths and the positive-equality condition-building branches are ported;
  standalone comparison conditions, negative-polarity branches, CONCAT solving
  and `mkDec` have no remaining safe caller. `mkMaxSigned` is retained: SyGuS
  instantiation also uses it. For example, the safe binary simplifies:

  ```smt2
  (set-logic ALL)
  (declare-const a (_ BitVec 8))
  (declare-const b (_ BitVec 8))
  (declare-fun P ((_ BitVec 8)) Bool)
  (simplify (forall ((x (_ BitVec 8)))
    (or (not (= (bvadd x a) b)) (P x))))
  ```

  to `(P (bvadd b (bvneg a)))`, while cvc5 refuses `--cegqi-bv` and
  `--var-ent-eq-elim-quant` for lacking proof support.
  Without inversion, CEGQI still instantiates bit-vector variables:
  `BvInstantiator` still turns a disequality or inequality into the
  equality at its boundary (which builds terms and draws random numbers),
  then falls back on model values, at full effort too when cvc5 sets
  `cegqiFullEffort` for a pure bit-vector logic; and the preprocessing of
  the counterexample lemma replaces extracts by fresh variables. So
  `--cegqi-full`, `--cegqi-bv-ineq` and `--cegqi-bv-rm-extract`, which that
  code reads, are kept; 41816ce had removed them as if only the inversion
  read them.
- **Logic names.** `LogicInfo` knows only the theories eikon has: a logic
  name that names a disabled theory or extension (`FP`, `FF`, the prefixes
  `SEP_` and `HO_`, cardinality constraints `C`) is not a logic name in
  eikon, and `set-logic` refuses it as it refuses junk, although the safe
  binary accepts the names `FP`, `FF` and `SEP_` and checks the terms it
  sees (decided by the maintainer, 2026-12-14: no trace of what safe mode
  excludes, and cvc5 should refuse them too;
  [cvc5-changes.md](cvc5-changes.md#safe-mode-accepts-logic-names-of-the-theories-it-disables)). So eikon
  refuses seven regressions of regress0 that cvc5 answers, whose logic
  names (`AUFBVFPDTNIRA`, `QF_FFDT`, ...) name a disabled theory that their
  terms do not use; compare-regress lists them as expected. Comparisons
  and sharing counts describe the theories built by eikon. `ALL` and `HORN`
  enable all of those theories. The arithmetic `T` suffix remains, as
  `SetDefaults` reads it (in `ALL` too, where it sets `--nl-ext=full`); the
  term layer excludes transcendental operators.
- **Kept**, although safe mode rejects it in input: what code that safe mode
  runs builds itself. `CARDINALITY_CONSTRAINT` (finite model finding),
  `int.pow2`,
  `int.ispow2` and `int.log2` (the RARE rewrites of bit-vectors, and of UF
  for `int.pow2`), array constants (models), `HO_APPLY` and function
  constants, and pools (`:pool` annotations need no `declare-pool`).

Before something is deleted, cvc5's source must show that safe mode rejects
every input that uses it and that no code safe mode runs builds it, and,
where it has a syntax, the reference binary must reject a small input that
uses it. The search covers the payload class as well as the kind, since
`mkConst` of a payload builds its kind without naming it, and the RARE
rewrite files as well as the C++. When in doubt, keep it. A file that leaves
something out says so, in a line that names it. Where cvc5 lets through what
safe mode means to exclude (its option is expert, or it has no proofs),
eikon deletes it all the same, and the leak goes into
[cvc5-changes.md](cvc5-changes.md).

Consequences. An input that uses something deleted is out of scope, and
usually an error in eikon too, but not at the same point or with the same
message: eikon's parser may not know the symbol. An input that cvc5 lets through although safe mode
means to exclude it is an error in eikon, where cvc5 answers. And every
enumeration (`Kind`, `TheoryId`, `InternalSkolemId`, proof rules, rewrites,
inferences and the rest) is numbered without what was
deleted, in cvc5's order: eikon does not pad them to keep cvc5's numbers.

That changes node ids, and how much it matters is judged at the granularity
at which eikon is to be compared with cvc5: the answer on each of cvc5's
regressions that safe mode admits, with its options, as telos compares them,
and the models and values they print. The `NodeManager` makes one node per
operator kind first, so every later node id is smaller than cvc5's by the
same number (126 at the pin), and the order of terms is unchanged; ids are
printed only for unnamed variables (`var_<id>`), which have not been seen in
a model or a value, in the names of the non-terminals of default SyGuS
grammars (`A_Int_<id>`), which `-o sygus-grammar` prints:
regress0/sygus/print-grammar.sy prints the same grammar with other numbers,
and compare-regress expects it, and in the names of unnamed bound variables
(`BOUND_VARIABLE_<id>`), as in the rewrites that `find-synth :rewrite_input`
prints for Boolean subterms of the input. (The arguments of constant
functions, which cvc5 prints with their ids, eikon names, below.) cvc5
also turns some of these
numbers into terms:
internal skolems carry their `InternalSkolemId`
(`SkolemManager::mkInternalSkolemFunction`) and quantifier attributes theirs
(`QuantAttributes::mkAttrInternal`), and proofs carry kinds, theories,
rules, rewrites, inferences and trust ids as integer constants
(`ProofRuleChecker::mkKindNode`, `BuiltinProofRuleChecker::mkTheoryIdNode`,
`mkInferenceIdNode`, `mkTrustId`, ...). Where eikon's number differs, it makes
a different small integer at the same moment. Whether that integer is new
can differ, which shifts the ids of later terms by one but not their order;
what changes is the order of that integer among the other terms. It can
therefore change which side of an equality a small integer ends up on, and
with that the search and the model, but not whether an answer is right. On
the testbed it may move a borderline case between an answer, `unknown` and a
timeout. A difference traced to it is recorded here; if there are many, this
decision is revisited.

**Nodes that left-out code makes** (decided by an assistant, 2026-12-15, to
confirm). Code that safe mode leaves out can still make nodes in cvc5 when
it is constructed, and keep them. A node that only it makes (a `PI`, a bound
variable of its own, a skolem) shifts the ids of later terms but not their
order, and is left out. A node that reachable code can make again later (a
constant such as `2` or `1/2`) is different: left out, it would be made
later in eikon than in cvc5, and order differently among the terms made in
between. eikon makes such nodes where cvc5's left-out code does, and keeps
them alive as long as it does, unused and commented. The first case is the
nonlinear extension, whose constructor builds the transcendental, IAND,
PIAND and POW2 solvers
([src/theory/arith/nl/nonlinear_extension.rs](../src/theory/arith/nl/nonlinear_extension.rs)),
and `NlModel::d_two`, which only the left-out quadratic analysis reads.
The second is the preprocessing passes: `ProcessAssertions::finishInit`
constructs every pass of cvc5's registry, including those safe mode
refuses. `bv-to-bool` makes `#b1` and `#b0`, and
`bv-to-int` (its `IAndUtils`) `0`, `1` and `2`, which eikon makes there
([src/smt/process_assertions.rs](../src/smt/process_assertions.rs));
`fun-def-fmf` and `ho-elim` each make a sort constructor of their own
(`@fmf-fun-sort`, `@ho-elim-sort`), left out, and no other pass's
constructor makes a node (counted on a build of the reference that prints
the ids made by each pass).

**ava6 is a map, not a reference.** [ava6](https://github.com/ajreynol/ava6)
strips cvc5 down to a fixed core close to safe mode. It shows the kind of
deletion eikon makes, and it is a quick way to see which code safe mode
probably reaches. It was forked from cvc5 in September 2026 and has since
been restructured (one central equality engine, CaDiCaL only, removed
options), so its behaviour is not cvc5's, and it deletes some things safe
mode keeps (sygus). Use it to find code, never to decide what eikon does or
deletes: that is decided from cvc5 at the pin.

**Re-pinning is deliberate.** Moving the commit in `scripts/deps.lock` is a
change of its own: it ports upstream's changes between the old pin and the
new one, and nothing else. The proposal's warning stands: the port fails if
porting does not outrun upstream change.

eikon follows one commit at a time: every ported file is the pinned commit's
file, the links into cvc5 name that commit, and
[scripts/check-pin](../scripts/check-pin) checks both, with the reference in
`deps/cvc5` and its build. Moving the pin, once the maintainer has chosen
the new commit:

1. `scripts/pin-diff <commit>` lists the changed cvc5 files that eikon
   ports, with the eikon files that port them, the generators and kinds
   files among them, and the entries of [cvc5-changes.md](cvc5-changes.md)
   that link into changed files.
2. Port those changes, file by file; leave out what safe mode excludes, as
   everywhere.
3. Look at each listed entry again. Where cvc5 has fixed the bug, eikon
   follows cvc5's fix and the entry goes; otherwise re-check it on the new
   binary and move its links to the new commit.
4. Move the commit and date in `scripts/deps.lock`, and the commit, date and
   version at the top of this section. Run `scripts/fetch-cvc5`,
   `scripts/check-pin`, then every comparison and the tests.

The pin has moved once: on 2026-12-09, from 3c7bf3e8 (2026-12-07) to the
release 1.5.0, whose 17 commits changed only what eikon had already deleted
(upstream removed `eqrange`).

Open: how often to re-pin, and on what trigger.

## What must match

Validation follows the daily cadence adopted on 2026-12-11. Routine commits
use formatting and compile checks plus focused
regressions when needed. Broad differential corpora, full unit suites and
assertion/Clippy configurations run through `scripts/check-daily` on main at
03:17 America/Chicago; failures are reviewed informally and do not impose a
new merge gate. The comparisons below describe coverage and available checks,
not a requirement to run every affected suite before each commit. Known
failures are tracked and fixed in focused follow-ups while independent
maintenance work continues. The fidelity, memory-safety and pathos acceptance
requirements still define the port.

**Verdicts and models.** On the same input and options, eikon gives the same
`sat`, `unsat` or `unknown` as cvc5, and the same values for `get-model` and
`get-value`. The options compared are the ones safe mode admits: the
defaults, and the defaults with any one regular option. eikon's defaults
check proofs ("The rule for `unsat`", below), so eikon is compared with
cvc5 given `--check-proofs` as well, and eikon given `--no-check-proofs`
with cvc5 as it is.

**An input that cvc5 rejects in safe mode is out of scope**, and what eikon
does with it does not matter (decided by the maintainer, 2026-12-14): eikon
holds no code, option or name for what safe mode excludes, not even to
refuse it as cvc5 does. So is an input that cvc5 lets through although
safe mode means to exclude it (above), which eikon, lacking the feature,
refuses. Two such leaks are features eikon does not have at all
(2026-12-17): the output tag `-o normalize`, whose pass rewrites the
benchmark without proofs ("`-o normalize` gets past safe mode";
compare-regress expects regress0/printer/normalize.smt2 to differ), and
the proof formats DOT and Alethe, which the API offers although the option
that selects them is expert ("The API prints proofs in the formats that
safe mode refuses"); eikon's `modes::ProofFormat` has `NONE`, `CPC` and
`DEFAULT`.

**Expert options are unknown to eikon** (decided by the maintainer,
2026-12-16; "Safe mode decides the scope", above). cvc5's safe build
refuses to set one, which eikon does too, as an unknown option, but answers
`get-option` and `getOptionInfo` for one, which eikon does not:
`(get-option :heuristic-pivots)` prints `0` on the reference binary and
`unsupported` in eikon, as for any unknown option, and `getOptionInfo`
throws. No regression that safe mode runs reads an expert option
(cli/regress0/options/stream-printing, which reads the channels, requires
unrestricted mode).

**User plugins are not supported** (decided by the maintainer,
2026-12-17, for now). eikon's API has no `Plugin` and no
`Solver::addPlugin`, and nothing in eikon calls a plugin: `Env` holds
none, and the notifications of SAT clauses and learned clauses that cvc5
sends to plugins (`TheoryProxy::notifySatClause`, MiniSat's learned
clauses) are left out. Only the API reaches plugins; the command line
cannot.

**Not compared:** the text of proofs (eikon's need only be accepted by
pathos), statistics, timing, and trace and debug output.

Same models means the same search, so the SAT solver has to make the same
decisions. The goal is to use a port of the version of CaDiCaL that cvc5 pins.
The maintainer expects to take it from a port made outside eikon (2026-12-10,
not settled yet), so nothing here ports it for now: the SAT solver factory
([src/prop/sat_solver_factory.rs](../src/prop/sat_solver_factory.rs)) stops
with an error for `--sat-solver=cadical`, the default. cvc5 can also search with
its copy of MiniSat (`src/prop/minisat`): it does so by default with
`--incremental`
([set_defaults.cpp:442-447](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/set_defaults.cpp#L442-L447)),
and whenever it is given `--sat-solver=minisat`, a regular option, also with
proofs. Safe mode bit-blasts into that same solver, as it sets `--bv-solver` to
`bitblast-internal`
([set_defaults.cpp:193-196](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/set_defaults.cpp#L193-L196)).
So under that option nothing needs CaDiCaL, and until it is there whole runs
can be compared with MiniSat on both sides. cvc5 always makes MiniSat's
`SimpSolver` ([src/prop/minisat/simp/simp_solver.rs](../src/prop/minisat/simp/simp_solver.rs)).
It simplifies the clauses before a check that is not incremental, has the
decision mode `internal` and produces neither proofs nor unsat cores. It
removes subsumed clauses and strengthens clauses by subsumption resolution,
and under `--minisat-simplification=all`, the default, it also eliminates
variables. SetDefaults lowers that mode to `clause-elim` when models,
assignments or model checks are produced, and in logics with arrays,
datatypes, strings, sets, bags, quantifiers or nonlinear arithmetic
([set_defaults.cpp:926-946](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/set_defaults.cpp#L926-L946)),
so no model comes from eliminated variables. With `(or a b)` and
`(or a (not b))` in QF_UF, `--sat-solver=minisat --produce-models` gives `b`
false, and with `--incremental` it gives `b` true. The unit tests in
[test/unit/prop/minisat.rs](../test/unit/prop/minisat.rs) reproduce both.
The MiniSat adapter takes the mode from the options as SetDefaults leaves
them: `SolverEngine::finishInit` runs SetDefaults, as cvc5's does, and a
test that makes a prop engine without a SolverEngine must set `clause-elim`
where cvc5 would.

**Terms are created in cvc5's order.** A term's id is the number of terms
created before it, cvc5 orders terms by id, and that order decides, for
example, which side of an equality comes first after rewriting:
`(simplify (= y x))` prints `(= x y)` when `x` was declared first. So eikon
creates terms when cvc5 does, frees them when cvc5 does (below), and a
difference in the order of terms is a bug, except where an enumeration is
numbered without what was deleted (above).

**Except where cvc5 is wrong.** These are the differences that come from
not copying a bug in cvc5 ([cvc5-changes.md](cvc5-changes.md) has each), and
how the comparisons treat them:

- Where cvc5's behaviour depends on the order of a hash table, eikon uses
  a stable order, and its code is the change suggested to cvc5 (decided
  by the maintainer, 2026-12-17). So far:
  - `NlModel::solveEqualitySimple` tries the unconstrained variables in the
    order of the monomial sum, and fixes factors from the highest degree
    down, leaving a factor of degree one to be solved for ("The nonlinear
    model check fixes a factor chosen in hash order"). With MiniSat, cvc5
    gives no answer on regress0/nl/issue10990-subst-model.smt2, and eikon
    answers `sat` at once, whatever the declarations before it.
    compare-regress expects the difference.
  - `generalizeSygusType` makes the variables of a `find-synth` grammar in
    the order of node ids, the order of declaration ("`find-synth` orders
    the grammar's variables by hash order"), so `find-synth :rewrite` can
    report other rewrites than cvc5, each of them correct.
  - `FunctionConst::toLambda` names the variables of a constant function
    `_arg_1`, `_arg_2`, ..., where cvc5 prints their ids ("Constant
    functions print with numbered variable names"): regress0/define-fun-model.smt2
    prints `(lambda ((_arg_1 Int)) 7)` where cvc5 prints
    `(lambda ((BOUND_VARIABLE_377 Int)) 7)`. compare-regress expects it.
  - The CPC printer declares the symbols of a proof sorted by node id
    ("Proofs declare their symbols in hash order"), so proofs can declare
    them in another order than cvc5 (regress0/proofs/scope.smt2 and
    regress0/proofs/issue10278-pf-clone.smt2, which compare-regress
    expects). Pathos accepts either order.

- The equality engine gives a proper prefix of a curried application its
  own application type, so that it is congruent only to prefixes, never to
  the term it spells ("Congruence takes a prefix of an n-ary application
  for a term"; cvc5 issue #13435, fixed after the pin, whose fix eikon
  takes). From `(bvadd x y) = (bvmul x y)` cvc5 concludes
  `(bvadd x y z) = (bvmul x y z)`: it answers `unsat` on a satisfiable
  input, or with `--check-proofs` fails its proof check, where eikon
  answers `sat`. A unit test checks it. No regression at the pin reaches
  the difference in answers: in an instrumented run of all of them, 181
  merge a prefix with a term of its own operator (`str.++`,
  `NONLINEAR_MULT`, `concat`, `bvmul`, `bvadd`), which eikon no longer
  does, and none reaches a congruence between two operators.
  compare-regress finds the same output on those 181 in both proof modes,
  so it expects no difference. `--equality-engine` builds no application of
  more than two arguments, so it cannot show one.
- MiniSat keeps a discovered root conflict across a budget-limited check
  ("MiniSat can lose a root conflict when its budget expires"). A subsequent
  unrestricted backend check reports the conflict.
- MiniSat clears the decision level of every backtracked assignment
  ("MiniSat reports a decision after backtracking over it"). The unit test
  checks that `isDecision` is false after the variable leaves the trail.
- MiniSat writes no progress table to standard output under `-v` ("MiniSat
  writes its progress table to standard output"). compare-regress drops
  those lines from cvc5's output (regress0/sygus/issue5512-vvv.sy runs with
  `-vvv`).
- A user pop drops the lemmas MiniSat queued above the popped level ("MiniSat
  keeps queued lemmas across a user pop"). No input is known to reach the
  difference in the safe build.
- The theory proxy gives the zero-level learner a literal's decision level,
  the SAT context's level minus the user context's ("The zero-level learner
  learns nothing after a user push"). After a user push or a
  `check-sat-assuming` in incremental mode, cvc5 learns nothing, so
  `get-learned-literals` and `-o learned-lits` print less than eikon's. A
  unit test learns a literal MiniSat propagates at level 0 after a user
  push. No comparison runs whole solves yet.
- `ProofNodeUpdater::preSimplify` merges the premise of a one-child
  `AND_INTRO` into an `AND_ELIM` only if it proves the same fact ("Pre-
  simplification loops on AND_ELIM over a one-child AND_INTRO"). cvc5 loops.
  No input is known to reach it.
- A SyGuS assertion `(= x t)` over a `declare-var` is refused for its free
  variable outside incremental mode too ("A SyGuS assertion of an equality
  skips the free-variable check"). cvc5 solves for `x` as for a constant
  and can print a wrong solution.
- `utils::checkClash` compares constructor indices, so a parametric
  constructor does not clash with its own ascription ("A parametric
  constructor clashes with its own ascription"). The comparison links the
  corrected `theory_datatypes_utils.cpp`. Rewritten terms always carry the
  ascription, so answers do not change.
- Bounded integers keep the set as the range of a variable bounded by a
  set membership, and make no new bound, strategy or lemma for a set that
  depends on other quantified variables ("Bounded integers build
  `set.card` in safe mode"). cvc5 asserts the cardinality of such a set
  and stops with the set-cardinality error, or, in a logic without
  arithmetic such as `UFFS`, with the error for the integer bound it makes;
  eikon answers. Since cvc5 gives an error, the comparisons count these
  inputs as refused; eikon keeps the error a ground set gives in `UFFS`.
- A large finite cardinality prints as `>= 2^64`, where cvc5 prints 2^64
  ("Printing a large finite cardinality"). compare-arith and compare-nodes
  print eikon's form for cvc5.
- A copy of a `SetEnumerator` keeps the elements it has drawn ("Copying a
  set enumerator loses the elements it has seen"). No comparison copies one
  that has drawn any.
- `TypeEnumerator` has no check in `isFinished`, and the check of
  `operator*` with the `assertions` feature on every compiler
  ("TypeEnumerator's checks create nodes, on some compilers"). It makes no
  nodes, so compare-nodes `--assertions` expects cvc5's ids.
- The tester's type rule checks its operator ("The tester's type rule does
  not check its operator"); the rule of `@bv` does not write to a null error
  stream ("A type rule writes to a null error stream"); the rule of pool
  annotations writes its errors to the error stream, the add-to-pool one
  with a message of its own ("A pool annotation's type error names another
  attribute"). On these cvc5 crashes, accepts an ill-typed term, or throws
  where it should return the null type; compare-nodes builds none of them.
- The output language `ast` prints as `LANG_AST`, where cvc5 prints
  `undefined_language` ("`get-option` prints the AST output language as
  `undefined_language`"), and there is no output language `smt2-tptp`,
  which cvc5 accepts and then aborts at its first output, nor the two
  options of TPTP models, which nothing reads ("The output language
  `smt2-tptp` aborts at its first output"). compare-generated leaves the two
  options out of cvc5's tables; no regression uses them or `smt2-tptp`.
- `DidYouMean::getMatch` with no words returns no match, where cvc5 reads
  an empty vector ("`DidYouMean::getMatch` reads an empty vector"). No
  caller in cvc5 has no words; compare-arith gives it at least one.
- The AST printer prints `EmptyCommand(`, `EchoCommand(` and
  `DatatypeDeclarationCommand([`, where cvc5 prints `Emptycvc5::Command(`
  and the like ("The AST printer prints `cvc5::Command` in command names").
  Only `--output-language ast` with `-o raw-benchmark` shows them; no
  regression uses that, and compare-nodes prints no commands.
- A selection from a tuple through a shared selector prints the index of
  its component, where cvc5 prints 0 ("A shared selector of a tuple prints
  as that of its first component"). Only SyGuS makes shared selectors, and
  we know of no solver output that prints one of a tuple. The datatype
  comparison compiles cvc5's SMT-LIB printer with the documented correction;
  the base comparison still avoids these terms in its printer cases, and
  [printer_differences.rs](../test/unit/printer/printer_differences.rs)
  tests eikon's.
- `mkPurifySkolem` purifies an `SEXPR` as it does any term, where cvc5
  purifies its children ("`mkPurifySkolem` splits a symbolic expression").
  No input purifies an `SEXPR`; compare-nodes purifies none.
- With `--expr-depth`, a quantifier, `lambda` or `witness` at the depth
  limit prints as `(forall (...))`, where cvc5 prints it whole ("A binder at
  the depth limit is printed in full"). Only output with `--expr-depth` set
  shows it, which no regression sets; compare-nodes prints no binder at the
  depth limit, and
  [printer_differences.rs](../test/unit/printer/printer_differences.rs)
  tests eikon's.

- A verbosity from 2^31 to 2^32 - 1 leaves warnings on, where cvc5 turns
  them off ("A verbosity of 2^31 turns warnings off"). No regression sets
  such a verbosity; [options_public.rs](../test/unit/options/options_public.rs)
  tests eikon's.
- With assertions, the pre-rewrite type check compares the input and result
  before replacing the input, where cvc5 replaces it first and compares the
  result with itself ("The pre-rewrite type assertion compares the result
  with itself"). The safe build disables assertions, so answers are unchanged.
- With assertions, the evaluator compares its result to rewriting after
  substitution only when both results are constants of the same type.
  cvc5's assertion also compares constants to nonconstant normal forms
  that can be equivalent ("The evaluator asserts equality of different
  equivalent rewrite results"). Returned values still match the safe build.
- With assertions, polynomial reconstruction permits an Int monomial in a
  Real polynomial after normalizing away TO_REAL. cvc5's assertion rejects
  this valid arithmetic promotion ("Polynomial normalization rejects Int
  monomials in Real polynomials"). The normal forms still match the safe
  build; the comparison retains the mixed case.
- `ProofStepBuffer::popStep` removes both the conclusion and its symmetric
  (dis)equality from the uniqueness set ("Popping a proof step leaves its
  symmetric conclusion in the uniqueness set"). cvc5 leaves the reverse fact
  present and can reject a valid step after popping. `BufferedProofGenerator`
  proves the stored orientation before adding symmetry ("Buffered proof
  generation assigns a reversed conclusion to the original step"). cvc5
  attaches a reversed conclusion to the original rule. These changes repair
  internal proof construction; no differing SMT verdict has been established.
  `--proof-database` links corrected implementations and separately reproduces
  both pinned failures.
- An eager conflict with explicit premises is closed over those premises and
  the conflict formula, proving the negation of their conjunction ("An eager
  conflict with premises is cached under a different conclusion"). cvc5's
  helper instead returns a trust node whose claimed conclusion differs from
  its cached proof. The current bitblast caller passes no explicit premises;
  no incorrect solver verdict has been established. `--proof-database`
  retains the pinned helper under a separate name, checks the mismatch, and
  compares corrected construction. Its contradiction step is also checked by
  cvc5's actual Boolean rule checker. Probe statistics are isolated from the
  ordinary comparison.
- The proof updater keeps a child when merging it would make the current node
  its own child ("Proof merging can make a node its own child").
  `--proof-database` compares the corrected post-visit replacement. The
  reproduction uses an internal callback.
- The SAT proof post-processor blocks the SAT node it updates as well as the
  imported CNF proof ("CNF proof post-processing re-enters imported proofs").
  `--proof-database` checks that a second traversal preserves the imported
  premise in eikon and rewrites it in pinned cvc5.
- `CnfStream` maps each nested `NOT` to the complement of its child's SAT
  literal and uses `negate()` for the reverse mapping of the opposite polarity
  ("CNF conversion can look up an unmapped nested negation" and "Lazy CNF
  reverse mapping can retain an expired term"). The reference reproductions
  call `CnfStream` directly. The Rust CNF tests check both corrections and
  compare ordinary Boolean clause sequences against the pinned implementation.
- `ArithMSum::isolate` returns failure when constructing an equality would
  round a Real right side to Int, where cvc5 floors it and so introduces
  solutions ("Integer isolation floors a Real expression and weakens an
  equality"). The extended rewriter uses it, so cvc5 can answer `sat` for an
  unsatisfiable input with `--mbqi`, and give a wrong answer to `get-qe`. The
  verdicts then differ, and eikon's is right. The coefficient/value overload
  retains the exact side. compare-nodes links cvc5's side with the suggested
  change, and `--arith-msum` also runs the code at the pin, after its exact id
  checks.
- The arithmetic safe-approximation named rule returns null when no
  approximation exists, where cvc5 constructs a comparison with a null
  operand and crashes ("Arithmetic safe approximation builds a null operand").
  Recursive arithmetic entailment compares the rewritten approximation with
  its input before recursing, avoiding cvc5's MULT/NONLINEAR_MULT cycle
  ("Recursive arithmetic entailment loops between nonlinear product forms").
  The entailment comparison reproduces both crashes in isolated processes
  and checks that Rust returns failure; ordinary cases still compare ids
  and terms exactly.
- A star includes an intersection if it includes one of its operands, where
  cvc5 looks only at the star's body and so misses some ("Regular expression
  inclusion in a star forgets the intersection case"). eikon can then make a
  rewrite or find a conflict that cvc5 misses, which can change how soon an
  answer comes, and which model. compare-nodes links cvc5's side with the suggested change, and
  `--regexp-entail` also runs the code at the pin and lets only it miss
  inclusions.
- The extended rewriter simplifies an equality of clauses whose atoms are one
  among the other's whichever clause was made first, where cvc5 misses it when
  the larger was ("Subsumption in an equality chain depends on which clause is
  older"). eikon can then give a smaller answer to `get-qe`, enumerate fewer
  equivalent SyGuS terms, or instantiate differently with `--mbqi`.
  compare-nodes links cvc5's side with the suggested change, and
  `--extended-rewriter` also runs the code at the pin on the two orders.
- A statistic that refers to a value elsewhere follows the one it was given
  last ("Statistics stay at their first value after reset-assertions"). No
  comparison registers one twice.
- The four `STR_OVERLAP_*` rules rewrite only concatenations, where cvc5 also
  takes other terms with as many children for them, and can then change a
  term's value, or crash ("The overlap rules take any term for a
  concatenation"). No input shows it in cvc5. `--strings-rewriter` asks
  cvc5's side for these rules on concatenations only, and checks in isolated
  processes that cvc5 is wrong on two other terms and that eikon does not
  rewrite them.
- `StringsEntail::stripConstantEndpoints` concludes nothing from the empty
  string where `(str.from_int i)` ends one of several components; cvc5 reads
  past the end of its characters and crashes ("Stripping endpoints reads a
  character of the empty string"). No input shows it in cvc5.
  `--strings-rewriter` compiles cvc5's function with the change, checks in
  isolated processes that the pinned function crashes, and that cvc5's
  corrected function and eikon's strip nothing.
- The evaluator evaluates `str.indexof` from a start beyond the string to -1,
  where cvc5 takes the start modulo 2^32 ("The evaluator takes the start of
  `str.indexof` modulo 2^32"). Answers do not change, as the rewriter is
  right, but eikon can justify a rewrite by evaluation where cvc5's proof has
  a trusted step. compare-nodes links cvc5's side with the suggested change,
  and `--evaluator` also runs the evaluator at the pin.
- `RewriteRuleId::EvalUltBv`, `NegoEliminate`, `SdivoEliminate`, `SltSelf`
  and `UltSelf` print their
  names instead of aborting ("The BV
  rewrite-rule printer omits EvalUltBv"). The safe build disables traces,
  so normal rewriting does not print it. `compare-generated` applies the
  documented correction to the internal enum's printer table.
  `UsuboEliminate` also prints its own name, where cvc5 prints
  `SsuboEliminate`; the same entry and comparison correction cover it.
- The builtin proof checker reads a constant as a Boolean only if it is
  one, in `MACRO_SR_PRED_INTRO` and `SCOPE`, where cvc5 reads the value of
  an integer as a `bool` and proves an integer by `MACRO_SR_PRED_INTRO`
  ("The builtin proof checker reads other constants as Booleans"). cvc5
  makes these steps with formulas only, so answers do not change.
  `--equality-engine` checks two such steps and expects the difference.
- The quantifier proof checker checks the sorts and binder conditions of
  `INSTANTIATE` and `ALPHA_EQUIV` before substituting. `--equality-engine`
  expects a rejection for two steps that the pinned checker accepts
  ("Quantifier proof steps can capture variables").
- `IllegalChecker` caches a traversal after it succeeds. `--equality-engine`
  expects both attempts to reject an array constant in an assertion and an
  equality involving a defined function. The pinned checker rejects each
  input on the first attempt and accepts it on the second
  ("Illegal assertions can pass a second check").
- `IllegalChecker` checks the assertions after the global definitions join
  them, in `SmtDriver::getNextAssertionsInternal`, so that
  `refreshAssertions` (`get-timeout-core`, `get-interpolant`, `get-abduct`,
  `simplify` with substitutions, `push`) checks them too, where cvc5 checks
  in `checkSat`, before they join ("Safe mode checks the assertions before
  global definitions join them"). It also checks the terms of `simplify`
  and of the user's `get-value` ("`simplify` and `get-value` accept
  operators safe mode refuses"). So eikon refuses with an error inputs that
  cvc5's safe build answers: an illegal term (`int.pow2`, `int.log2`, an
  array constant) in a definition under `--global-declarations`, in the
  input of `get-timeout-core`, or in a `simplify` or `get-value` term. Under
  `--incremental` an assertion with one is refused at the `push` after it,
  where cvc5 refuses it at the next `check-sat`.
- A user pop removes the variables it retires from MiniSat's decision heap,
  where cvc5 keeps them, so that the heap orders the remaining variables by
  their own scores ("A user pop leaves retired variables in MiniSat's
  decision heap"). Decisions after a pop can then differ from cvc5's; no
  output differs on the 1060 regressions of regress0 and regress1 that pop,
  check assumptions or run incrementally, with or without proofs.
- After `get-timeout-core`, `get-value` and `get-model` apply this solver's
  top-level substitutions before asking the subsolver that answered, so a
  symbol that preprocessing solved has its solved value, where cvc5 gives
  it any value ("The model after `get-timeout-core` forgets the solved
  variables").
- The context manager notifies a user push as a push and a pop as a pop
  ("The context manager notifies a push as a pop, and a pop as a push").
  Only the messages of errors that the API's own checks pre-empt differ,
  so no input shows it.
- `Solver::declareDatatype` names its argument `ctors` in the error for a
  null or foreign constructor declaration, where cvc5 names it `ctorsr`
  ("A misspelt argument name in an error message"). Only a program that
  calls the API reaches it; the parser never passes such a declaration.
- The smt2 lexer's error for a rational literal without digits after its
  `/` says "following /", where cvc5 says "following ." ("A parse error
  that names the wrong character"), and the token
  `GET_MODEL_DOMAIN_ELEMENTS_TOK` prints its name, where cvc5 prints
  `Unknown Token (57)` ("A token without a name"; no error shows that
  token). Only messages differ.
- The driver prints an `internal::Exception` that reaches `main` as it does
  an API exception, `(error "...")`, and exits with 1, where cvc5
  terminates and aborts ("A large `--tlimit` terminates cvc5 on macOS").
  Two input files show it (`Too many input files specified.`); a limit too
  long for `setitimer` does not arise in eikon, whose time limit is a
  thread.
- With `--interactive` and input from a pipe or a file, the shell parses a
  last line that has no line break, where cvc5 drops it ("The interactive
  shell drops a last line without a line break"): eikon answers the
  command on that line.
- Expanding a macro resolution step whose first crowding literal is
  eliminated by its second premise factors the first premise, where cvc5
  checks a resolution of it alone and crashes ("Eliminating crowding
  literals resolves a single premise"). No input is known to reach it on
  the binary; test/unit/boolean_proofs.rs compares eikon's steps with
  those of cvc5's function with the change.
- With `--relevant-triggers`, the relevance module counts the quantified
  formulas each function symbol occurs in, where cvc5 counts none
  ("`--relevant-triggers` has no effect"): eikon makes only the single
  triggers whose symbol occurs in the fewest quantified formulas, where
  cvc5 makes all of them. Of cvc5's regressions, only
  regress1/quantifiers/smtlibe99bbe.smt2 sets the option; on it eikon
  answers `unsat` after 59 seconds, where cvc5 answers in 0.1 second
  (with the change undone, eikon makes cvc5's instances), and
  compare-regress expects the difference.
- When the elimination of a quantified formula nested in a `get-qe`
  argument fails, eikon leaves the formula in place, where cvc5 puts its
  negation there ("A failed nested quantifier elimination negates the
  formula"). It takes a nested query that fails, as under a per-query
  limit; no regression shows it.
- With proofs, `get-instantiations` and `--dump-instantiations` after an
  `unsat` list the skolemizations of the refutation, as cvc5 lists them
  without proofs, where cvc5 with proofs lists none ("Instantiations dumped
  from a proof leave out the skolemizations"). regress1/quantifiers/
  dump-inst.smt2 and dump-inst-i.smt2 show it with proofs checked, and
  compare-regress expects the difference.
- `get-qe` and `get-qe-disjunct` count as queries: without
  `--incremental`, eikon refuses them after a query and refuses any query
  after them, as it refuses a second `check-sat`, where cvc5 answers, under
  the formula that the earlier query left asserted ("A get-qe query stays
  asserted without `--incremental`"). Of cvc5's regressions,
  regress0/quantifiers/qe-closed-str-re.smt2 makes two `get-qe` queries
  without the option; cvc5's answers there are right, as its first query
  leaves a satisfiable formula, and compare-regress expects the difference.
- eikon refuses `--strings-alpha-card` (and `set-option
  :strings-alpha-card`), as safe mode refuses a regular option that does
  not support proofs, where cvc5's safe build accepts it (decided by the
  maintainer, 2026-12-17, for now; eikon may support it later). With
  another cardinality, the eager reduction that an `unsat` answer rests on
  concludes the option's cardinality, which cvc5's checker accepts and
  pathos rejects, as CPC fixes the alphabet ("`--strings-alpha-card` gives
  `unsat` answers that CPC proofs cannot justify"). In eikon's
  strings_options.toml the option is regular, not common, with
  `no_support = ["proofs"]`, so `--help` lists it among the regular
  options. The code that reads its value is kept, so that supporting it
  again is a change to the options file. The five `alpha-card`
  regressions of regress0/strings show it, and compare-regress expects the
  difference.
- With proofs (eikon's default), clausification spends a `CnfStep`
  resource per `ProofCnfStream::convertAndAssert`, as it does without,
  where cvc5's spends none ("Proof-producing clausification spends no
  resources"), and 3 more when `PropEngine::finishInit` asserts `true` and
  `(not false)` through it. So under `--rlimit` or `--rlimit-per` eikon
  with proofs checked may stop earlier than cvc5 with `--check-proofs`;
  without proofs both spend the same. `--stats` (not compared) shows the
  steps.
- When a binder shadows a bound variable that a `let` term in scope uses,
  the parser's fresh variable is named `x@1` (the first `x@k` whose name
  and sort it has not used), where cvc5 names it `x`, so that CPC proofs
  print it and the variable it shadows as the same `(@var "x" T)` and
  pathos rejects them ("Two bound variables of one name and sort are one
  in a CPC proof"). So eikon answers `unsat` with its proof checked on
  regress0/quantifiers/issue11066-fresh-binders-err, and terms and proofs
  that print the variable differ from cvc5's.
- With proofs checked (eikon's default, `--check-proofs` for cvc5), the
  subsolvers that cvc5 means to run without checks (`disableChecking`:
  model-based instantiation, nested quantifier elimination, SyGuS
  verification, the model and unsat-core checkers) produce and check no
  proofs in eikon, where cvc5's safe build turns `check-proofs` back on in
  each ("Subsolvers check proofs in safe mode after `disableChecking`").
  Answers do not change where cvc5's checker accepts its subsolvers'
  proofs; eikon is spared sending them to pathos, which stopped it on
  regress1/quantifiers/ufdt-solve-model-built.smt2 with `--mbqi` where
  cvc5 answers `unknown`.
- In SyGuS by examples, `SygusUnif::constructBestConditional` keeps its
  random index within the conditions ("`SygusUnif::constructBestConditional`
  checks its index one too high"). cvc5 reads past them only on a draw of
  1.0, about once in 2^54, so no comparison sees the difference.
- `find-synth :rewrite_unsound` gives its enumerator the callback that
  keeps terms whose rewritten form it has seen, which cvc5 makes too late
  to use ("find-synth :rewrite_unsound skips the terms that rewriting makes
  redundant"). The rewrite verifier then tests more terms: on a grammar
  with `bvlshr`, which the evaluator does not evaluate, eikon prints at
  `-v` the warnings that cvc5 prints only with `--sygus-rewriter=none`. An
  unsound rewrite of cvc5's that only those terms show would also be found
  by eikon alone. No regression that safe mode admits reaches the verifier.
- The SyGuS sampler keeps its sample points distinct, where cvc5's check
  for duplicates never finds one ("`SygusSampler::PtTrie::add` accepts
  duplicate sample points"). A duplicate is drawn again, which can move
  later random draws and so the rewrites that `find-synth :rewrite`
  reports; no regression's output changes.
- Grammar normalization compares a constructor that is not a plain lambda
  by the extended rewrite of its generic term, where cvc5 compares the
  term unrewritten ("Redundant grammar constructors are compared
  unrewritten unless their operator is a plain lambda"). eikon drops more
  redundant constructors, such as `(<= 0 I)` beside `(>= I 0)`, so
  `-o sygus-grammar` prints smaller grammars and the enumeration order can
  change. No regression's output changes.
- With `--produce-difficulty` or `--dump-difficulty`, the difficulty
  manager walks each lemma as a DAG, counting the times cvc5's walk of it
  as a tree meets each literal, where cvc5's walk takes time and memory
  exponential in the sharing of the lemma ("The difficulty manager walks a
  lemma as a tree"). The difficulties are cvc5's, unless the reason of an
  atom changes between two of cvc5's meetings of it in one lemma, which no
  comparison has shown. On a bit-blasted `bvurem` of 7 bits cvc5 runs out
  of memory where eikon answers; regress0/aufbv/bug509.smtv1.smt2 with
  `--dump-difficulty`, not one of its options, shows it (eikon: 0.12 s and
  37 MB).

**Random choices are libc++'s.** cvc5's `Random` and the `std::shuffle`
it is given to draw from `std::mt19937_64`, whose numbers the C++ standard
fixes, through distributions whose algorithms it leaves to the library.
libstdc++ has other algorithms than libc++, which the reference build uses,
so cvc5 built with it need not choose as the reference build does from the
same seed. eikon makes libc++'s choices
([src/base/std_random.rs](../src/base/std_random.rs)), and compare-arith
checks them against cvc5's `Random` compiled with libc++. That libc++ is
the system's (the Command Line Tools' LLVM 21), which `scripts/deps.lock`
does not pin, as with GMP (below).

Where cvc5's own output depends on memory addresses or on the iteration
order of a hash table, cvc5 is not deterministic across builds, and "the
same model" is not defined there. Such places are recorded as found, and
matched once upstream fixes them (the pinned commit is one such fix).

**Errors need not match word for word.** Where cvc5 reports an error on an
input in scope, eikon reports one, but its message, and for an input out of
scope its point, may differ. The same holds for other minor details of
output, which are decided as they come up and recorded here.

The parser keeps cvc5's messages but for what safe mode excludes. It does
not declare the symbols and sorts of the deleted theories and extensions
(`Float32`, `fp.add`, `(_ FiniteField 3)`, `bag.union_max`, `set.universe`,
`rel.join`, `real.pi`, `iand`, `nullable.some`, `match`, `lambda`, `->`, the
skolem symbols, ...), nor the commands `declare-codatatype(s)` and
`declare-heap`, so an input with one is a parse error ("Symbol ... not
declared", "Expected SMT-LIBv2 command") where cvc5 rejects it later, or, for
the leaks of cvc5-changes.md (a sort declared but not asserted, `declare-heap`,
codatatypes), answers. Nor does it reserve their names: a user may declare
`sin` or `fp.add` in `ALL`, which cvc5 refuses as "shadowing a theory function
symbol", and the sort `Table`. Its errors that suggest the logic prefix
`HO_`, which safe mode refuses, keep their reason without the hint
("Safe-mode errors suggest options that safe mode refuses"). A logic name
that names what safe mode excludes is refused when `set-logic` reads it
(above).

`LogicInfo::setLogicString` installs the new logic after successful parsing.
`disableEverything` resets to an unlocked propositional logic. The native
tests cover both differences from the pin.
[Logic parsing](cvc5-changes.md#reparsing-a-logic-name-keeps-old-arithmetic-settings) ·
[Logic locking](cvc5-changes.md#disabling-all-theories-unexpectedly-locks-the-logic)

`EqProof::addToProof` accepts either orientation of equality to `false` when
expanding a theory disequality. It also orients a substituted disequality
before adding the final step. Eager proof tests reproduce both cases, and
`--equality-engine` compiles cvc5's `eq_proof.cpp` with both changes.
[Theory disequality](cvc5-changes.md#theory-disequality-expansion-misses-false-on-the-left) ·
[Substitution orientation](cvc5-changes.md#reversed-disequality-substitution-builds-a-mismatched-trans-step)

`ProofEqEngine` assembles each multi-step fact proof before lazy expansion,
retains an explicit `true` scope for an unconditional conflict, and states a
lemma concluding `false` as the negation `SCOPE` proves, `(not (not p))`
rather than `p` when the only assumption is `(not p)`. It proves a
reflexive literal it explains by `REFL`, where cvc5 leaves it open for the
lazy proof to expand with the proof of a fact asserting it, which can bring
that fact's premises into the explanation. Native tests reproduce all four
cases; the third and fourth were reproduced on the pinned objects.
`--equality-engine` compiles cvc5's `proof_equality_engine.cpp` with all
four changes; without them, the pinned objects abort in `mkScope` on a free
assumption within 100,000 operations of each of seeds 1 to 6.
[Buffered facts](cvc5-changes.md#a-buffered-equality-engine-fact-leaves-helper-steps-open) ·
[Conflict scope](cvc5-changes.md#an-unconditional-equality-engine-conflict-has-a-different-proof-conclusion) ·
[Refuting lemma](cvc5-changes.md#a-refuting-equality-engine-lemma-has-a-different-proof-conclusion) ·
[Reflexive fact](cvc5-changes.md#a-reflexive-equality-engine-fact-leaks-its-premises)

**eikon reports itself, not cvc5** (decided by an agent with the maintainer's
leave, 2026-12-09). `--version`, `--copyright` and `--show-config` describe
eikon's build ([src/base/configuration.rs](../src/base/configuration.rs)):
the name `eikon`, its package's version, the release and commit of cvc5 it
ports (read from `scripts/deps.lock` by build.rs), the Rust compiler, its
licence and libraries (malachite, under the LGPLv3), and no optional
library of cvc5's, GMP and MPFR included. It is a safe build with
statistics, without tracing or the portfolio, which belongs to the driver.
Messages that name cvc5 as a build ("requires a Kissat build of cvc5") keep
cvc5's words. `std::to_string` of a `double` (`get-option` of a double
option) rounds a tie of the seventh decimal as Rust's formatting does, which
may differ from `printf`'s; those options are all expert, so eikon has
none, and nothing prints a `double` this way.

**Hash tables iterate in their own order** (decided by the maintainer,
2026-12-09: low-level details need not match). eikon's `HashMap` and
`HashSet` ([src/util/hash.rs](../src/util/hash.rs)) are std's with a fixed
hasher, so their order is deterministic, but it is not the order in which
cvc5's `std::unordered_map` iterates, and eikon does not try to reproduce
that order, which differs between the C++ standard libraries of Linux and
macOS anyway. Where cvc5 iterates over a hash table and the result depends
on the order (the terms it builds on the way, and so their ids, or a choice
among equals), eikon may differ from the reference build, as a build of
cvc5 on Linux may. The comparisons avoid such places: compare-nodes
destroys `CDHashSet` and `CDInsertHashMap`, which destroy and iterate in
the table's order, only at level 0, where nothing is restored. On cvc5's
regressions, such a place could change a model, or the search and so
whether it ends in time, though not which of `sat` and `unsat` holds; each
one found that does is recorded here:

- `SkolemDefManager::notifyAsserted` and `TheoryProxy::getSkolems` collect
  skolems in a hash set and activate their definitions in its order. With
  the justification heuristic (the default in quantified logics, strings
  and others), that is the order of `addLocalAssertions`, and so of the
  next decisions: an asserted `(= (ite c1 x y) (ite c2 u v))` activates two
  definitions at once. Found by reading, not yet shown on an input.
- `LearnedDb::getLearnedLiterals` lists the literals of a type in the order
  of a `CDHashSet`, so `get-learned-literals` can print them in another
  order than cvc5. Found by reading; it changes no answer.
- `ModelBlocker::getModelBlocker` collects the literals to block in a hash
  set and conjoins them in its order, so the formula that `block-model`
  asserts, and what `-o block-model` prints, can list them in another order
  than cvc5: regress0/printer/block_model_out.smt2 prints
  `(and (= x 4) (> y 0))` where cvc5 prints `(and (> y 0) (= x 4))` (its
  scrubber keeps only `block-model`; compare-regress expects it). The order
  can change the search after the blocker is asserted, not the answer.
- `ProofNodeManager::mkScope`, given an assumption twice (or asked to
  minimize), rebuilds the list of assumptions in the order of a hash set
  ([proof_node_manager.cpp:262-272](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/proof/proof_node_manager.cpp#L262-L272)).
  A theory lemma made by `ProofEqEngine` is the conclusion of such a scope,
  so its conjuncts, and the literals of its clause, can come in another
  order than cvc5's, which could change the search. Shown on
  regress0/uf/SEQ032_size2.smtv1.smt2: one conflict of 12 literals is
  ordered differently in the printed proof; the answer and the rest of the
  proof are the same.
- `PropPfManager::getProofLeaves` returns the used proofs of input and
  lemma clauses. cvc5 iterates the clause sets in
  [hash order](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/prop_proof_manager.cpp#L444-L462).
  eikon uses the insertion order of `CDHashSet::key_begin`. Replacing
  `:sat` in regress0/proofs/no-proof-uc.smt2 with `:preprocess` or
  `:theory_lemmas` under `--check-proofs` prints the same proofs in a
  different order, both with and without `--proof-print-conclusion`.
- Counterexample-guided instantiation:
  `CegInstantiator::registerCounterexampleLemma` registers the symbols that preprocessing
  added to a counterexample lemma (an `ite` skolem, say) as variables to
  solve for in the order of a hash set
  ([ceg_instantiator.cpp:1718-1750](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/cegqi/ceg_instantiator.cpp#L1718-L1750)),
  and so in another order than cvc5 when there are two; and
  `InstStrategyCegqi::registerCbqiLemma` takes the formulas that a nested
  formula depends on, and the quantified formulas within a lemma, in the
  order of hash sets
  ([inst_strategy_cegqi.cpp:125-171](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/cegqi/inst_strategy_cegqi.cpp#L125-L171)),
  which orders the conjuncts of a dependency lemma and the registration of
  the nested formulas. Like them, but not a hash table:
  `constructInstantiation` post-processes the solved variables in the order of their instantiators'
  addresses (an `std::map<Instantiator*, Node>`). The order of the
  variables can change the instances found, and so the search. Shown on
  regress1/quantifiers/dd_verisec-dt-sygus.smt2, in nonlinear integer
  arithmetic, where SyGuS instantiation runs beside it: the counterexample
  lemma has three purification skolems (of `div` terms), which cvc5
  registers in the order of their ids and eikon in another, so the first
  instance differs (the model values it reads are the same up to there);
  cvc5 runs out of time and eikon answers `unsat`, which pathos accepts.
  Registering them in cvc5's order (tried, not kept) makes eikon run out of
  time too. With `--no-sygus-inst`, which makes fewer nodes, the orders
  agree and so do the 36 lemmas of both. compare-regress lists the
  regression as expected.
- `NlModel::solveEqualitySimple`, checking a model of nonlinear
  arithmetic, fixes the first unconstrained factor of a product in the
  order of a hash set and solves the equality for the others, so it can
  fix another variable than cvc5, and the check can succeed in one and fail
  in the other. Shown on regress0/nl/proj-issue-451-ran-combination-1.smt2:
  for `(= (* _x0 @purify_4) c)` cvc5 fixes `@purify_4` (libc++ and
  libstdc++ alike iterate a set of two in the reverse order of insertion),
  eikon `_x0`. Without proofs, cvc5's model check succeeds
  after 66 lemmas, the same in both, and answers `sat` at once, while eikon
  goes on with tangent planes and runs out of time; with proofs, which make
  other nodes, it is the other way round. Iterating that set in that
  order (tried, not kept) makes eikon do what cvc5 does in both modes.
  compare-regress lists the regression as expected, as it counts a
  timeout of cvc5 as a difference.
- `NonlinearExtension::getAssertions` appends the bounds it derived that
  are not facts (`--nl-rlv-assert-bounds`, on in quantifier-free logics) in
  the order of a hash set, and `checkFullEffort` makes its splits of shared
  terms in the order of a hash map, so the checks, and the lemmas, can come
  in another order than cvc5's. Found by reading.
- SyGuS: `SygusGrammarCons::mkEmptyGrammar` makes a non-terminal for each
  type of a default grammar in the order of a hash set of types
  ([sygus_grammar_cons.cpp:189-211](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/sygus/sygus_grammar_cons.cpp#L189-L211)),
  which orders the variables made for them and the datatypes of the
  grammar; `SygusInst::registerQuantifier` adds the ground subterms of a
  quantified formula to its grammars as constants in the order of a hash
  set
  ([sygus_inst.cpp:412-434](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/sygus_inst.cpp#L412-L434)),
  which orders the constructors and so the terms enumerated;
  `SygusInst::check` instantiates the active formulas in the order of a
  hash set
  ([sygus_inst.cpp:312](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/sygus_inst.cpp#L312));
  and `SygusExtension::assertTesterInternal`, when a term passes the size
  that fairness allows, explains the conflict by the testers of the active
  terms in the order of a `CDHashSet`
  ([sygus_extension.cpp:293-310](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/datatypes/sygus_extension.cpp#L293-L310)).
  Each can change the instances found, and so the search. Found by reading.
- Abduction and interpolation: `SygusAbduct::mkAbductionConjecture` and
  `SygusInterpol::collectSymbols` take the free symbols of the problem in
  the order of hash sets
  ([sygus_abduct.cpp:42-72](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/sygus/sygus_abduct.cpp#L42-L72),
  [sygus_interpol.cpp:37-63](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/quantifiers/sygus/sygus_interpol.cpp#L37-L63)),
  which orders the arguments of the predicate to synthesize, and so the
  variables of its default grammar and the terms enumerated; and
  `InterpolationSolver::getInterpolant` makes axioms of the top-level
  substitutions in the order of a hash map
  ([interpolation_solver.cpp:60-100](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/interpolation_solver.cpp#L60-L100)).
  Shown on regress1/issue13082-interpol-ensure-literal.smt2: the grammar of
  its third interpolant lists the bit-vectors `c b a d` where cvc5 lists
  `b c d a`, and eikon finds another interpolant, `(and (= d (bvurem d a))
  (bvult d (bvor a d)))`, which `--check-interpolants` accepts. The
  regression scrubs the interpolants; compare-regress expects the
  difference.

**Sorting leaves ties in their order** (decided by an assistant, 2026-12-14). Where
cvc5 sorts with `std::sort` and a comparison that leaves ties, the order of
the ties is the library's: libc++, which the reference build uses, sorts up
to five elements by fixed networks, up to 30 by insertion and more by
introsort. eikon sorts stably (Rust's `sort_by` and `sort_by_key`), which
need not order ties as libc++ does. Each place where ties can occur and the
order shows is recorded here:

- `proof::eliminateCrowdingLits` sorts the crowding literals by the premise
  that last brings each in
  ([src/proof/resolution_proofs_util.rs](../src/proof/resolution_proofs_util.rs)).
  Literals that the same premise brings in are tied, and their order
  decides which eliminator moves first, and so the shape of the resolution
  and factoring steps, not their conclusion.
- `FullModelChecker::preProcessBuildModel` sorts the entries of a function's
  definition by their number of arguments that are model basis terms,
  fewest first
  ([src/theory/quantifiers/fmf/full_model_check.rs](../src/theory/quantifiers/fmf/full_model_check.rs)).
  Entries with the same number are tied, and an entry is added only where
  none before it applies, so where two tied entries overlap (`f(*, 1)` and
  `f(1, *)` at `f(1, 1)`, with no entry for that point) their order decides
  the value of the function there, which shows in `get-model` and in the
  instances the checker makes.
- `Region::check`, in UF's cardinality extension, sorts the new members of
  the test clique by their number of internal disequalities, most first,
  and keeps the first few
  ([src/theory/uf/cardinality_extension.rs](../src/theory/uf/cardinality_extension.rs)).
  Members with the same number are tied, and their order decides which
  join the test clique, and so the splits the extension asks for.

Open: whether the output of other commands (`get-info`, `get-unsat-core`,
…) must match word for word.

## How it is checked

- **Whole runs against cvc5's, on its regressions.**
  [scripts/compare-regress](../scripts/compare-regress) runs the `eikon`
  executable and the reference binary on cvc5's regressions (regress0 by
  default), each with the file's `COMMAND-LINE` options followed by
  `--no-check-proofs --sat-solver=minisat`, and compares the standard
  output and the exit status. A run in which cvc5 refuses the input is out
  of scope and not compared (above). A run that stops at code eikon has not
  ported yet counts apart, as does one where only eikon runs out of time,
  and one of the few regressions on which eikon is meant to differ, each
  listed in the script with the paragraph that says why; any other
  difference fails the check. Standard error is not compared (it holds
  statistics and timings). With `--check-proofs`, both run with proofs
  checked instead (`--check-proofs --sat-solver=minisat`): eikon as it runs
  by default, answering `unsat` only when pathos accepts its proof ("The rule
  for `unsat`"), and cvc5 with its own check. A proof with a term the
  adapter to pathos does not yet take counts as unported; any other refusal
  of a proof is a difference. The daily plan runs regress0 both ways. Until
  CaDiCaL is ported, these are the only whole runs compared.

Below whole runs, the components are compared one by one:

- **cvc5's unit tests, ported.** `test/unit/X/y.cpp` becomes
  `test/unit/X/y.rs`, all built into one test executable
  ([test/unit/main.rs](../test/unit/main.rs)). googletest's `ASSERT_THROW`
  and `ASSERT_DEATH` are macros in [test/unit/test.rs](../test/unit/test.rs);
  a death test runs again in a child process. A test that cannot be ported
  yet waits, and its file says why.
- **Generated code against cvc5's.** [scripts/compare-generated](../scripts/compare-generated)
  compares what eikon's generators wrote with what cvc5's wrote in its
  build: the names, their order and the tables made from them, and for the
  options what each option's case of `get`, `set` and `getInfo` reads,
  calls and writes. It needs the reference build.
- **Classes against cvc5's own code.** Where a cvc5 class can be compiled on
  its own, a driver compiles it from `deps/cvc5` and runs it beside eikon's
  port on the same random cases. [scripts/compare-arith](../scripts/compare-arith)
  does this for `Integer` and `Rational` ([scripts/compare-arith.cpp](../scripts/compare-arith.cpp)
  against [examples/compare_arith.rs](../examples/compare_arith.rs)): every
  method, hashes, parse errors and printing.
  It does the same for `String`, `BitVector`, `Cardinality`, the payloads of
  constant kinds, and `RealAlgebraicNumber` as the safe build compiles it
  (without libpoly).
- **The term layer against cvc5's.** [scripts/compare-nodes](../scripts/compare-nodes)
  links a driver ([scripts/compare-nodes.cpp](../scripts/compare-nodes.cpp))
  with the reference build's object files, and runs cvc5's `NodeManager`
  beside eikon's ([examples/compare_nodes.rs](../examples/compare_nodes.rs))
  on random scripts that make skolems, bound variables, constants, terms and
  types (Booleans, integers and reals, bit-vectors, strings and regular
  expressions, arrays, tuples and datatypes, function sorts; applications
  of parameterized operators such as `extract` and `re.loop`; quantifiers
  with patterns, `lambda`, `witness`, and higher-order applications),
  declare datatypes and apply their constructors, selectors (or
  shared selectors) and testers, ask a constructor which of its arguments a
  selector accesses, ask for types and whether terms are constants (stores and
  constructor applications are often built from constants, so that
  `computeIsConst` is reached), ask for the properties of types
  (cardinality, cardinality class, well-foundedness, closed enumerability,
  `isCardinalityLessThan`), make ground terms and ground values
  (`NodeManager::mkGroundTerm` and `mkGroundValue`), enumerate the first
  values of types with the type enumerators (`TypeEnumerator`, up to its
  end), make skolem functions, purification skolems and
  internal skolem functions and print their names, take original forms,
  ask the skolem manager what it knows of nodes, print nodes and their types
  (with the SMT-LIB, SyGuS or AST printer, and a random DAG threshold,
  depth and the four flags of `options::ioutils`), print models
  (`smt::Model`, with values of uninterpreted sorts, constants and
  `lambda`s, under each `--model-u-print`) and unsat cores (`UnsatCore`, of
  assertions or of names that need quoting), build SyGuS grammars
  (`SygusGrammar`), resolve and print them and reconstruct them from their
  datatypes, convert terms of their datatypes to builtin terms
  (`sygusToBuiltin`), and drop nodes. They also
  push and pop a context, and keep nodes in the context-dependent objects of
  src/context (`CDO`, `CDList`, `CDQueue`, `CDHashMap`, `CDHashSet`,
  `CDInsertHashMap`), made and destroyed at any level. The answers must be
  the same, and the id of every node made must be the same, up to
  the constant by which eikon's ids are smaller (above), which shows that
  nodes are found in the pool, freed as zombies, collected and renumbered as
  in cvc5. The ids would show a difference in the order in which a pop frees
  nodes only where a collection falls inside the pop, so the same operations
  run on trackers too, values that count their copies as nodes count their
  references, and both sides print the order in which the counts reach 0.
  That order must be the same.
- **Evaluation against cvc5's.** `scripts/compare-nodes --evaluator` uses
  the same drivers to compare `Evaluator(nullptr, alphaCard)`: returned
  constants (their text and ids), failed evaluations, substitutions,
  duplicate substitution keys, cached evaluations, function constants and
  lambda applications. It also compares `GenericOp`'s indices and operator
  conversions, including symbolic, evaluatable, negative and overflowing
  indices, and the resulting types. The visited maps have at most one entry
  because their hash iteration order is not shared. `Evaluator::new` takes
  the optional rewriter and alphabet cardinality; its `eval` overloads take
  one optional visited map, as for other trailing parameters.
- **Rewriting against cvc5's.** `scripts/compare-nodes --rewriter` registers
  the Boolean and builtin rewriters in the core rewriter on both sides.
  Other theories use the builtin rewriter's identity cases in this mode to
  isolate the Boolean and builtin components. It compares individual
  Boolean pre/post responses (status, result and id), full rewrites and
  repeated rewrites through the caches, and evaluation with that rewriter.
  It also compares generic node and type conversion, arithmetic subtype
  elimination (including skolem caches), witnesses and shadow elimination,
  including duplicate lambda variables. The core's upstream 4000-level
  `deepFullRewrite` test now uses the ported set rewriter for its two
  set-membership rules. Every mode that rewrites also asks both sides for their
  statistics every few operations. They must have spent as many
  `RewriteStep`s, which `--rlimit` counts, and, with the string rewriter,
  applied each `Rewrite` as often.
  Rewriter comparisons use the safe configuration and compare exact relative
  node ids. Assertion checks create extra terms (a witness's bound-variable-
  list type, or an alternative rewrite result), which can change term
  ordering and equality orientation. Assertion builds are checked by the
  unit tests and `scripts/compare-nodes --rewriter --assertions --self-check`,
  which runs the randomized scenario with assertions and resource limits,
  explicitly without comparing it to the release reference.
  `scripts/compare-nodes --uf-rewriter` additionally registers the UF
  rewriter, comparing pre/post/full rewriting and named-rule dispatch and
  lookup (directly and through the core). It covers simultaneous and partial
  beta reduction, capture avoidance, nested and duplicate binders, eta
  elimination, constant-lambda normalization, distinct's cardinality and
  size thresholds, and signed/unsigned integer/bit-vector conversions.
  Arithmetic and BV rewriters remain identity cases in this harness; their
  generated terms are compared without further normalization. This mode has
  the same assertion-only self-check option. The evaluator's upstream `loop`
  regression now registers UF and BV rewriting and directly compares
  evaluation with rewriting after substitution, as upstream does.
  The safe-mode custom `ProofRewriteRule` identifiers follow the header's
  order, with their printed names checked by `compare-generated`. The RARE
  identifiers are generated ("Generated code"). Boolean NNF normalization
  (`computeNnfNorm`, without its optional conversion proof generator) and
  the NNF/equality-to-constant
  named rules are now compared by `--rewriter`, including attribute caches,
  flattening, complementary literals, negated connectives and the boundary
  at theory atoms. Native tests check truth tables and 8000 nested negations.
  Boolean `MACRO_BOOL_BV_INVERT_SOLVE` and its POST_DSL registration are
  compared by `--bv-inverter`, described below. Proof-producing normalization
  and inversion reconstruction are exercised by whole solver runs with
  proof checking.
  `scripts/compare-nodes --bv-rules` compares the BV rules directly: their
  applicability predicates, checked and unchecked `run`, child adapters,
  and a linear strategy using all 20 slots. It covers the ten core rules
  and 23 active constant-evaluation rules, 28 operator-elimination rules,
  45 simplification rules, 16 normalization rules,
  and the default `EmptyRule`.
  Cases include width 1 and widths beyond 64, zero divisors, boundary and
  oversized shifts, n-ary operations, extracts crossing concat boundaries,
  nested extracts, adjacent constants/extracts and symbolic widths that
  fail the evaluation predicate. Rule inputs meet cvc5's theory-context
  contract (e.g. `EvalEquals` receives BV equalities). This mode has the same
  assertion-only self-check option. Native regressions check semantic
  preservation under substitutions and the order of strategy application.
  Operator cases include signed division/remainder/modulus, overflow,
  reductions, repetition, zero extension and rotations with zero, exact-width
  and maximum-u32 amounts. Output types are checked. Native regressions
  exhaust every pair of operands at widths 1 through 4 for signed division,
  remainder, modulus and all overflow predicates, and check rotations
  independently. These isolated rule tests eliminate the expansions'
  BV_SUB nodes before primitive evaluation, independently of the full BV
  rewriter.
  `compare-generated` checks the BV rule enum's order and names.
  The simplification cases cover ITE branch merging, bit tests, constant
  shifts, division/remainder and multiplication by powers of two, XOR cleanup,
  concatenation pull-up, extension comparisons, integer/BV conversion and
  widened product comparisons. Native tests exhaust small-width ITE truth
  tables, extension bounds, shifts and multiplication comparisons; independent
  integer arithmetic checks products and negative integer conversions.
  As in cvc5, `BvIteConstChildren` runs only after equal branches have been
  eliminated to a fixpoint, and XOR cleanup retains an operand after earlier
  constant normalization. These are calling conditions, preserved by the
  comparison inputs and an ITE stage-order regression. The test evaluator
  adapter converts BV ITE/COMP, binary DISTINCT, subtraction and nonzero
  modulus into its supported primitives; the production evaluator is unchanged.
  Normalization includes associative flattening, collecting coefficients,
  cancelling equality sides, multiplication distribution, bitwise parity and
  slicing, and extract/sign-extension interaction. Multiplication inputs to
  coefficient collection have at most one constant, at the end, as required
  by cvc5's earlier multiplication normalization. The GC-sensitive guards
  in `AddCombineLikeTerms` and `SolveEq` return the original term when a
  rewrite would only reorder it; reconstruction still occurs first, matching
  allocation order. Runs with at least 80000 operations also cancel thousands
  of fresh two-factor keys held only in temporary coefficient maps, then
  recreate every key to compare ids across garbage-collection boundaries.
  Native tests exhaust coefficient/bitwise cases at widths 1–3, check one-bit
  equality truth tables, the no-reordering guards, and 2000-level flattening.
  `compare-generated` checks every active specialization in the five headers
  (122 rules plus `EmptyRule`), including its source order, as well as enum
  order and printing.
  The unused `AllRewriteRules`
  aggregate and dead BV evaluation entries are omitted as recorded in
  [cvc5-changes.md](cvc5-changes.md#dead-bv-constant-evaluation-rules).
  `scripts/compare-nodes --bv-rewriter` adds
  `src/theory/bv/theory_bv_rewriter.{h,cpp}` to the Boolean/builtin/UF
  harness: all 53 kind-table entries, pre/post response statuses, full
  rewriting, repeated cache lookups, all thirteen named rules through the
  theory and core, lookup in every context, six overflow definitions, and
  evaluation with rewriting. Direct post-rewrite inputs have normalized
  children, as the core requires; arbitrary nested inputs use full rewriting.
  Cases include widths 1–127, nested ITE stages, concat/extract alternation,
  coefficient normalization, zero divisors, oversized shifts/rotations,
  integer conversions and widened multiplication comparisons.
  `compare-generated` also checks the 51 active response functions and the
  kind-table entries against cvc5 in source order. Native regressions check
  full constant rewriting against independent integer arithmetic at widths
  1–4, overflow expansion under substitutions, named-rule contexts,
  polynomial equality, ITE stage order, caches and 6000-level BV negation.
  This mode has the same assertion-only self-check option.
  `scripts/compare-nodes --poly-norm` compares
  `src/theory/arith/arith_poly_norm.{h,cpp}`: monomial/polynomial operations,
  coefficient scaling/modulus, equality and proportionality (including
  output parameters on failure), typed reconstruction, the iterative
  normalizer, relation coefficients/premises and node-attribute caches.
  Cases cover Int, Real, BV widths 1–127, rational division by nonzero
  constants, opaque zero/variable divisors, TO_REAL, mixed Int/Real
  premises, odd/even BV scaling and unsupported-type cache fallbacks.
  Runs of at least 80000 operations cancel thousands of temporary SEXPR
  monomial keys, remove coefficients by modulus, clear/scale polynomials
  to zero, and recreate every key across garbage-collection boundaries.
  Zero-coefficient erasure retains the keys until all erasures finish,
  then releases them in libc++'s reverse vector order.
  This mode has the same assertion-only self-check option. Native tests
  check exact rational values, exhaustive BV values at widths 1–4,
  relation semantics under substitutions, overflow, coefficient cancellation,
  failure output parameters, mixed arithmetic promotion, and 2000-level
  normalization. BV coefficients
  wrap on reconstruction as in cvc5; `isArithPolyNorm` and BV relation
  checking explicitly reduce coefficients modulo 2^width. This mode tests
  the polynomial-normalization utility in isolation.
  `scripts/compare-nodes --arith-msum` compares
  `src/theory/arith/arith_msum.{h,cpp}` and `castToReal`: monomial extraction,
  ordered maps (including partial maps on duplicate failure), typed
  coefficient construction, decomposition, isolation's coefficient/value
  and literal overloads, equality solving, and unchanged output parameters
  on failure. Null coefficients denote one, and a null key denotes a
  constant term. Reconstruction of an empty map returns Int zero, including
  when its source had Real type, as in cvc5. The class is re-exported in
  `theory`, its actual C++ namespace. Rust distinguishes the overloads as
  `getMonomial_msum` and `isolate_literal`, following the suffix convention.
  The trace-only `debugPrintMonomialSum` and its no-op calls are omitted.
  Native tests check exact values under substitutions, mixed Int/Real
  coefficients and casts, coefficient restrictions, relation orientation,
  zero coefficients, duplicate/failure state and the unsafe mixed-equality
  rejection recorded above. The twelve documented rejections run last in
  the comparison: no later id can depend on the invalid nodes allocated
  only by cvc5. Other results, construction order and ids match exactly.
  This mode has the same assertion-only self-check option.

  `scripts/compare-nodes --arith-ordering` compares
  `src/theory/arith/rewriter/ordering.h`: leaf order (values, Real before
  Int, variables before composite terms, then ids) and product order
  (single factors, arity, then lexicographic factor order). Values have
  already been combined and product factors are sorted, as required by
  cvc5. MULT and NONLINEAR_MULT are tested in separate canonical groups:
  the comparator requires identical factors to identify the same node.
  Cases include late-created variables, mixed Int/Real factors, empty and
  repeated sort inputs, and repeated factors. Native tests check all pairs
  against explicit expected orders. Irrational algebraic-node ordering is
  omitted without libpoly. This mode has the same assertion-only self-check
  option.

  `scripts/compare-nodes --arith-node-utils` compares
  `src/theory/arith/rewriter/node_utils.{h,cpp}`: arithmetic atom detection,
  Boolean/integer/rational-wrapper constant construction, first-zero child
  lookup on nodes and vectors, nonlinear products, all three multiplication
  constructors, cast removal and Int/Real coercion. The RAN overloads retain
  intermediate constants even when rational, so subsequent node ids match.
  Only the vector multiplication overload sorts factors; zero coefficients
  on nonconstant monomials retain a MULT node, as in cvc5. Native tests check
  types, identity, ordering, constant folding and exact product values under
  substitutions. The iterable template uses `Borrow<TNode>` and returns a
  non-owning `TNode`; construction overloads use static trait dispatch and
  methods on the first argument's type, following the existing conventions.
  Irrational algebraic nodes and STAR_CONTAINS are excluded in the safe
  build. This mode has the same assertion-only self-check option.

  `scripts/compare-nodes --arith-addition` compares
  `src/theory/arith/rewriter/addition.{h,cpp}`: ordered sum buffers, recursive
  addition/product flattening, coefficient merging and cancellation, optional
  negation, TO_REAL removal, monomial insertion's mutated multiplicity,
  denominator-scalable integrality, printing, reconstruction and distribution
  over additions. Products are sorted during distribution, while accumulation
  retains the input's factor order, as in cvc5. Empty buffers reconstruct to
  Int zero. Fractional rational coefficients do not prevent integrality;
  opaque Real leaves, including casts retained by ordinary accumulation, do.
  Native tests compare exact evaluations under mixed Int/Real substitutions,
  exercise cancellation and verify the distinct cast-removing path. With
  `--count 100000`, cancelled and cleared temporary monomials are recreated
  across garbage-collection boundaries to compare ids. Irrational algebraic
  node branches and tracing are omitted. This mode has the same assertion-only
  self-check option.

  `scripts/compare-nodes --arith-atom` compares
  `src/theory/arith/rewriter/rewrite_atom.{h,cpp}`: constant and reflexive
  relation evaluation, construction with optional negation, primitive
  coefficient scaling by denominator LCM and numerator GCD, GEQ/GT integer
  bound tightening, Real leading-coefficient normalization, equality normal
  forms and orientation flags, sum decomposition and cast-removing relation
  decomposition. Equality normalization retains Real operand types, including
  when stripping casts reveals a purely integer equation; non-integral
  constants in primitive integer equations yield false. Empty, constant,
  cancelled, nested, nonlinear and mixed Int/Real expressions are exercised.
  Native tests check truth under exact substitutions, scaling signs, Real
  operand types, integer rounding boundaries and optional output parameters.
  The comparison checks printed results and relative node ids, and has the
  same assertion-only self-check option. Irrational algebraic branches and
  tracing are omitted. Map positions that survive removal are optional cloned
  keys, so no reference into the map crosses a mutation. Sum rvalue parameters
  take ownership; the two decomposeSum overloads use optional trailing
  arguments, following the existing conventions. All arithmetic rewriter
  helper files are now ported.

  `scripts/compare-nodes --arith-rewriter` compares the safe pre/post paths
  of `src/theory/arith/arith_rewriter.{h,cpp}`: arithmetic atoms, equality
  orientation without replacing terms, polynomial addition/multiplication,
  distribution, negation/subtraction, partial and total real/integer division
  and modulus, absolute value, Int/Real coercions, divisibility, and internal
  power-of-two/logarithm operators. It also compares full rewriting with
  Boolean, UF and BV rewriters, cache reuse and idempotence, evaluation with
  rewriting, extended equality normalization, inequality-to-BV conversion
  with out-of-range guards, the two independent integer conflict/tightening
  rules and their lookup contexts. Failed named rewrites return null; lookup
  queries use successful result nodes, since null is a failure marker. Direct
  post-rewriting and extended equality tests supply rewritten operands, as
  upstream callers do: monomial normalization assumes that arithmetic sums
  within products have already been rewritten.
  `expr/algorithm/flatten.h` and arithmetic `flattenAndCollectSum` are also
  ported: ordered leaf traversal, append behavior, kind selection and counting
  shared subterms by descending id rather than expanding each occurrence.
  Native tests check exact values, signed Euclidean division, type preservation,
  equality term preservation, rounding and BV boundaries, and a shared DAG
  with 2^300 occurrences. The driver compiles the pinned arith_rewriter.cpp
  directly instead of linking its existing object, so its otherwise hidden
  variadic helper definitions are available for direct comparisons. The
  source and reference checkout are unchanged. This mode has the same
  assertion-only self-check option.

  Arithmetic definition expansion through `OperatorElim` is implemented in
  the solver and exercised by whole-run comparisons. The three string-entailment
  named rules are covered by the ArithEntail comparison below. Expert,
  irrational algebraic and normaliz branches are omitted; expertEnabled is
  fixed false. The trace-only Rewrite enum and returnRewrite's diagnostic
  enum argument are omitted with tracing.

  `scripts/compare-nodes --aci-norm` compares `src/expr/aci_norm.{h,cpp}`:
  cached associative/commutative/idempotent normal forms, neutral elements,
  structural equivalence, absorbing elements and cached absorption traversal.
  It exercises Boolean, BV, regexp, string and sequence terms, nested/repeated
  factors, same- and cross-kind comparisons, unsupported kinds and BV type
  guards. The harness's sort codec now accepts QI/QG for sequences of integers
  or strings. Arithmetic operators retain the source's limited treatment:
  identities/zeros are constructible, but isAssoc does not classify ADD/MULT
  as associative. XOR normalization is AC without duplicate removal; isAssoc
  itself does not include this AC-only case. Cross-kind equivalence preserves
  the source's comparison with original operands, rather than comparing only
  normal forms, which could depend on the chosen sort order. Absorption tests
  pass the operator's actual zero element: its cache is per node, not keyed
  by arbitrary candidate zeros. Native tests check truth tables, factor order,
  XOR multiplicity, cache reuse, cross-kind behavior and absorption boundaries.
  Finite-field and separation-logic branches are excluded. These helpers
  support ArithEntail; no proof-rule checker is implemented
  by this utility port. This mode has the same assertion-only self-check option.

  `scripts/compare-nodes --substitutions` compares `src/expr/subs.{h,cpp}`:
  ordered mappings, lookup and optional lookup, fresh-skolem and vector add
  overloads, equality insertion/construction, append, simultaneous forward
  and reverse substitution, range updates, map conversion, printing and clear.
  Duplicate lookup/application uses the first entry, while toMap keeps the
  last. An explicit null replacement is distinguished from an absent mapping.
  Append and both range-update methods accept the object itself; each range
  assignment is visible to the next application, as in cvc5. Public vectors
  are RefCells and mutation uses shared receivers, following the shared-state
  convention; borrows end before range assignments. Clear releases variables
  then replacements, and destruction releases replacements then variables,
  each in reverse vector order. With `--count 100000`, range-only temporary
  nodes cross collection thresholds and are recreated to compare ids. Native
  tests cover duplicate semantics, simultaneous substitution including function
  operators, null lookups, fresh skolems and dynamic self-aliasing. This mode
  has the same assertion-only self-check option. Arithmetic traversal filtering
  is covered by the separate ArithSubs comparison below.

  The last 30% of the operations of the same mode compare
  `src/theory/substitutions.{h,cpp}`, the `SubstitutionMap`: maps on a shared
  context that is pushed and popped, and maps on their own dummy context,
  filled with and without invalidating the cache, merged into one another,
  and applied with and without the rewriter (the builtin, Boolean, UF and
  arithmetic ones), with their entries in order (`begin`), `getSubstitutions`,
  `toFormula`, `hasSubstitution` and `getSubstitution` along the way. The
  generator ranks the keys (variables and applications of a function to
  them) so that a key's substitute contains only keys of higher rank, so
  substitution ends, and gives no map a key twice, which cvc5 asserts; the
  terms applied mix both. Applying rewrites the map's ranges as it goes
  (compression), and a pop clears the cache, which the comparison shows by
  each map's entries and by the results after pops. Left out, as safe mode
  does not reach them: the traversal callback, the tracker and
  `invalidateCache` (only the arithmetic coverings solver, with libpoly, uses
  them), `eraseSubstitution` and `compress = false` (only the conflict
  processor, behind the expert option `--conflict-process`), and the printing,
  which only traces use.

  `scripts/compare-nodes --arith-substitutions` compares
  `src/theory/arith/arith_subs.{h,cpp}`: arithmetic insertion, mixed Int/Real
  application, optional NONLINEAR_MULT traversal, subterm search, inherited
  Subs operations and ArithSubsTermContext. Foreign-theory applications and
  POW2 are opaque, while an explicit replacement of the whole term still
  applies. Ordinary MULT remains traversable even when NONLINEAR_MULT is
  disabled. A parameterized term preserves its operator and excludes that
  operator edge from substitution/search, unlike generic substitution. Tests
  cover UF, string length, bit-vector conversion and array-select boundaries, Boolean/builtin parents,
  direct and composite matches, context values including u32::MAX and
  default flags. Native tests also apply through a 3000-level chain using
  the iterative visited cache. ArithSubs holds its concrete Subs base and
  exposes inherited operations via Deref/DerefMut. The visited cache's
  outputs remain owned by the input, output or substitution, so unordered
  destruction does not free them. Transcendental and removed extended kinds
  are omitted; isExtendedNonLinearKind reduces to POW2 in safe mode.
  The TermContext trait and its default operator propagation are ported from
  `src/expr/term_context.{h,cpp}`, with RtfTermContext, which the proof
  database comparison covers. The arithmetic context maps a blocked child's
  state from zero to one, preserves any nonzero state, and inherits unchanged
  operator state.
  This mode has the same assertion-only self-check option.

  `scripts/compare-nodes --arith-entail` compares
  `src/theory/strings/arith_entail.{h,cpp}`: integer predicate entailment with
  optional explanations, strict/non-strict checks, arithmetic normalization,
  integer comparison normalization, length introduction, simple/recursive
  approximation witnesses and their separate caches, equality/inequality
  assumptions, constant arithmetic/length bounds and removal of redundant
  sum operands. It covers substring, replacement, index-of, string-to-int
  and int-to-string approximations, signed coefficients, competing choices,
  cached null results and unchanged failure outputs. Word::getLength and
  utils::getConcat are ported for these users; tests cover Unicode code
  points, sequence constants/units, nested concatenation and operator
  preservation. The three arithmetic string named rules include direct/core
  dispatch and lookup; the macro is registered in DSL_SUBCALL (also PRE_DSL),
  while the two primitive rules remain unregistered, as in cvc5. Their proof
  rule identifiers and printed names are included in compare-generated.

  Both drivers can supply the ported rewriter or no rewriter; in this mode,
  string terms keep the builtin rewriter. Long-lived engines without a
  rewriter test cache reuse; engines with one are temporary in the drivers,
  and last for a whole test in the native tests. The caches use the
  shared-state RefCell convention. The source's first-monomial
  greedy approximation choice is retained. The mode compares the term
  transformation in `rewriteLengthIntro`, including intermediate
  flattened-length nodes.
  Native tests port the two ArithEntail cases from sequences_rewriter_white
  and check approximation witnesses under concrete substitutions. The mode
  has the same assertion-only self-check option. It separately reproduces
  the two documented reference crashes; it excludes recursive rewriting
  of nonlinear products from ordinary id comparisons.

  `scripts/compare-nodes --words` compares all of
  `src/theory/strings/word.{h,cpp}`: empty/flattened constants, lengths,
  singleton-word and element extraction, emptiness, prefix/suffix comparison,
  forward/reverse search, prefix/suffix tests, updates, replacement, substring
  extraction, directional/bidirectional overlap, repetition, constant splitting
  and reversal. Both string and sequence branches are ported. Sequence
  element types include Int, Real, Bool, BV and String; strings include null
  and non-ASCII code points. The harness compares returned terms, element
  types, multiple outputs, relative node ids, and splitConstant's updated
  index even on failure. Raw substring/prefix/suffix operations retain the
  payload utilities' in-range preconditions; updates also test offsets at and
  beyond the end. Reverse-search offsets count from the end, as in cvc5.
  Native tests port the upstream strings case and cover sequence reconstruction,
  Unicode extraction, split direction/ties/failures and empty/nonconstant cases.
  Optional substring lengths and search starts follow the existing String and
  Sequence overload convention. This mode has the same assertion-only
  self-check option.

  `scripts/compare-nodes --regexp-entail` compares
  `src/theory/strings/regexp_entail.{h,cpp}` and, through it,
  `regexp_eval.{h,cpp}`: consumption from either end and both, with what is
  left of the strings and the regular expressions; constness, nullability and
  its output parameter on failure; membership of constant strings, by NFA and
  by the search that intersections and complements need; fixed lengths and
  cached lower and upper bounds, with and without a rewriter; generalization
  of strings; and inclusion, with and without a shared cache. Regular
  expressions are random trees over every operator safe mode has, also with
  variables, ranges that are not of characters, and characters beyond ASCII.
  Inclusions come last, after every id is compared: cvc5 visits a hash set of
  positions, whose order decides in which order nodes are made. cvc5's side is
  compiled with one correction (above). Native tests port
  regexp_operation_black.cpp, and compare membership, nullability, lengths,
  inclusion and consumption on small regular expressions with their languages
  up to length 3, computed from the meaning of each operator. This mode has
  the same assertion-only self-check option. `compare-generated` checks the
  identifiers and names of `rewrites.{h,cpp}`.

  `scripts/compare-nodes --strings-utils` compares
  `src/theory/strings/skolem_cache.{h,cpp}` and what is ported of
  `theory_strings_utils.{h,cpp}`: every kind of cached skolem, with and
  without a rewriter, and which skolems each cache has allocated; the bound
  variables of reductions; substrings, units and constant endpoints;
  collected equalities with the empty word; internal quantified formulas;
  eager reductions and length lemmas; and the conclusions of the concatenation,
  decomposition and extensionality rules in both directions. Strings and
  sequences of integers both take part, and every term made is compared by id.
  Native tests port theory_strings_utils_white.cpp and
  theory_strings_skolem_cache_black.cpp, and evaluate the lemmas and
  conclusions on all short strings that satisfy their premises, with each
  skolem replaced by the term it purifies. This mode has the same
  assertion-only self-check option.

  `scripts/compare-nodes --strings-rewriter` compares
  `src/theory/strings/strings_entail.{h,cpp}`,
  `sequences_rewriter.{h,cpp}` and `strings_rewriter.{h,cpp}`, which are
  complete. The rewriters are set up as the theory of strings sets
  them up in safe mode. The terms are those of cvc5's unit tests of these
  files and some made for rewrites that the others miss, and then random ones
  of strings, sequences of integers and regular expressions. Each is
  rewritten in full, post- and pre-rewritten, rewritten by the named rules of
  its kind, and passed to the entailment tests, always with the results
  compared by id. With three seeds, 184 of the 188 reasons for a rewrite
  (`Rewrite`) occur; `CTN_ITOS_NON_DIGIT`,
  `CTN_SUBSTR`, `REPL_REPL2_INV_ID` and `SS_COMBINE_EQ` do not, as rewrites
  tried before them apply to every term we tried for them.
  The mode also checks what rewriting means: a term and what it is
  rewritten to, also by a named rule, are evaluated under the same random
  values for the variables, and must agree whenever both reach a value. That
  is how the flaw in the overlap rules (above) showed on cvc5's side.
  Inclusion visits a hash set of characters, so the terms for characters are
  made first. Native tests port sequences_rewriter_white.cpp and
  strings_rewriter_white.cpp; as in cvc5, the former compares the results of
  the extended rewriter. This mode has the same assertion-only self-check
  option.
  `scripts/compare-nodes --extended-rewriter` compares `ExtendedRewriter`
  (`Rewriter::extendedRewrite`), aggressive and not, over the rewriters
  ported so far, with `TermUtil` and `Theory::theoryOf` and `isLeafOf` of a
  node. The terms are those of `--strings-rewriter`, some made for rewrites
  that the others miss, and random ones of Booleans, numbers, bit-vectors,
  strings, sequences, sets, an unnamed sort and quantifiers, with many `ite`
  and few variables. It also checks that values are kept, as above. The quantifier,
  datatype, array and set rewriters are the identity on both sides in this mode; their
  modes below enable their rewriting. With two seeds, every named rewrite
  occurs but for the three that nothing reaches (cvc5-changes.md, "Code that
  nothing reaches").

  `scripts/compare-nodes --arrays-rewriter` compares the array rewriter
  (`src/theory/arrays/theory_arrays_rewriter.{h,cpp}`): pre/post/full rewriting,
  constant normalization (including changing the default of a finite array),
  operator normalization, its three named rules and their registration and
  lookup, and caches. The Boolean, builtin, UF, BV, arithmetic and string
  rewriters are enabled in this mode. Directed terms cover overwrites, redundant stores, store ordering,
  symbolic index equalities and disequalities, and unknown indices that stop
  normalization. Random terms include Boolean, bit-vector, integer, real and string indices,
  scalar values and nested arrays. Post-rewriting is tested on rewritten children,
  as its contract requires. Both drivers evaluate terms and their rewrites under
  the same assignments, and compare scalar values whenever evaluation reaches
  them. Native regressions also check finite-array canonicalization, nested
  selects, caches and the named rules' failure contracts. The optional conversion
  proof generator of `computeNormalizeOp` is used in proof reconstruction.
  This mode supports `--assertions --self-check`.

  `scripts/compare-nodes --sets-rewriter` compares safe set rewriting
  (`src/theory/sets/theory_sets_rewriter.{h,cpp}`) and the remaining normal-form
  helpers (`src/theory/sets/normal_form.h`). The constructor fixes cardinality
  and relation rewriting off, as `TheorySets` does after safe-mode defaults.
  Set cardinality is deleted ("Safe mode decides the scope"), so there is
  no `SET_CARD` case.
  The excluded relation, complement, comprehension and function-taking
  operators and their helpers are not ported.
  This mode enables the scalar and array rewriters too, and compares pre/post
  responses, full rewriting, caches, relative node ids, resource counts,
  `SETS_EVAL_OP` dispatch and lookup, membership expansion and equality helpers.
  It tests both template arguments of `elementsToSet`, extraction, `mkBop`
  suffixes and empty cases, and characteristic sets. Directed and random terms
  include nested sets and sets of constant arrays. Post-rewriting is called on
  rewritten children; subset is eliminated in pre-rewriting, so its unreachable
  post-rewrite fallback is not called. Evaluation compares scalar results and
  membership probes under common assignments whenever both reach a value.
  Native regressions cover set algebra, choice, predicates, opaque cardinality,
  nested sets and normal-form utilities; the upstream set-rewriter unit test
  tests only `set.map`, which safe mode excludes. The core's upstream
  4000-level membership test now uses the real set rewriter. This mode supports
  `--assertions --self-check`.

  `scripts/compare-nodes --datatypes-rewriter` compares the datatype rewriter
  (`src/theory/datatypes/datatypes_rewriter.{h,cpp}`) and tuple projection
  construction (`src/theory/datatypes/tuple_utils.{h,cpp}`). It enables the scalar,
  array and set rewriters too. It compares pre/post response statuses, full
  rewriting, caches, relative node ids, resource counts, all eleven supported
  named rules and lookup of the nine registered ones. Cases include recursive
  and mutually recursive datatypes, single-constructor datatypes, parametric
  list constructors with and without ascriptions, selectors of matching and
  other constructors, shared selectors, updater collapse and expansion, cycle
  rules, tuple projections with empty and repeated indices, and size and height
  bounds. Shared-selector options may change between definition expansions;
  pre/post rewriting remains independent of them, as in cvc5.
  SyGuS cases cover ground and partial grammar terms, formal substitutions,
  any-constant and zero-weight identity constructors, and symbolic testers that
  ordinary rewriting keeps even when a grammar has only one constructor.
  Both drivers evaluate terms and rewrites under common assignments and compare
  scalar values when they reach them. Native regressions cover these contracts.
  The comparison links a temporary copy of the SMT-LIB printer with the shared
  tuple selector correction described above; it changes nothing in `deps/cvc5`.
  Codatatypes and their normalization and de Bruijn helpers, match, and nullable
  operators are excluded by safe mode and are not ported. This mode supports
  `--assertions --self-check`.

  `scripts/compare-nodes --quantifiers-attributes` compares the safe computation
  of `src/theory/quantifiers/quantifiers_attributes.{h,cpp}`. It tests user
  keyword attributes and internal markers, SyGuS classification and side
  conditions, patterns and pools, quantifier-elimination and structure
  preservation, bounded quantifiers, names, numeric ids and instantiation
  levels. It compares fresh and reused `QAttributes`, explicit cache computation
  and queries before computation, repeated computations, marker mutations,
  printed formulas and relative node ids, including temporary-node reclamation.
  Internal skolem keys reuse seeded enum numerals, as in other modes.
  Name computation uses `PrintBenchmark::markNoPrint`. Recursive function
  definitions and oracles, their attributes and queries, and the expert
  finite-model-finding attribute for recursive definitions are excluded.
  With the context-dependent function-definition set excluded, `QuantAttributes`
  needs no context argument; its ordinary cache remains. This mode supports
  `--assertions --self-check`.

  `scripts/compare-nodes --quantifiers-utils` compares `QuantPhaseReq` from
  `src/theory/quantifiers/quant_util.{h,cpp}` and the static `QuantDSplit::split`
  computation from `src/theory/quantifiers/quant_split.{h,cpp}`. It compares
  phase maps, conflicts, repeated initialization, equality requirements for
  instantiation constants and purified terms, and both polarity outputs for
  Boolean operators, conditionals and quantifiers. Datatype splitting covers
  nullary and single-constructor types, tuples, recursive, mutually recursive
  and parametric types, non-first variables, remaining binder order, annotation
  substitution and cached field-variable identities. Relative node ids and
  printed terms are checked, and results are type-checked. Native regressions
  independently enumerate finite datatype and Boolean domains to check that
  splitting preserves truth. The rest of the dynamic split (ownership, scheduling, inference and proofs)
  is compared on cvc5's regressions instead (see "Progress assessment"). This
  mode supports `--assertions --self-check`.

  `scripts/compare-nodes --bv-inverter-utils` compares the eight positive-
  equality condition builders retained from
  `src/theory/quantifiers/bv_inverter_utils.{h,cpp}` and their private shift
  helper. It covers operand positions, variable shifts, width-one cases,
  symbolic and constant operands, sign extension and widths through 128 bits.
  Exact formulas, relative node ids, types, resource counts and evaluations
  agree with cvc5. Native tests enumerate small domains to check solution
  existence and the implications, including division by zero and large shifts.
  Arbitrary-precision constant numerals remain supported by both drivers.

  `scripts/compare-nodes --bv-inverter` also compares the safe subset of
  `src/theory/quantifiers/bv_inverter.{h,cpp}` and Boolean `getBvInvertSolve` and
  `MACRO_BOOL_BV_INVERT_SOLVE`: positive equality inversion without a rewriter
  or witness query, reversed paths and destructive consumption, cached solve
  variables, success and failure outputs, and POST_DSL rule registration and
  lookup. Direct inverses cover NOT, negation, addition, XOR and multiplication
  by odd constants. Paths requiring conditions still build their implications before
  failing, preserving cvc5's node construction. Conditions never become
  equalities without the excluded CEGQI rewriter, so no witness-requiring
  operation succeeds. CONCAT paths are rejected before solving. Native tests
  independently enumerate equalities to check equivalence. The comparison also
  runs the safe binary to confirm that CEGQI BV and entailed-equality elimination
  options are refused, while restricted equality inversion is active.
  Both modes support `--assertions --self-check`.

  `scripts/compare-nodes --quantifiers-rewriter` compares the safe computation
  in `src/theory/quantifiers/quantifiers_rewriter.{h,cpp}`: eager merging,
  existential elimination, shadow removal, NNF, conjunctive and free-variable
  miniscoping, aggressive miniscoping, cached prenex renaming, equality and
  infinite-projection variable elimination, ITE lifting, array select/store
  expansion, fully applied HO_APPLY conversion, conditional splitting and
  datatype expansion. All 17 named rules and their registration contexts are
  compared, with terms, relative node identities, statuses, types and resource
  counts. The corpus covers patterns, pool additions, preserved structure,
  duplicate binders, capture hazards and each safe option variation, including
  NONE prenexing set internally by `--fmf-bound`. Random bodies combine Boolean
  structure and nonlinear arithmetic. Native tests independently interpret
  finite Boolean and bit-vector quantifiers to check preservation of truth.
  `hasClosure` and the capture check `hasBoundVar(n, fvs)` in
  `src/expr/node_algorithm.{h,cpp}` are ported too. This mode supports
  `--assertions --self-check`.

  Safe mode excludes extended quantifier-body rewriting, entailed equality
  elimination, Leibniz elimination, datatype-tester ITE splitting and global
  prenexing. The rewriter therefore needs no pointer back to `Rewriter` (its
  only consumer was extended body rewriting). The global-prenex helpers
  `mkForall`, their internal markers and `isPrenexNormalForm` have no safe
  caller and are omitted. Proof reconstruction for quantifier rewrites is
  covered by whole runs with proof checking.

  `scripts/compare-nodes --proofs` compares the proof DAG, node manager,
  checker framework, primitive argument decoding, assumption tracking and
  congruence rule selection from `src/proof/proof_node*`, `proof_checker`,
  `proof_rule_checker` and the symmetric-fact helpers in `proof.{h,cpp}`.
  Shared nodes and deep clones, scope boundaries, repeated assumptions,
  first-registration wins, trusted callbacks, reset, all four proof-check
  modes, lazy verification and rule-check statistics are covered. Small rule
  callbacks isolate framework behavior; the corpus also registers the
  production Boolean and UF rule checkers on both sides. Native tests check that
  fatal paths abort (using subprocesses), including mismatched conclusions, unclosed
  scopes, invalid trusted levels and cycles under eager checking.

  `src/theory/booleans/proof_checker.{h,cpp}` is ported with its 50 ordinary
  rules: resolution, chain and macro-chain resolution, factoring, reordering,
  Boolean deductions and the CNF clauses. Resolution and chain resolution
  remove the first pivot occurrence; macro-chain resolution removes all
  occurrences and compares literal sets. A disjunctive pivot can itself be a
  unit clause. The daily corpus covers these distinctions, clause order and
  multiplicity, invalid shapes and indices, and all deduction/CNF schemas.
  Focused native regressions also check each deduction and CNF schema over
  all assignments of three Boolean variables. The three level-1 trusted
  registrations (`SAT_REFUTATION`, `DRAT_REFUTATION`, `SAT_EXTERNAL_PROVE`)
  retain cvc5's placeholder conclusions; they do not verify an external
  certificate or authorize `unsat`. Every emitted `unsat` still requires
  pathos acceptance.

  `src/theory/uf/proof_checker.{h,cpp}` is ported with 12 safe-mode rules:
  reflexivity, equality/disequality symmetry, ordered transitivity, congruence
  (ordinary, n-ary, pairwise and internal application), Boolean equality
  introduction/elimination, and unsigned BV-to-integer bounds.
  Congruence preserves parameterized operators and closure variable lists.
  `src/theory/arith/arith_utilities` now includes `mkInRange` and
  `ubvToIntRange`, using an arbitrary-precision upper bound of `2^width`.
  Focused regressions exercise real proof-manager dispatch, indexed BV
  operators, quantifier patterns, function-operator substitutions and the
  bounds through 129 bits; the existing daily proof corpus includes the UF
  rules too. `HO_CONG` is retained: the conversion proof generator uses its
  explicit `APPLY_UF` kind argument when a function operator changes.
  `HO_APP_ENCODE` is omitted: its only producer is `HoExtension`, created only
  in higher-order logic, which the safe binary rejects. The generic internal
  HO_APPLY conversion utilities remain.

  `proof-pedantic` is expert, defaults to zero and is never set internally;
  its nonzero failure paths are omitted. Trusted rule levels still have to
  be stored and queried. Kind decoding rejects an out-of-range numeral,
  where C++ casts it to an invalid enum value. Deduplicated/minimized scope
  assumptions may have a different order because they come from a hash set;
  the comparison sorts these argument lists, and native tests check closure
  and conclusions. Proof text is not required to match cvc5. The mode also
  supports `--assertions --self-check`.

  `scripts/compare-nodes --proof-database` compares `CDProof`'s database in
  `src/proof/proof.{h,cpp}`, `ProofGenerator` and its overwrite policy,
  `ProofStep` and `ProofStepBuffer`, `AssumptionProofGenerator` and
  `BufferedProofGenerator`. It covers out-of-order assembly, assumption-hole
  replacement, symmetry for equalities and disequalities, all overwrite
  policies, required-child failures, shallow/root-only and copied/DAG imports,
  repeated lookups, generator imports, optional premise sharing and all safe
  proof-check modes. Multiple databases share a push/pop context; independent
  databases retain their own context. Pop retracts table entries, while
  updates to already shared proof nodes persist, as in cvc5. Native tests
  independently verify pointer sharing, clone isolation, map lifetimes and
  valid reverse TRANS proofs under eager checking.

  cvc5's proof-step buffer and buffered generator are compiled with the two
  corrections listed above. The original versions are linked under separate
  names and expected to exhibit the stale uniqueness entry and inconsistent
  reverse TRANS result; the latter is replayed using cvc5's actual UF rule
  checker. A post-visit proof update also checks that replacing a node with
  a same-conclusion child keeps the proof acyclic. The rest of the corpus
  uses the same small callbacks as `--proofs` to test assembly independently
  of production rule-checker coverage. The source checkout is untouched.
  This mode supports `--assertions --self-check`. Whole solver runs with
  proof checking exercise the production rule handlers, CPC reconstruction
  and pathos integration.

  The same mode also compares `LazyCDProof` and `LazyCDProofChain`
  (`src/proof/lazy_proof`, `lazy_proof_chain`) and eager closure checks
  (`proof_ensure_closed`). A controllable generator fixture records requests
  and supplies shared proofs or null. The corpus checks late registration,
  forced replacement, default generators, automatic symmetry and cancellation,
  cache retries and rollback, ownership boundaries, recursive/nonrecursive
  defaults, chain links and random graphs with and without cycles. Lazy
  expansion only fills owned leaves: returned generator subproofs are final.
  Chain expansion instead mutates the returned shared proof DAGs, connects
  transitive free assumptions and cuts cyclic dependencies. Scoped assumptions
  are handled by the existing free-assumption queries. Native regressions also
  check that generator links do not create ownership cycles, cached identities
  do not retain proof terms, and closure failures abort. All four safe
  proof-check modes are retained; closure checks require both proof production
  and EAGER checking, because the safe build has no tracing. The null-generator
  TRUST branch of `LazyCDProof::addLazyStep` is covered too.

  Trust-node construction (`src/proof/trust_node`) and eager proof caching
  (`eager_proof_generator`) now share that corpus: all four obligation kinds,
  null/replaced generators, exact stored proof identity, context-dependent and
  independent caches, overwrites, scoped lemmas/conflicts, rewrites,
  propagations and split lemmas. Trusted-step generation
  (`trust_proof_generator`), manager/database/buffer convenience methods and
  lazy null-generator steps are compared in all four proof-check modes. These
  TRUST steps are construction placeholders; they confer no external proof
  guarantee. The rule callbacks remain fixtures, and pathos acceptance is
  still required for every emitted `unsat`.

  The term conversion proof generator (`src/proof/conv_proof_generator`),
  with the term context stack and node hash (`src/expr/term_context_stack`,
  `term_context_node`) and RtfTermContext, shares that corpus too. Each
  scenario makes a generator under one of the twelve combinations of policy
  (fixpoint or once), cache policy (static, dynamic, never), and term context
  (RtfTermContext or none), with or without operator rewriting, bound to the
  database context or not. It then registers pre- and post-rewrite steps
  in every form: a rule, a proof step, a theory rewrite, a trusted step, and a
  lazy generator, which has a proof or none. The steps rewrite over
  uninterpreted functions, arithmetic, `ite`, Boolean connectives and a
  quantifier. It asks for registered steps, rewrites and proves terms (also
  across push and pop), and asks for a trivial proof. Each step rewrites to a
  smaller term and no term gets two targets, as cvc5's callers ensure and its
  assertions require. Every step is one its checker accepts: with
  assertions, a cached proof is checked again when it is added. For that
  the scenario registers cvc5's UF checker for the congruence rules.

  The sequence of conversion generators (`src/proof/conv_seq_proof_generator`)
  shares the corpus as well. Its one to three components are conversion
  generators that pre-rewrite a registered term once, or table generators
  holding a proof of each of their steps. Each scenario converts chains of
  terms through the components and makes a trust node of each chain. That
  node's generator is the sequence when several steps changed the term, the
  one component when one did, and none when none did. The scenarios ask the
  sequence for proofs of whole chains and of subsequences, including
  conversions registered one by one, and register a chain again after a pop
  has removed it. cvc5's default of no context cannot work, so eikon
  requires one (cvc5-changes.md, "Code that nothing reaches").

  The built-in checker registers `ASSUME`, `SCOPE`, `EVALUATE`,
  `DISTINCT_VALUES`, `ACI_NORM`, `ABSORB` and `THEORY_REWRITE`. Macro
  rewrites and trusted placeholders retain their cvc5 registration levels.
  The native Boolean refutation test uses the production Boolean and built-in
  checkers in eager mode, derives `false` from four clauses, checks the free
  assumptions, and discharges them with `SCOPE`.

  `scripts/compare-nodes --equality-engine` compares the equality engine
  (`src/theory/uf/equality_engine.{h,cpp}`, `equality_engine_notify.h`,
  `equality_engine_types.h`), `EqProof` (`eq_proof.{h,cpp}`) and
  `ProofEqEngine` (`proof_equality_engine.{h,cpp}`) with the pinned C++
  objects, in scenarios over a fixed set of integer and Boolean terms:
  applications of uninterpreted functions and a predicate, sums the engine
  may evaluate, constants, and the equalities between them. Each scenario
  makes engines, some the masters of others, with and without constants and
  any terms as triggers and with `ADD` interpreted or not, and some with a
  `ProofEqEngine`. It adds terms, trigger terms and predicates, asserts
  equalities and predicates, and pushes and pops a SAT context inside a user
  context. Compared exactly: term presence, representatives, equality and
  disequality, classes and the order of their members, trigger
  representatives, every notification in order (a callback may refuse), and
  explanations, as lists of literals and as `EqProof` trees (rule,
  conclusion, children). `addToProof` then builds a proof of each
  explanation, whose conclusion and free assumptions are compared.
  `ProofEqEngine` asserts facts by `TRANS` or `TRUST` steps, by a
  conjunction, by a step buffer and by a generator, explains literals, and
  makes conflicts and lemmas; their trust nodes are compared by kind, proven
  formula, and the conclusion and free assumptions of their proof. Proof
  text is not compared. The minimized scopes of conflicts and lemmas are
  compared as sets, since cvc5 orders them by a hash set; their contents
  depend on the steps `addToProof` chooses, which is why `eq_proof.rs` ports
  `eq_proof.cpp` function for function.

  The same mode compares the builtin proof checker
  (`src/theory/builtin/proof_checker.{h,cpp}`, with `src/proof/annotation_id`)
  in its first fifth, before any engine: the rewriter orients an equality by
  the ids of its sides, and ids stop being comparable once the engines make
  nodes of their own. `EQ check` asks `ProofChecker::checkDebug` for the
  conclusion of a step: `SUBS`, `MACRO_SR_EQ_INTRO` and the three
  `MACRO_SR_PRED_*` rules over substitutions of each method (equalities and
  their conjunctions, literals, formulas), applied in sequence, at once and
  to a fixpoint through `SubstitutionMap`, with each rewriting method, and
  `ANNOTATE`, `SCOPE`, `MACRO_REWRITE`, `EVALUATE`, `DISTINCT_VALUES`,
  `ACI_NORM`, `TRUST` and `TRUST_THEORY_REWRITE`. Some steps hold and some
  do not, by their methods, by an argument that is no identifier, and by
  equalities turned around, which only rewriting makes the same. The steps
  keep to what cvc5 asserts of the steps it makes, and leave out what it
  aborts on (`Unhandled`): no theory pre- or post-rewrite method, an
  equality method on equalities only, and a fixpoint substitution with
  distinct keys that ends. Integers name methods, annotations and theories
  that cvc5 and eikon number alike (for theories, up to `THEORY_BV`); eikon
  declines a number that names no method or annotation, as for `MethodId`
  (below). `ITE_EQ` uses `RemoveTermFormulas::getAxiomFor`.
  `ENCODE_EQ_INTRO` and `DSL_REWRITE`, which consult the rewrite database
  that the proof checker is given, are not compared yet; native tests check
  them on the proofs that `RewriteDbProofCons` reconstructs
  ([test/unit/rewrite_proofs.rs](../test/unit/rewrite_proofs.rs)).
  Among these checks, `EQ tpsb` drives a `TheoryProofStepBuffer`
  (`src/proof/theory_proof_step_buffer.{h,cpp}`) over the same checker:
  `applyEqIntro`, `applyPredTransform`, `applyPredIntro` and `applyPredElim`
  under the same constraints, with and without the expected conclusion, and
  `factorReorderElimDoubleNeg` and `elimDoubleNegLit` on clauses with double
  negations and repeated literals; each answer has the result and every step
  in the buffer (conclusion, rule, premises, arguments). A buffer that keeps
  its steps unique does not also make them symmetric, where eikon's
  `popStep` is corrected (above), and no caller of this class keeps them
  unique.
  `EQ tsm` drives `TrustSubstitutionMap`s (`src/theory/trust_substitutions`,
  with `src/proof/proof_set.h`) on the user context, which is pushed and
  popped among them: substitutions with no generator (a trusted step), by
  a step, by a generator, or solved from a literal: their equality, that
  equality turned around, `p` or `(not p)` for `p = true` or `p = false`,
  or another literal (a trusted step); the substitutions
  of another map; definitions `forall y. (h y) = s` as `define-fun` adds
  them, with `h` also substituted by a lambda, and a body whose binder an
  argument would be captured by. Each map is applied with and without
  rewriting, and with proofs: the answer has the result, the trust node and
  what its proof proves (conclusion and free assumptions), and the same for
  `expandDefinitions` and the generator of a solved substitution. Keys are
  distinct and acyclic, as `SubstitutionMap` asserts. The quantifier
  checker validates `INSTANTIATE` and `ALPHA_EQUIV` during definition
  expansion on both sides. A separate case checks these rules and
  `SKOLEM_INTRO` and `QUANT_VAR_REORDERING` directly. The first fifth makes
  every numeral up to 255 before any step, as `--proofs` does, since a
  trusted step's identifier is a different numeral in cvc5 than in eikon
  (enumerations without deleted entries, above).

  The drivers ask only what cvc5's callers ask. An explanation is asked for
  what holds, of an engine that is no other's master: a slave forwards its
  merges to its master without reasons, and cvc5 asks masters for no
  explanations. A theory in conflict, because its engine is inconsistent or
  `ProofEqEngine` sent a conflict, asserts and explains nothing until the
  SAT context is popped below the conflict (`Theory::check`,
  `InferenceManagerBuffered::doPendingFacts`). This matters: a conflict's
  explanation is added to `ProofEqEngine`'s lazy proof, in the SAT context,
  and a later explanation at the same level can reuse its steps, leaking
  premises; both cvc5 and eikon then abort. Facts are kept out of their own
  reasons, and lemma conclusions out of their premises, as no caller makes
  them. Explanations ask mostly for recently asserted literals, and most
  conflicts are followed by a backtrack; on seed 9, 31 to 38% of the
  explanations and 17 to 45% of the conflicts and lemmas were answered
  rather than refused.

  cvc5's `eq_proof.cpp` and `proof_equality_engine.cpp` are compiled with
  the corrections listed in "What must match". On 2026-12-12, seeds 1 to 23
  and 20261212 matched at 100,000 operations each (about two seconds per
  run); `--assertions --self-check` passed on seeds 1, 9 and 20261212. The
  mode is in the daily plan. Native tests also cover interpreted
  evaluation, n-ary congruence proofs, and explanations requested from
  inside the constant-conflict callback. `EqProof::addToProof` reuses the UF
  and Boolean rules and the rewrite-only forms of `MACRO_SR_PRED_INTRO`,
  `MACRO_SR_PRED_TRANSFORM` and `MACRO_SR_PRED_ELIM`. Whole solver runs
  exercise the integration with the theory inference manager and proof
  postprocessor.

  `TrustId`, like `ProofRule`, follows cvc5's order with excluded
  theory/extension identifiers omitted. `src/rewriter/rewrites`
  ports rewrite-id encoding/decoding from `rewrites_template.cpp`, and the
  generated rules are registered in `RewriteDb` ("The RARE rules", below).
  The generated-source
  comparison checks identifier order, printed names and complete lookup
  arrays. Invalid or unported integer enum values are rejected, as for kinds.
  The differential corpus seeds every encoded numeral before use, and prints
  decoded trust/rewrite names in proof arguments: source and Rust enum numbers
  intentionally differ after omitted entries.

  `scripts/compare-nodes --resources` compares `src/util/resource_manager.{h,cpp}`
  and the statistics (`src/util/statistics_registry.{h,cpp}`,
  `statistics_stats.{h,cpp}`, `statistics_value.{h,cpp}`). Each side makes
  managers with their own options, registries and listeners, which spend every
  ported `Resource` and `InferenceId`, change limits, begin and end calls, are
  disabled, get terminators and parents, and are destroyed. After each
  operation, both print how often the listener was notified and the terminator
  polled, which limits are reached, and all statistics, also as a difference
  from a snapshot. Limits in time are in the native tests only, as are timers.
  `compare-generated` checks the identifiers of both enumerations, their order
  and the names of the inferences. Native tests port
  stats_black.cpp; cvc5's resource_manager_white.cpp tests only
  `getRemainingTime`, which is left out.

## Progress assessment (2026-12-14)

The following dated snapshots record the initial safe-mode port through
December 16, 2026. For the latest completion assessment and whole-regression
results, see [Current state](#current-state).

The December 14 estimate was **about 35% complete, with a 30–45% range**
(an assistant's estimate, revised from about 20% on 2026-12-11), for the full
safe-mode port, including proof production and the checked-`unsat`
requirement. It estimated engineering effort.

At that stage, on cvc5's regress0 with proofs checked
(`scripts/compare-regress --check-proofs`, at `46428d8`, with the arrays
theory), 769 runs print exactly what cvc5 prints, every `unsat` among them
accepted by pathos; 490 are inputs cvc5 refuses, 10 are expected
differences, none differs otherwise, and 1730 stop at a theory not yet
ported: arithmetic (1297), bit vectors (407), quantifiers (14) and
datatypes (11). (At `fa8431f`, before arrays: 738 the same, 1761 stopped,
32 of them at arrays.) Inputs
without a logic, or with `ALL`, build every theory, so arithmetic stops many
that use none of it.

In place by December 15: terms and types, contexts, options, printing,
evaluation and the safe rewriters; the parser, the API and the CLI; SMT control and
preprocessing as far as the regressions reach; the SAT layer (MiniSat, the
CNF stream, the SAT proof manager); the theory engine, the equality engine,
UF, arrays, arithmetic (TheoryArith with the linear solver and the
nonlinear extension's incremental linearization; the nonlinear solvers
that safe mode turns off are left out) and bit vectors (TheoryBV with the
internal bit-blaster, the only BV solver safe mode allows, its proofs and
the adapter's bit-vector fragment), datatypes (TheoryDatatypes without
codatatypes, which safe mode refuses, and without the SyGuS extension,
which needs quantifiers) and sets (TheorySets without cardinality,
relations and the extended and higher-order operators, which safe mode
excludes); proofs from the SAT solver to the input (postprocessing, RARE
reconstruction), CPC printing, the unsat core manager and the gate to
pathos. The work remaining then was concentrated in the other theory solvers
(quantifiers about 40,000 lines of cvc5; strings)
with their proofs and the adapter's growing fragment, and in CaDiCaL, whose
port is expected from outside eikon ("What must match").

On 2026-12-15, with the bit-vector theory, cvc5's regress0/bv
(`scripts/compare-regress --check-proofs regress0/bv`, 435 files): 413 runs
print exactly what cvc5 prints, every `unsat` among them accepted by
pathos; 10 are inputs cvc5 refuses, one an expected difference, none
differs otherwise, and 41 stop at what is not yet ported (datatypes 26,
the ackermann pass 8, the BV macro rewrite elaborator 4, UF's conversions
solver 2, quantifiers 1). With the BV macro rewrite elaborator and the
eager bit-blasting passes (`bv-eager-atoms`, `ackermann`), those 12 are the
same as cvc5's too.

On the whole of regress0 at `1d88640` (2924 files), with proofs checked:
1393 runs are the same as cvc5's (998 before bit vectors), 482 are inputs
cvc5 refuses, 12 expected differences, none differs otherwise, and 1112
stop at what is not yet ported: datatypes 856, strings 138, quantifiers 83,
sets 14, and 21 others, of which the ackermann pass and the BV macro
elaborator (13) are ported since. Without proofs: 1333 the same, 484
refused, 11 expected, 2 slow (eikon past 30 seconds where cvc5 is not; one
of them, regress0/uf/iso_icl_repgen004.smtv1.smt2, takes 29 seconds before
bit vectors too, against cvc5's 14), none differs, and 1169 stop: datatypes
574, quantifiers 82, the unconstrained-simplifier pass 60 (ported since,
and the 60 now the same), strings 26 and 15 others.

With the datatypes theory, of the 853 inputs of regress0 that stopped at
datatypes without proofs, 15 are the same as cvc5's, none differs, and 847
stop at another theory: sets 827 (an input without a logic, or with `ALL`,
builds every theory), quantifiers 19 and strings 1. regress0/datatypes
(113 files) without proofs: 10 the same, 15 refused, 3 expected, none
differs, 86 stop at sets.

With the sets theory (`theory/sets`, with the theory strategy of
`theory/strategy` and `theory/step` that it runs on), regress0/sets (99
files) without proofs: 26 the same as cvc5's, 27 refused, none differs, 47
stop at strings or quantifiers; regress0 and regress1 sets with proofs
checked (220 files): 43 the same, every `unsat` among them accepted by
pathos, 108 refused, none differs, 70 stop at strings or quantifiers. The
824 inputs of regress0 that stopped at sets without proofs all stop at
strings now, but 5 that are the same as cvc5's: their logic, or none,
enables strings too, which comes after sets in the order in which the
engine initializes the theories.

The quantifiers theory was in progress on 2026-12-15. Ported at that point:
its utilities (registry, state, term database and registry, instantiation and
skolemization with their proofs, the instantiation evaluator, the
first-order model, the equality query, the inference manager), the model
builder (`fmf/model_builder`), the quantifiers engine
(`theory/quantifiers_engine`), `QuantifiersModules`, `TheoryQuantifiers`
and the master equality engine (`master_eq_notify`), wired into the theory
engine, equality-engine manager, model manager, `Theory` and `Valuation`;
of the modules, alpha-equivalence, the pool strategy, with the term tuple
enumerator (`term_tuple_enumerator`, but not its relevant-domain
enumerator), and e-matching (`ematching/`: the instantiation engine, its
user-pattern and automatic-trigger strategies, the pattern term selector,
the trigger, its trie and database, the match generators and the
candidate generators, with `inst_match` and `quant_relevance`; not the
higher-order trigger, the variable match generator or the relational
match generator, which safe mode never makes), conflict-based
instantiation (`quant_conflict_find`), and the full model checker with the
model engine (`fmf/full_model_check`, `fmf/first_order_model_fmc`,
`fmf/model_engine`, with `quant_rep_bound_ext` and
`theory/rep_set_iterator`), and counterexample-guided instantiation
(`cegqi/`: the strategy, the instantiator of a quantified formula and
those for arithmetic, datatypes and bit-vectors, with `ceg_utils` and
`vts_term_cache`; not nested quantifier elimination, which safe mode
refuses, nor the word-level inversion of bit-vectors, which it turns
off), and the dynamic split (`quant_split`), which cvc5 makes in every
logic with datatypes.
`--finite-model-find` also makes UF's cardinality extension
(`uf/cardinality_extension`, ported): `--uf-ss`, which could turn it off,
is a regular option, and safe mode allows one. `--fmf-bound` makes bounded
integers (`fmf/bounded_integers`, ported). Logic `ALL` and the
logics with strings need more: cvc5 sets `--strings-exp` for them, which
asks for the full model checker (in the quantifiers engine's constructor),
bounded integers and the model engine. As cvc5 does, eikon constructs
`TheoryQuantifiers`, and so the quantifiers engine, in every logic; these
inputs stopped at the full model checker until it was ported, and now
stop at strings. On regress0 without proofs, with the engine in
place: 1425 the same as cvc5's, 485 refused, 11 expected, 2 slow, none
differs, and 1076 stop (the same counts as before it): at the full model
checker 969 (966 with strings, which stopped at strings before, and 3 with
`--fmf-bound` or `--finite-model-find`), at a quantifiers module 85, at the
SyGuS term database 13, and 9 others. With e-matching and conflict-based
instantiation (2026-12-15), regress0/quantifiers gives 71 the same as
cvc5's, 9 refused, 1 expected, none differs, and 105 stop: at the full
model checker 67 (with strings or finite model finding), at cegqi 32 and
at the SyGuS term database 6. Run with `--no-cegqi` added on both sides,
the inputs without command-line options give cvc5's answer on 24 of
regress0/quantifiers (14 `unsat`, 8 `unknown`, 2 `sat`) and 36 of
regress1/quantifiers (24 `unsat`, 11 `unknown`, 1 `sat`), and cvc5's
error on 14 and 16; every other one (56 and 46) stops at a module not yet
ported or at a difference already known (refused options and logics,
parse errors). With `--no-cbqi` too, which leaves e-matching alone, the
answers are the same, but one regress1 input runs out of time on both.
On the 15
of these inputs on which conflict-based instantiation makes instances,
eikon makes as many rounds and as many instances of each kind as cvc5
(`--stats-internal`); with proofs checked, pathos accepts eikon's proof of
10, and 5 stop at the elaboration of a quantifier rewrite
(`MACRO_QUANT_*`), not yet ported. With the full model checker and the
model engine, regress0/quantifiers gives the same counts, but the 105
inputs that stop do so at strings 66, at cegqi 33 and at the SyGuS term
database 6. With the cardinality extension too, regress0/fmf and
regress1/fmf give 46 the same as cvc5's (4 of them answers, the others
refusing options both), 13 refused, none differs, and 43 stop, at strings
or cegqi. Run with `--finite-model-find` added, the quantified inputs of
regress0 to regress2 in the logics `UF`, `AUF`, `AX`, `UFBV`, `BV`, `UFDT`
and `DT` give cvc5's output on all 15 that do not stop at cegqi (8 are
refused): 4 `sat`, models included, and 11 `unsat`. On 5 of them,
compared with `--stats-internal`, every count is cvc5's: instances, rounds
and the cardinality extension's lemmas. With proofs checked, pathos
accepts 7 of the 11 `unsat`; 4 stop at the `MACRO_QUANT_*` elaborations. With bounded
integers too, regress0/fmf and regress1/fmf give the same counts, and the
same inputs run with `--fmf-bound` instead give cvc5's output on the 15
that do not stop at cegqi (8 refused); on inputs written for it, in `UF`
and `UFFS`, eikon gives cvc5's answers and models, or its error. With
counterexample-guided instantiation (2026-12-15), regress0/quantifiers
gives 99 the same as cvc5's (71 before), 9 refused, 1 expected, none
differs, and 77 stop: at strings 66, at the SyGuS term database 6, at the
enumerative strategy 3 and at the dynamic split 2. With proofs checked,
90 are the same, and 9 more stop at the `MACRO_QUANT_*` elaborations.
regress1/quantifiers gives 135 the same, 16 refused, 2 expected (a logic
name with `FP`, and `--relevant-triggers`), none differs, and 84 stop: at
strings 42, at the SyGuS term database 18, at quantifier elimination 8, at
the dynamic split 6, at the enumerative strategy 5, at
`get-instantiations` 4 and at model-based instantiation 1. regress0/fmf
and regress1/fmf give 53 the same (46 before), 13 refused, none differs,
and 36 stop, at strings 32 and at the dynamic split 4. On thirteen inputs
written for it, in `LIA`, `LRA` and `BV` (strict bounds, so virtual
terms, `ite` terms, extracts, nested quantifiers) and in `UFDTLIA` with
`--quant-dsplit=none`, eikon gives cvc5's answers and models, and every
count of `--stats-internal` is cvc5's (instances, rounds, lemmas by kind,
resource steps), apart from MiniSat's `sat::` counts, which eikon does not
port yet. With the dynamic split too, the 50 quantified inputs of
regress0 to regress2 in a logic with datatypes (including those that
stopped at it) give 44 the same as cvc5's (18 answers, 26 errors both),
2 expected (a logic name with `FP`), none differs, and 4 stop, at strings,
the SyGuS term database and the enumerative strategy; with proofs
checked, 40 are the same and 5 more stop at the `MACRO_QUANT_*`
elaborations. On five inputs written for it, with and without
`--finite-model-find` and `--quant-dsplit=agg`, eikon gives cvc5's
answers and models and its `--stats-internal` counts, split lemmas
included, and pathos accepts eikon's proofs of the two whose `unsat`
rests on a split (split variable first, and second).
With the elaborations of the quantifier macro rewrites (2026-12-15:
`MACRO_QUANT_*` in `rewriter/basic_rewrite_rcons`, with the proofs that
`QuantifiersRewriter::computeRewriteBody` and `getVarElim` produce for
them) and of `MACRO_BOOL_BV_INVERT_SOLVE` (with the proof of
`TheoryBoolRewriter::getBvInvertSolve`), proofs no longer stop any input
of these sets: what stops, stops at a module not yet ported, as without
proofs. With proofs checked, regress0/quantifiers gives 101 the same as
cvc5's (90 before), 9 refused, 1 expected, none differs, and 75 stop: at
strings 66, at the SyGuS term database 6 and at the enumerative strategy
3. regress1/quantifiers gives 141 the same, 16 refused, 2 expected, none
differs, and 78 stop: at strings 42, at the SyGuS term database 18, at
quantifier elimination 8, at the enumerative strategy 5, at
`get-instantiations` 4 and at model-based instantiation 1. The 50 inputs
with datatypes above give 45 the same (40 before), 2 expected, and 3 stop
(strings 2, the enumerative strategy 1), and the 22 quantified inputs of
regress0/bv and regress1/bv give 17 the same, 3 refused, and 2 stop at
strings. Of the 31 quantified inputs in the logics listed above on which
both answer `unsat` with `--finite-model-find` added, pathos accepts
eikon's proof of 30. The other stopped at the adapter's sort constructors,
since added (below, "The rule for `unsat`").
With the enumerative strategy and the relevant domain (2026-12-15:
`inst_strategy_enumerative`, `relevant_domain`, the relevant domain's tuple
enumerator in `term_tuple_enumerator`, and `PolarityTermContext` in
`expr/term_context`), the 46 regressions of regress0 to regress3 that
use `--full-saturate-quant`, `--enum-inst` or `--enum-inst-interleave`
give 34 the same as cvc5's, 6 refused, none differs, and 15 stop at
strings, with proofs checked as without them; with proofs checked,
regress0/quantifiers gives 104 the same (101 before), 9 refused, 1
expected, none differs, and 72 stop, at strings 66 and at the SyGuS term
database 6. Run with
`--full-saturate-quant` added, the 738 quantified inputs of regress0 and
regress1 without strings or sequences give 251 the same, 176 refused, 4
expected (a logic name with `FP`, two of them not in compare-regress, as
they require cvc5's non-safe mode), and 306 stop at a module not yet
ported; one more takes eikon 7.3 s against cvc5's 2.8 s, with or without
the option. On the regressions written for the strategy and on six
inputs written for the relevant domain (variables isolated from
inequalities, `Int` merged with `Real`, `ite` arguments, two variables
merged), eikon gives cvc5's answers, and its `--stats-internal` counts,
instances and enumerated instances included, with `--full-saturate-quant`,
`--enum-inst-interleave`, and `--full-saturate-quant --no-e-matching
--no-cbqi`, which leaves the instances to the strategy. Of the 201 inputs
of the 251 that finish within 5 s with the last options, 192 spend cvc5's
resources step for step. On the smallest of those that did not (`(I 0)`,
`(forall ((x Int)) (=> (and (I x) (< x 3)) (I (+ x 1))))` in `UFLIA`),
cvc5 created the integer `2` before the strategy's first round, and eikon
only when it rewrote the second instance; the relevant domain orders its
terms by the ids of their representatives, so cvc5 tried `2` before the
term `(+ 3 1)` that the domain builds in the first round, and eikon after
it. A build of the reference that prints a backtrace where `2` is made
showed the `bv-to-int` pass's constructor, which eikon now copies (above,
"Nodes that left-out code makes"); that brought 3 more inputs to cvc5's
steps. Of the 9 that differ, 2 differ by an id-dependent hash order (above,
"Hash tables iterate in their own order"), as making 1 to 11 unused
integers after the passes shows: regress1/quantifiers issue5482-rtf-no-fv
and z3.620661-no-fv-trigger change between cvc5's steps and others as the
count changes (the first spends cvc5's steps with 2, 7, 9 or 11 more, the
second with 1, 5, 6 or 7). Open: the other 7 (issue5662-nl-tc,
bignum_quant, cbqi-sdlx-fixpoint-3-dd, infer-arith-trigger-eq,
prenex-scholl-smt08_RNDPRE_RNDPRE_4_6, set3, smtlib46f14a), of which 3
differ without the strategy too.
With quantifier elimination (2026-12-15: `smt/quant_elim_solver` and
`NestedQe`'s static methods in `theory/quantifiers/cegqi/nested_qe`), of
the 16 regressions of regress0 to regress3 that call `get-qe`, 10 give
cvc5's answers, with proofs checked as without them, and 6 stop, at
strings 4 and at the SyGuS term database 2; regress0/quantifiers is
unchanged (104 the same, none differs). On 15 inputs written for it
(closed formulas, `get-qe-disjunct`, assertions, `Int` with `Real`,
nested quantifiers two and three deep, uninterpreted functions), run with
`-i` as 9 of them make several queries, eikon prints cvc5's answers, with
proofs checked as without them; without `-i` it refuses their second
query, and a nested elimination that fails differs (both above, "What
must match"). Inputs in nonlinear integer arithmetic stop at the SyGuS
term database.
With the instantiation lists (2026-12-15: `theory/quantifiers/
instantiation_list`, `toStream` of its lists in `printer/printer`,
`UnsatCoreManager::getRelevantQuantTermVectors`, and SolverEngine's
`printInstantiations` and the methods that ask the quantifiers engine),
the four regressions that dump or print instantiations give cvc5's
output; with proofs checked, two of them differ as expected (above).
With SyGuS instantiation (2026-12-16: the SyGuS term database and its
helpers in `theory/quantifiers/sygus`, `theory/quantifiers/
fun_def_evaluator`, `expr/free_var_cache`, `theory/datatypes/
sygus_simple_sym` and `sygus_extension`, `SygusGrammarCons` and
`theory/quantifiers/sygus_inst`), which SetDefaults turns on for
quantified nonlinear integer arithmetic, all 38 quantified `NIA`, `NIRA`
and `UFNIA` regressions of regress0 and regress1 run, with proofs checked:
37 give cvc5's answers, and on regress1/quantifiers/dd_verisec-dt-sygus
eikon answers `unsat` (pathos accepts the proof) where cvc5 runs out of
time, which the hash order of counterexample-guided instantiation
explains (above, "Hash tables iterate in their own order"). The three
regressions written for `--sygus-inst` set no logic, so they stop at
strings.
With model-based instantiation (2026-12-16: `theory/quantifiers/
inst_strategy_mbqi` and `mbqi_enum`, with the SyGuS enumerator they use:
`theory/quantifiers/sygus/sygus_enumerator`, `sygus_enumerator_callback`
and `enum_val_generator`, `expr/sygus_term_enumerator`, and
`computeExpandedDefinitionForms` in `theory/datatypes/
sygus_datatype_utils`), the 56 regressions of regress0 to regress2 that
use `--mbqi` or `--mbqi-enum` give 44 the same as cvc5's and 12 refused,
none differs, with proofs checked as without them. Only 10 of the 44 reach
an answer: safe mode refuses the others' options too, among them
`--mbqi --mbqi-enum` (two regular options), so no regression reaches
`--mbqi-enum`. Run with `--mbqi` added, the 191 quantified inputs of
regress0 and regress1 quantifiers and fmf without options give 179 the
same, 8 refused and 4 different: 3 expected (two logic names and
qe-closed-str-re, above) and issue8157-duplicate-conflicts, where eikon
panicked in MiniSat's `resetTrail` when an MBQI subsolver was dropped (a
borrow held across `notifyBacktrack`), now fixed: it answers `unknown` as
cvc5 does. With `--mbqi-enum` they give 179 the same and 8 refused; cvc5
runs out of 10 s on 2 (issue8157 and a logic name), and 2 differ as
expected. With proofs checked, parametric-lists stops at pathos's adapter,
as without model-based instantiation, and ufdt-solve-model-built did too
until eikon stopped copying cvc5's subsolver proof checks ("What must
match"); it now answers `unknown` as cvc5 does.
issue11066-fresh-binders-err failed pathos with or without the options, as
cvc5's own proof of it does, until eikon named distinct bound variables
apart ("What must match").
With the SyGuS solver (2026-12-16: `smt/sygus_solver`,
`theory/quantifiers/sygus/synth_engine` and `synth_conjecture` with its
modules, among them `cegis`, `cegis_core_connective`, `cegis_unif`,
`sygus_pbe` with the `sygus_unif` family, `ce_guided_single_inv` with
`sygus_reconstruct`, `template_infer` and `sygus_repair_const`; the
expression miner and solution filter; and abduction and interpolation,
`smt/abduction_solver`, `smt/interpolation_solver`, `sygus_abduct` and
`sygus_interpol`), compare-regress, which now runs the `.sy` regressions
too, gives on regress0/sygus 59 the same as cvc5's, 1 expected
(print-grammar, above) and 1 unported (find-synth, since ported and the
same: below); on regress1/sygus 205 the same, 9 refused and 6 unported
(find-synth, likewise); on regress2/sygus all 27
runs the same; and on the 39 regressions
of regress0 to regress2 that ask for abducts or interpolants, 37 the same,
2 refused and 1 expected (issue13082-interpol-ensure-literal, above). They
run without proofs only: cvc5 refuses SyGuS with proofs ("sygus not
supported with proofs or unsat cores"), and so does eikon.
With find-synth (2026-12-16: `smt/find_synth_solver`,
`theory/quantifiers/sygus/synth_finder`, `rewrite_verifier`,
`query_generator` with its basic generator, and the grammars of
`preprocessing/passes/synth_rew_rules`), the 20 regressions of regress0
to regress3 that call find-synth give 19 runs the same as cvc5's (the 6 of
regress1/rr-verify stop at the same error on an expert option) and 3
refused by both; none differs. On hand-written inputs for each target, with and without
`-o sygus-sol-gterm` and `--sygus-stream`, the output is cvc5's, up to the
ids of bound variables (above) and, for `--sygus-stream` under a time
limit, how far each gets; `:rewrite_unsound` differs as "What must match"
says.

With the central equality engine (2026-12-16), the eight regress0 runs
that previously stopped at `--ee-mode=central` now give cvc5's output,
with proofs checked and without. Across the 19 files in regress0 through
regress2 that select central mode on the command line or in the input,
11 central and 6 distributed runs match in each proof configuration.
cvc5 refuses 12 more runs. Both solvers exceed 30 seconds on
`regress2/quantifiers/exp-trivially-dd3.smt2` in both equality engine
modes. The [unit tests](../test/unit/theory/ee_manager_central.rs) check
that theories share the engine and its proof engine, and that popping an
arithmetic equality inferred from two bounds clears a UF conflict.

The December 16 comparison after the pathos adapter extensions and
`ProofNodeToSExpr`, with `normalize` still present, is recorded in
[Current state](#regression-comparison-2026-12-16).

For a reproducible scale check, at `fa8431f`, `src/` contains 450 Rust
files and 151,650 lines. "Port of" headers reference 713 of upstream's
1,675 C++ source/header files in `src/` (222,234 of 524,895 lines), against
330 files (105,696 lines) and 216 Rust files (63,399 lines) at `d588f21`.
These figures include partial ports and upstream code excluded by safe
mode, so they cannot measure completion. They also omit the separate
CaDiCaL and checker work. These figures describe the December 14 snapshot.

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
| `cvc5parser` (library) | `src/parser/` | `eikon-parser` (library `eikon_parser`), crate root `src/parser/lib.rs` |
| `cvc5-bin` (executable) | `src/main/` | `eikon-bin` (executable `eikon`), crate root `src/main/main.rs` |

As in cvc5, the parser reaches the solver only through its public API, and
the separate package enforces it. `src/lib.rs` and `src/parser/lib.rs` are
the files with no cvc5 counterpart, because every Rust crate needs a root;
the executable's root is main.rs, the port of main.cpp, which also declares
the modules of src/main. The driver uses some of the libraries' internals,
as cvc5's does: the parser's commands (`eikon_parser::commands`) and the
members of the API that cvc5 makes it a friend of, which are `pub` and
hidden from the documentation (`Solver::d_slv`, `Command::d_cmd`,
`SymbolManager::toSymManager`).
The parser's API keeps its paths (`include/cvc5/cvc5_parser.rs`,
`src/api/cpp/cvc5_parser.rs`), outside `src/parser/`, and the parser's crate
root mounts them as its modules `include` and `api`, as `src/lib.rs` mounts
the solver's; it re-exports what the header declares, so that
`eikon_parser::InputParser` names `cvc5::parser::InputParser`.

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

**cvc5's public headers keep their path too** (decided).
`include/cvc5/x.h` is `include/cvc5/x.rs`, outside `src/`, a module of the
eikon crate (`crate::include::cvc5::x`) that [src/lib.rs](../src/lib.rs)
mounts. What the header declares and `src/api/cpp/x.cpp` defines is
defined in `src/api/cpp/x.rs`, which holds the `impl`s; the header's names
that only the C API uses (under `CVC5_API_USE_C_ENUMS`) go with the C
bindings. What the headers declare in namespace `cvc5`, which
`cvc5::internal` sees unqualified, is re-exported at the crate root
(`crate::SkolemId`). The reason: the internals use the API's enumerations
(`SkolemId`, the proof rules, `UnknownExplanation`), and a cvc5 developer
looks for them in these files
([include/cvc5/cvc5_skolem_id.rs](../include/cvc5/cvc5_skolem_id.rs),
[src/api/cpp/cvc5_skolem_id.rs](../src/api/cpp/cvc5_skolem_id.rs)).

**Each ported file says what it ports.** Its first line is a doc comment
naming the cvc5 files at the pin, for example
`//! Port of src/theory/arith/arith_rewriter.{h,cpp}.` Within a file, the
order of definitions follows cvc5's. What the file does not port yet, it
says.

**Third-party code keeps its notices.** What eikon is linked against, and
the code of others that its source follows, is listed with its license in
[licenses/THIRD-PARTY.md](../licenses/THIRD-PARTY.md), whose texts are in
[licenses/](../licenses/); `--copyright` names the libraries, as cvc5's
does. A dependency added or moved to another version is listed there (the
test `base::third_party` compares the list with Cargo.lock). A cvc5 file
that is itself third-party code (MiniSat's, in `src/prop/minisat`) keeps
its notice when ported, and its license is added to the list, as is
CaDiCaL's when it is ported.

**Build options are Cargo features.** cvc5's `CVC5_ASSERTIONS` and
`CVC5_DEBUG` are the features `assertions` and `debug`. The safe build
defines neither, and neither does eikon by default. `CVC5_TRACING` has no
feature, as tracing is not ported (above).

**Not ported:** `src/lib/` (C replacements for platform functions),
`src/include/` (export macros), the C, Java and Python bindings in
`src/api/{c,java,python}`, and what safe mode excludes (above).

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
cvc5's files, copied, without what safe mode excludes: the `kinds.toml` of a
theory safe mode disables is not copied, and from the others whole entries
are removed (with the comments above them), never edited, so that what
remains is cvc5's text. [scripts/compare-generated](../scripts/compare-generated)
leaves the missing kinds out of cvc5's tables and checks that the rest agree,
in cvc5's order. The options files of the modules safe mode keeps are copied
with a first line naming the file, and without whole entries: the options
of what safe mode disables ("Simplified", above) and, in
main_options.toml, the two options of TPTP models (above); compare-generated compares each module's
long names, modes and holder, and the holders of `Options`, with cvc5's. A
C++ template pair (`kind_template.h`, `kind_template.cpp`) becomes one Rust
template (`kind_template.rs`), and mkoptions.py's pair of module templates
one file for each module (`arith_options.rs`). mkoptions.py also writes
main/options.rs, the command line, from
[src/main/options_template.rs](../src/main/options_template.rs); the
driver's package runs it again in its own build script
([src/main/build.rs](../src/main/build.rs)), with the root package's
inputs. The kinds files carry C++
expressions, which [src/expr/rust_expr.py](../src/expr/rust_expr.py)
translates by the conventions below.

**The RARE rules.** [src/rewriter/mkrewrites.py](../src/rewriter/mkrewrites.py)
reads cvc5's RARE files, copied unchanged to the same paths
(`src/theory/<theory>/rewrites*`; check-pin checks that they are cvc5's),
with cvc5's parser and term classes (`rw_parser.py`, `node.py`, `rule.py`,
`util.py`, beside it). It writes one module for each RARE file, the function
`addRules` that the `RewriteDb` constructor calls, and the RARE rules of
`ProofRewriteRule`: their identifiers between the `rules` markers of
[include/cvc5/cvc5_proof_rule.rs](../include/cvc5/cvc5_proof_rule.rs) (a
template, as cvc5's header is), and their names in the printer of
[src/api/cpp/cvc5_proof_rule_template.rs](../src/api/cpp/cvc5_proof_rule_template.rs).
eikon leaves out cvc5's expert RARE files (arith/rewrites-transcendentals,
sets/rewrites-card and bags/rewrites), whose rules are about what safe mode
excludes, so the safe build's 485 RARE rules are 465 in eikon, in cvc5's
order (compare-generated). `node.py` and `rw_parser.py` leave out the
operators and sorts that only those files use.

The build runs Python 3.11 or later, or an older Python with the `tomli`
package, and the `pyparsing` package, as cvc5's does; set `PYTHON` to
choose it.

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
GMP.

malachite contains `unsafe` code, and so do the nine crates it brings, none
of them optional: `wide`, `safe_arch` and `bytemuck` (SIMD, in its FFT
multiplication), `hashbrown`, `foldhash`, `ryu`, `libm`, `itertools` and
`either`. None binds C or C++. Accepted by the maintainer for now
(2026-12-09), on the terms pathos accepted it, which uses malachite in the
same way: eikon requires exactly the version pathos requires (`=0.14.0` of
the three crates, as pathos at `b0c45276` and at `3782c7fc`), and
its `Cargo.lock` holds the same twelve crates as the lockfile of pathos's
checker, at the same versions and checksums (checked again at the pin;
pathos's checker, now a dependency, brings no other crate). So a
binary that links pathos has one malachite, and pathos's account of its
`unsafe` code,
[Pathos's dependency account](https://github.com/daniel-larraz/pathos/blob/b0c45276fd7c916f06e7b67978bc57ea99dbd846/docs/dependencies.md),
holds for eikon's too. That account (pathos's `scripts/unsafe-reach`,
2026-11-14): only the FFT multiplication, which malachite uses for numbers
of about 25,000 bits and more, reaches `unsafe` lines, 17 of them on x86-64
Linux; all are arithmetic on vectors of doubles, behind a run-time check of
the CPU's features, and none indexes with a value the input chooses, so
what could go wrong is a wrong product, not a memory error. The other
crates' `unsafe` code is not in the binaries.

There is no setting that removes it all. Without its default features
malachite leaves out its AVX2 kernels (8 of the 17 lines), but it then
multiplies large numbers about 45 times more slowly (pathos measured it),
and `wide` and `safe_arch` stay. Replacing malachite in eikon alone, which
`util/integer` and `util/rational` would allow, gains nothing if eikon links
pathos, whose numbers are malachite's (pathos is called in-process: "The
rule for `unsat`", below). A change of the version of any of the twelve
crates is made with the maintainer, and with pathos's.

That premise no longer holds. Since the pin moved to pathos `98f7af80`
(2026-12-22), pathos's checker computes with its own numbers
(`generated/cpc-checker/src/num.rs`, which are what pathos proves), and
malachite is an optional feature of the checker, which eikon does not turn
on; its `Cargo.lock` lost the checker's three malachite dependencies. So
eikon's malachite is now eikon's alone, still `=0.14.0` with the same
twelve crates. Open (for the maintainer): whether to keep malachite, now
that it is no longer the numbers of the checker eikon links, or to compute
`util/integer` and `util/rational` with other numbers.

Open: the reference build takes GMP from the system (Homebrew's 6.3.0 at
present), so the GMP whose behaviour eikon matches is pinned by nothing in
`scripts/deps.lock`.

**Fatal errors.** `Assert`, `AlwaysAssert`, `Unreachable`, `Unhandled` and
their relatives are macros (`Assert!(cond, "msg {}", x)` for
`Assert(cond) << "msg " << x`). A fatal failure prints where it happened and
aborts, as cvc5's `FatalStream` does ([src/base/check.rs](../src/base/check.rs)).

**Inheritance and virtual methods** (decided; first applied to the type
enumerators, [src/theory/type_enumerator.rs](../src/theory/type_enumerator.rs)).
A class that declares virtual methods is a trait of its name. Its pure
virtual methods are the trait's required methods, and its other methods are
provided methods: a virtual method it defines is one that an implementation
overrides where cvc5's does (among the conventions decided by an agent), and
the rest are overridden by none. Its data members are in
a struct `<Class>_data` (`TypeEnumeratorInterface_data`), whose `new` is the
class's constructor; each derived class holds it as its first field, `base`,
as an exception class holds its base, and lends it to the provided methods
through a required accessor of the same name
(`fn TypeEnumeratorInterface_data(&self)`). A derived class is a struct that
implements the trait, with its overrides in cvc5's order. A class template
that derives from the base for each class `T` and implements a method from
`T` (the CRTP `TypeEnumeratorBase<T>`, whose `clone()` calls `T`'s copy
constructor) is a supertrait with a blanket implementation for every `T`. An
object owned through a pointer to its base (`TypeEnumeratorInterface* d_te`,
deleted by its owner) is a `Box<dyn Trait>`; one lent is a `&dyn Trait` or
`&mut dyn Trait`, and an override that returns its own class
(`BooleanEnumerator& operator++()`) returns the trait object. A copy
constructor is `Clone`: derived where it copies member by member, and
written out as cvc5 writes it otherwise (`ArrayEnumerator`'s makes the array
type again). A destructor that cvc5 writes out is `Drop` and does what it
does, in its order (both in
[src/theory/arrays/type_enumerator.rs](../src/theory/arrays/type_enumerator.rs)).
One case is still open (below).

A `dynamic_cast` from a base class to a derived one (decided by an assistant,
2026-12-14; [src/parser/commands.rs](../src/parser/commands.rs),
[src/parser/command_status.rs](../src/parser/command_status.rs)) asks the
object: the base's trait has a required method `upcast(&self, TypeId) ->
Option<&dyn Any>`, as `ExceptionClass` has (below), which a class answers
with itself for its own type and otherwise passes to its `base`, and
`impl dyn Trait { fn dynamic_cast<D: 'static>(&self) -> Option<&D> }` calls
it (`cmd.dynamic_cast::<CheckSatCommand>()`). A class between the two that
declares no virtual method of its own (`DeclarationDefinitionCommand`) is a
struct that its derived classes hold as `base`, with an inherent `upcast`.

**Streams** (decided by an agent with the maintainer's leave, 2026-12-09;
[src/base/ostream.rs](../src/base/ostream.rs)). cvc5 keeps the printer's
settings in the stream: `options::ioutils` stores the output language,
`--dag-thresh`, `--expr-depth` and five more in each `std::ostream`'s
`iword`, `out << n` prints with `out`'s, and a fresh `std::stringstream`
prints with the defaults that the printer options set. Some code sets them
on a stream before printing to it (TypeNode's `toStream` sets a DAG
threshold of 0; the proof printers set several). So `std::ostream` is a
trait `ostream: fmt::Write` with `iword(index) -> &mut i64`, and
`std::ios_base::xalloc` is a global counter. Three streams implement it:

- `stringstream`, a `String` with its words; `ss.str()` is `str()`, and
  `ss.str(s)`, which replaces the text and keeps the words, is
  `str_string(s)` (an overload, so a suffix: below);
- the standard streams `cout()` and `cerr()`, thread-local
  `Rc<RefCell<stdstream>>`s, which the managed streams' `operator*` returns;
- `formatter_stream`, a `fmt::Formatter` with words of its own, through
  which a `Display` implementation writes as to a fresh stream;
- `null_os()`, the stream that discards what it is given
  ([src/base/output.rs](../src/base/output.rs)).

Input streams are a trait `istream` in
[src/base/istream.rs](../src/base/istream.rs), with `read` and `get` and a
failure flag that stays set, as C++'s does; `ifstream`, the standard input
`cin()` and `stringstream` implement it (decided by an assistant, 2026-12-14). The
parser reads its input through it. `cin()` also keeps the end-of-file flag
apart and reads a line as `get(std::streambuf&)` does, for the driver's
interactive shell, which reads only it.

A pointer to a stream that may be changed (the warning channel's `d_os`)
is an `Rc<RefCell<dyn ostream>>`, and two are the same stream when they
point to the same object. A global object of cvc5's that holds one
(`WarningChannel`) is thread-local, as `cout()` is, behind a function of its
name; `Warning() << a << b` is `Warning!(a, b)`.

`std::ostream&` is `&mut dyn ostream` everywhere, the type rules' `errOut`
included. A function that takes two streams, which a caller may make the
same (`PrintBenchmark::printDeclarationsFrom(out, out, ...)`), takes the
second as an `Option<&mut dyn ostream>`, `None` meaning the first, since
Rust lends one stream mutably only once (decided by an assistant, 2026-12-14). `out << a << b` is `stream!(out, a, b)`, which calls
`StreamOut::stream_out` on each item. Every `Display` type writes its text
that way. `Node`, `TNode` and `TypeNode` implement `StreamOut` with
`toStream(out)` and have no `Display`, so what prints them sees the stream's
words; so does every class whose `operator<<` prints one (the datatype
classes `DType`, `DTypeConstructor` and `DTypeSelector`, payloads that
hold a type or node, `smt::Model`, `UnsatCore`). A node or type that cvc5 writes into a fresh `std::stringstream` for
a message is written to a `stringstream`, or with `toString()` into
`format!`.

io_utils is generated as cvc5 generates it
([src/options/io_utils_template.rs](../src/options/io_utils_template.rs)).
Each printer option has `setDefault*`, `apply*` and `get*`, and its index
comes from `xalloc` on first use. `Scope` saves the stream's settings and
restores them when it is dropped. It lends the stream it holds
(`let mut scope = Scope::new(out); applyDagThresh(&mut *scope, 0);`),
since Rust does not let the stream be used while `Scope` holds it. All of it
is safe Rust: nothing writes through a C++ stream.

**Context-dependent state** (decided by an agent with the maintainer's leave,
2026-12-09; [src/context/context.rs](../src/context/context.rs)). In cvc5 a
`Context` holds a stack of `Scope`s, each scope a list of the
`ContextObj`s that changed in it, and each object the scope of its current
version and a copy of its previous one, in memory from the context's memory
manager; a pop walks the list and writes each copy back through raw
pointers. Here:

- A `Context` lives in an `Rc`, as the NodeManager does (`Context::new()`
  returns one, and `this()` gives it back). Its scopes are `Rc<Scope>`s,
  and a scope reaches its context through a `Weak`. `UserContext`, which
  adds nothing to `Context`, is a type alias of it.
- `ContextObj` is a trait (above, "Inheritance and virtual methods"): `save`
  and `restore` are its required methods, and its members are in
  `ContextObj_data`, which holds a `Weak` to the object itself. An object of
  a derived class (`CDO_obj`, `CDList_obj`, …) lives in an `Rc`, built with
  `Rc::new_cyclic`, and its user owns a handle of the class's name (`CDO`,
  `CDList`, …) that holds the `Rc` and dereferences to it.
- A scope holds a `Weak` to each object that changed in it, in the order of
  cvc5's chain, and its `delete`, which `pop` calls where cvc5 deletes the
  scope, restores them most recent first. An object dropped before then is
  skipped, where cvc5's `destroy` unlinks it.
- The copy that cvc5's `save` makes is kept in the object itself: the
  derived class keeps a stack of the members it restores, and
  `ContextObj_data` a stack of the scope of each copy. `save` pushes, and
  `restore` pops. So the ContextMemoryManager, which allocates only the
  copies and the scopes, is not ported. The bottom scope keeps no list: it
  is never popped, and only tracing reads its list.
- A `ContextNotifyObj` is a trait too, and the context keeps a `Weak` to
  each one, so a dropped object leaves the list. A pop copies the list
  before it notifies, so an object dropped or added by another's
  notification is skipped, as cvc5's walk of its list does.
- When a `Context` is dropped its `Rc` is gone, so a restore that would
  reach the context panics. cvc5's restores do not reach it.

The reason is memory safety: the context and its objects point at one
another, and a `Weak` is the pointer that may outlive what it points at.
Ids and the order in which a pop frees what the objects hold are checked by
compare-nodes (above, "How it is checked").

**Order of destruction** (decided by an agent with the maintainer's leave,
2026-12-09). libc++ destroys a vector's elements from the back, an object's
members in the reverse order of their declaration, and a pair's `second`
before its `first`; Rust drops each from the front. Where destruction frees
nodes, the order decides which of them are still zombies when more than
5000 are collected, and so which ids they keep if built again. Where it can
free nodes, eikon destroys in libc++'s order: `Drop` is written out where
the derived order differs (a list truncated from the back, a hash map's
element dropping its data before its key). src/context does so, and
compare-nodes checks it with trackers. The term layer and the parser have not
been audited for it yet. A reference built with libstdc++, as `scripts/fetch-cvc5` builds
it on Linux, destroys a vector's elements from the front, so there the
comparisons that cross the 5000th zombie on purpose (`--substitutions` at
100000 operations or more, for example) differ where the order shows; the
daily validation runs on macOS.

One exception is left: `TrustSubstitutionMap` releases its members after
`d_tsubs` (a `CDList`) in cvc5's order, but Rust then drops `d_subs` (the
`SubstitutionMap`) before `d_tsubs`, where cvc5 destroys `d_tsubs` first.
Neither can be moved out of in `Drop`. The substituted terms in `d_subs`
are held by the equalities of `d_tsubs`, so only the nodes of `d_subs`'s
cache can become zombies before rather than after those equalities. That
changes an id only when a map is destroyed (with proofs, by a user pop in
non-clausal simplification) as the zombies pass 5000, and then only which
of those nodes keep their ids if built again.

A parameter that C++ takes by value and the function assigns to is destroyed
with the caller's full expression, not when the function returns, on the ABIs
of macOS and Linux. The node first passed is freed at the assignment, the one
last assigned at the end of that expression. In Rust such a parameter is a
`&mut Node`, and the caller passes a temporary copy, `f(&mut x.clone())`,
which lives exactly as long (`ArithEntail::rewriteArith`). Likewise a
variable that C++ assigns again, in a loop for example, is one `let mut` in
Rust and not a new binding each time, so that its old node dies at the
assignment (`ArithEntail::inferZerosInSumGeq`). Both orders showed in
comparisons: a node that dies later can be just past the 5000th.

**Conventions** (decided):

- An overload that differs only by trailing parameters, and a default
  argument, become one function whose trailing parameters are `Option`s.
  Other overloads keep the cvc5 name and are told apart by a generic
  parameter where one fits, otherwise by a suffix.
- A homogeneous variadic pack of Kind arguments is a slice (`kinds: &[Kind]`),
  retaining the source's default-kind behavior for an empty slice
  (`expr/algorithm/flatten` and `arith::flattenAndCollectSum`). Overloads on
  the first parameter's type follow the method convention below: the two
  flatten overloads are methods of TNode and NodeManager, in flatten.rs.
- A variadic template that forwards its pack to a constructor takes that
  constructor as a closure, which it calls with what it adds itself
  (decided with the maintainer, 2026-12-12). `CDProofSet<T>::allocateProof
  (Args&&... args)` makes a `T(env, args..., name)`; in eikon it takes
  `make: impl FnOnce(&Rc<Env>, &str) -> T` and calls `make(env, &name)`
  ([src/proof/proof_set.rs](../src/proof/proof_set.rs)). Rust has no
  variadic generics; the arguments appear at the call site instead.
- A free function overloaded on the type of its first parameter becomes a
  method of that type: `kind::toString(k)` is `k.toString()`.
- A constructor call `T(args)` is `T::new(args)`; a constructor overloaded on
  the type of one argument takes `impl Into<…>`. A default constructor is
  `Default`.
- `operator<<` to a stream is `stream!` (above, "Streams"), and a class's
  `operator<<` is `Display`, or `StreamOut` where what it prints depends on
  the stream's settings. Arithmetic, comparison and index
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
  `NodeValueConstCompare<T, pool>` is `NodeValueConstCompare::<T, pool>`
  with `const pool: bool`.
- The C++ standard library's exceptions that cvc5 throws or catches
  (`std::invalid_argument`, …) keep their names in
  [src/base/stdexcept.rs](../src/base/stdexcept.rs), and cvc5's `Exception`
  derives from its `exception` as in C++.
- A method whose cvc5 name is that of a standard trait method (`Rational::cmp`)
  keeps it; Clippy's `should_implement_trait` is allowed.
- A free function overloaded on its first parameter's type becomes a method
  of that type only where the type has no method of that name. The
  `TypeConstant` overloads of `kind::getCardinality`, `isWellFounded` and
  `mkGroundTerm` are methods of `TypeConstant` (`tc.getCardinality()`); the
  `TypeNode` overloads stay free functions of `kind`
  (`kind::getCardinality(&tn)`), which `TypeNode::getCardinality` and
  `TypeNode::isWellFounded` call as in cvc5
  ([src/expr/type_properties_template.rs](../src/expr/type_properties_template.rs)).
- A method overloaded with one that has the same parameters but a leading
  `TypeNode t`, for which it uses the object's own type, takes the suffix
  `_self`: `DType::getCardinality(t)` and `getCardinality_self()`,
  `isFinite(t, fmfEnabled)` and `isFinite_self(fmfEnabled)`. cvc5 declares
  the overload with `t` first, so this is the rule for suffixes (below,
  among the conventions decided by an agent), with a suffix that says what the
  overload without `t` uses.

- A reference member that a class binds to an object it owns (`const
  options::HolderARITH& arith;`, bound to `*d_arith`) is an accessor of the
  same name, `arith()`, since a struct cannot hold a reference to its own
  field; the owner keeps cvc5's member (`d_arith`). Code reads
  `options().arith().nlExt` where cvc5 reads `options().arith.nlExt`
  ([src/options/options_template.rs](../src/options/options_template.rs)).
- `std::bitset<N>` is `[bool; N]`: `b.set(i)` is `b[i] = true` and
  `b.test(i)` is `b[i]` (`outputTagHolder`).
- An identifier that is a Rust keyword is a raw identifier: the option `in`
  is `r#in`.
- A struct whose members have default initializers (an options holder) is
  `Default`, written out with the initializers in the members' order.
  (This and the three above were decided with the options, 2026-12-09.)

**Conventions decided by an agent.** These are applied in the term layer and
the util payloads. The maintainer left the open proposals to an agent's
judgment (2026-12-09), so they stand until the maintainer reverses one:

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
- A cast from an integer to an enumeration (`Kind(i)`,
  `static_cast<InternalSkolemId>(i)`) is `T::new(i)`.
- Of a const and a non-const accessor pair (`const Rational&
  getRationalValue() const` and `Rational& getRationalValue()`), only the
  const one is ported; callers of the other use the field.
- A bare `#ifdef CVC5_ASSERTIONS` block is `#[cfg(feature = "assertions")]`.
- A C++ template with type parameters whose code calls static members of its
  arguments (`SimpleTypeRule<R, A0, A1, A2>` calling `R::mkType(nm)`) is a
  generic struct holding a `PhantomData` of its parameters, with cvc5's
  defaults, and what it calls is a trait the arguments implement, named for
  their role (`ReturnType`, `ArgType`); a `static constexpr` member is an
  associated constant. Generated code names it with a turbofish
  (`SimpleTypeRule::<RBool, AInteger>::computeType`), and Rust fills in the
  defaults ([src/expr/type_checker_util.rs](../src/expr/type_checker_util.rs)).
  BV `RewriteRule` specializations likewise implement a trait for their
  static operations (`RewriteRuleImplementation`). Their enum parameter is
  its integer as a const generic, as for rewriter cache tags, and
  `ApplyRuleToChildren` uses the integer of `Kind`. `LinearRewriteStrategy`
  retains cvc5's 20 type parameters and defaults, with `PhantomData` and
  calls to the trait methods in source order.
- `std::ostream*` (a stream that may be null, such as a type rule's
  `errOut`) is `Option<&mut dyn ostream>`; `(*errOut) << a << b` is
  `stream!(errOut, a, b)`. A write's failure is ignored, as a C++ stream's
  failure is not checked either.
- Passing `errOut` on and using it again (`checkMaybeBitVector(t, errOut)`
  in a loop) reborrows it as `NodeManager::getType` does:
  `errOut.as_mut().map(|e| &mut **e as &mut dyn ostream)`.
  `errOut.as_deref_mut()` keeps the trait object's lifetime, so it borrows
  `errOut` for good and fails in a loop.
- A write to `*errOut` that cvc5 does not guard with `if (errOut)` is
  `errOut.unwrap()`: where cvc5 dereferences a null pointer, eikon panics.
  Each such place is in [cvc5-changes.md](cvc5-changes.md)
  ([src/theory/bv/theory_bv_type_rules.rs](../src/theory/bv/theory_bv_type_rules.rs)).
- An exception that holds a node (`TypeCheckingExceptionPrivate`) cannot
  carry it in the panic, which must be `Send`: it holds a key into a table
  of the thread that threw it, which keeps the node, counted, until the
  exception is dropped, as cvc5's `new Node(node)` does until its destructor
  ([src/expr/node.rs](../src/expr/node.rs)).
- Printing (`operator<<` of a `Kind`, `Node` or `TypeNode`) goes through
  printer/printer, as in cvc5: `NodeValue::toStream` asks the stream's
  printer, and so does a `Kind`'s `StreamOut`, so a kind has no `Display`.
  An error message that cvc5 writes with `<< k` into an error stream does
  the same (`stream!(errOut, ..., n.getKind())`); one that eikon formats
  for a fatal error (`Unhandled!`, `InternalError!`) writes the kind's name,
  `k.toString()`. `NodeValue::toStream` and `toString` take the `Rc` that
  holds the node value (`self: &Rc<Self>`), since printing makes a `TNode`
  of it. `Debug` of a node or a type stays a short form for test failures.
- A virtual method that the class defines, rather than declares pure, is a
  provided method of its trait, which an implementation overrides where
  cvc5's class does (`Printer::toStreamCmdSuccess`, overridden by
  `Smt2Printer` and `AstPrinter`; [src/printer/printer.rs](../src/printer/printer.rs)).
  An override that calls the version it overrides calls a function that
  holds that version's body (`Printer_toStream_model`; among the conventions
  decided by an agent).
- Overloads of a virtual method, and of a method of an implementing class,
  are told apart by a suffix that says what the overload takes, the first
  declared keeping the bare name: `toStream(out, n)`, `toStream_lbind(out,
  n, lbind, lbindTop)`, `toStream_kind(out, k)`; `toStreamCmdDeclareType(out,
  id, arity)` and `toStreamCmdDeclareType_type(out, type)`;
  `toStreamCmdDeclareFunction_var` and `toStreamCmdDefineFunction_lambda`;
  `Smt2Printer::toStream_depth_dag` and `toStream_lbind_depth`.
- A static member function of a class that is a trait is a function of the
  trait object: `Printer::getPrinter(out)` is `<dyn Printer>::getPrinter(out)`,
  in an `impl dyn Printer`. Its static members are thread-locals.
- `std::endl` is the unit struct `endl`, whose `StreamOut` writes a newline
  and flushes the stream (`stream!(out, "success", endl)`).
- A `std::map` member is a `BTreeMap`, which drops its entries in key order
  where libc++ frees a tree's nodes in post-order. Where this could free
  nodes in another order, the map dies with its NodeManager (the
  `BoundVarManager`'s cache), when ids no longer matter, or holds nodes that
  others keep (a `LetBinding`'s, which holds subterms of the term printed);
  elsewhere the order is to be written out as "Order of destruction" says.
  [src/base/std_map.rs](../src/base/std_map.rs) does so: its `map` keeps
  libc++'s red-black tree and destroys it in post-order. BV normalization's
  coefficient maps (`AddCombineLikeTerms`, `SolveEq`) use it, since
  `--bv-rules` crossed the 5000th zombie while one was dropped (seed
  20261213). Other maps of nodes have not been audited.
  A source map with a custom comparator wraps its key to supply that `Ord`
  (`addition::SumKey` uses `LeafNodeComparator`, leaving Node's id order
  unchanged). A printable map alias is a newtype around the map (`Sum`):
  Rust rejects a `StreamOut` impl on BTreeMap alongside the blanket Display
  implementation, since the standard library could later implement Display
  for BTreeMap. Deref/DerefMut expose its existing map operations. Sum's
  temporary-key destruction is checked by the cancellation/clearing stress
  above, including reconstruction of reclaimed keys.
- An `if` whose body is only another `if` without `else`
  (`if (check) { if (!c) { ... } }`) is one `if` on both conditions
  (`if check && !c { ... }`), and `if (a && errOut)` (or an `if (errOut)`
  alone inside `if (a)`) is `if a && let Some(errOut) = errOut { ... }`, as
  Clippy's `collapsible_if` requires; the order of evaluation is the same.
  Where a comment stands between the two, Clippy accepts them nested, and
  they stay as cvc5 writes them. The alternative is to allow the lint in the
  workspace and keep cvc5's nesting everywhere.
- A statement after a `throw` (`throw ...; return TypeNode::null();`) is
  left out: `throw!` does not return, and Rust warns of unreachable code.
- An object that cvc5 owns through a `std::unique_ptr` and lends as a
  `const` reference, or shares through `std::shared_ptr`s, is shared as an
  `Rc`. The NodeManager owns its datatypes as `Rc<DType>`s, and the
  functions that return `const DType&` (`TypeNode::getDType`,
  `NodeManager::getDTypeFor`, `DType::datatypeOf`) return a clone of the
  `Rc`; a DType's constructors and a constructor's selectors are
  `Rc<DTypeConstructor>`s and `Rc<DTypeSelector>`s, shared between copies as
  in cvc5 ([src/expr/dtype.rs](../src/expr/dtype.rs)). An `operator[]` that
  lends such an object is the method `index`, which returns its `Rc`. A copy
  that cvc5 makes of such an object only to read it (`DType dt =
  t.getDType();`) is the `Rc` instead; the copy only counts references to
  nodes that the original keeps, so no node is made or freed differently.
- What cvc5 changes in an object it reaches only through a `const` reference
  or a shared pointer (with `const_cast`, or in a `mutable` member, such as
  `DType::resolve` and the DType's caches) is in a `Cell` or a `RefCell`,
  and the methods that change it take `&self`.
  This also covers self-aliasing bulk mutations: Subs's public parallel
  vectors are RefCells, and methods borrow them only for each read or write.
  In particular, applyToRange/rapplyToRange on the same object observe prior
  replacements during the loop; taking a snapshot would change cvc5's result.
  No borrow is held when a replaced node is destroyed.
- A class's `friend`s reach its private members, which are `pub(crate)`.
- A member keeps its type, however deeply its containers nest (`std::map<
  TypeNode, std::map<TypeNode, std::map<unsigned, Node>>>` is a `RefCell` of
  nested `BTreeMap`s, `DType::d_sharedSel`), with no type alias that cvc5
  does not have; Clippy's `type_complexity` is allowed in the workspace.
- A `std::vector` that grows copies its elements when their class has no
  move constructor (`TypeEnumerator`); a Rust `Vec` moves them. The copy
  holds the nodes its original holds, and destroying the original frees none
  of them, so no node is made or freed differently. The one copy that
  differed from its original, `SetEnumerator`'s, is a bug that eikon does
  not copy (above, "What must match").
- A pointer to an object that the callee keeps but does not own
  (`TypeEnumeratorProperties* tep`, which the model builder owns and every
  enumerator it is given keeps) is an `Rc`: the parameter is an
  `Option<&Rc<T>>`, `None` for null, and the member an `Option<Rc<T>>`. What
  the owner changes after lending it is in a `Cell` or a `RefCell`
  (`d_fixed_usort_card`, `d_fixed_card`). It holds no nodes, so keeping it
  alive longer changes nothing; the solver's components, which point at one
  another, keep a `Weak` instead (below, "Mutual references").
- A `NodeManager*` that an object keeps (`d_nm`) is an `Rc<NodeManager>`,
  taken from `nm.this()` or `type.getNodeManager()`; one that is only passed
  on is a `&NodeManager`.
- An expression in a kinds file that calls a function with a default
  argument (`TypeEnumerator(typeNode)`, a bit-vector's ground term) has the
  argument filled in as `None` by the generator, from the table
  `_PARAMETERS` in [src/expr/rust_expr.py](../src/expr/rust_expr.py), which
  gives the function's number of parameters.
- A function-local `static` object that cvc5 returns by reference (the
  `static thread_local Random s_current` of `Random::getRandom()`) is a
  `thread_local!` `Rc`, which the function returns a clone of, since Rust
  lends a thread-local only to a closure. What its methods change is in a
  `Cell` or a `RefCell`, borrowed only while the method runs, and they take
  `&self`, so code that holds the object and calls code that uses it again
  works as in cvc5 ([src/util/random.rs](../src/util/random.rs)).
- `operator()` of a class that is not a hash function (`Random`, the
  distributions) is the method `call`.
- The parts of the C++ standard library whose results decide cvc5's
  choices (`<random>`'s engine and distributions, `std::shuffle`) keep
  their C++ names in [src/base/std_random.rs](../src/base/std_random.rs)
  and compute what libc++ computes, as stdexcept.rs keeps the exceptions.
- A nested class or enumeration sits beside its outer class, under its own
  name (`Context::ScopedPush` is `context::ScopedPush`, `Result::Status` is
  `result::Status`).
- A destructor that must run while others still hold the object (`~Scope`,
  which the scope's objects outlive) is a method `delete`, called where cvc5
  deletes the object.
- An override that calls the version of a concrete class it derives from
  (`CDQueue::save` calling `CDList::save`) holds that class's struct as
  `base`, and calls its implementation (`self.base.save()`). A method of the
  derived class that the base's code would call virtually is called on the
  derived object (`CDQueue::push` calls its own `makeCurrent`, so that the
  queue's `save` runs).
- An override that calls the version of the trait's own class
  (`this->Printer::toStream(out, m)`, in `Smt2Printer` and `AstPrinter`)
  calls a generic function that holds that version's body, named for the
  class and the method (`Printer_toStream_model<P: Printer + ?Sized>(this:
  &P, out, m)`, after the trait in
  [src/printer/printer.rs](../src/printer/printer.rs)); the provided method
  calls it too. A trait object cannot call a provided method that its
  implementation overrides, and the function is generic over `?Sized` so
  that the provided method, whose `Self` may be unsized, can pass `self`.
  Only versions that some override calls get one.
- A class between a trait's class and the classes derived from it, whose
  methods call virtual methods that those classes override, is itself a
  trait over the first, with its members in `<Class>_data` and an accessor
  of that name, so that its methods, provided methods, reach the overrides
  (`DecisionStrategyFmf` over `DecisionStrategy`, in
  [src/theory/decision_strategy.rs](../src/theory/decision_strategy.rs);
  `InferenceManagerBuffered` over `TheoryInferenceManager`, whose
  `addPendingLemma` calls `hasCachedLemma`, which arithmetic's manager
  overrides, in
  [src/theory/inference_manager_buffered.rs](../src/theory/inference_manager_buffered.rs)).
  Its overrides of the first trait's methods are functions named for the
  class and the method (`InferenceManagerBuffered_notifyInConflict`), which
  the classes derived from it call in theirs.
- An accessor that returns a `const` reference into a `RefCell`
  (`CDO::get`, `CDList::operator[]`) returns a `Ref`; an iterator over such
  a container yields `Ref`s, or the `Rc` of each element where elements are
  shared (`CDHashMap`). `end()` is not ported, as for a node's `begin()`,
  and `find` returns an `Option` where cvc5 returns `end()`.
- A container's `Allocator` template parameter is dropped, and its
  `HashFcn` is the key's `Hash`.
- A helper object that cvc5 gives a pointer back to the object that owns it,
  where the owner needs it only to call it (`Options::d_handler`, an
  `OptionsHandler` holding `Options*`), is not kept: the owner's accessor
  makes one that borrows the owner mutably while it is used
  (`opts.handler().setVerbosity(name, value)`), and its methods take
  `&mut self`, `const` ones included, as they write through the borrow
  ([src/options/options_handler.rs](../src/options/options_handler.rs)).
  (Decided with the options setter, 2026-12-09.)
- A function template that cvc5 specializes for each type it handles
  (`handlers::handleOption<T>`, whose primary template fails to compile) is
  a generic function over a trait, named for its role (`HandleOption`), with
  an `impl` for each specialization; a type without one does not compile,
  as in cvc5. What a template reads of `std::numeric_limits<T>` is a trait
  of the same name with associated constants.
- A `std::variant` is an enum whose variants are named for the alternatives'
  types, with a suffix for a template argument (`NumberInfo<int64_t>` is
  `NumberInfo_i64`); the enum is named for what it holds when cvc5 gives it
  no name (`OptionInfo::valueInfo` is a `ValueInfoVariant`).
- A tagged union is an enum carrying the active payload, with the tag's
  names as variants (`EvalResult::RATIONAL(Rational)`). Its explicit copy
  constructor, assignment and destructor become `Clone`, moves and drop;
  reading its fields uses accessors named for them (`d_rat()`), since safe
  Rust cannot read an inactive union member.
- The `Rewriter` is shared: `Rewriter::new` returns an `Rc<Rewriter>`. It
  holds the theory rewriters registered with it as `Rc<dyn TheoryRewriter>`,
  or an index into `d_nullTr` for a no-op rewriter that it owns. Whatever
  holds a pointer back to the rewriter (`Evaluator`, `ArithEntail`,
  `StringsEntail`, `SkolemCache`, `TheoryArraysRewriter`) holds a
  `Weak<Rewriter>`, takes an `Option<&Rewriter>` when made, and upgrades it
  to call it. `ArithEntail` and
  `StringsEntail`, which the string rewriter and the solvers of the theory
  share by reference in cvc5, are `Rc`s. The evaluator shared by the environment
  and `DatatypesRewriter` is an `Rc` too; its optional link to the rewriter
  remains weak. The reason is a cycle that no
  lifetime can express: the rewriter holds the string rewriter, which holds
  the entailment utilities, which call the rewriter. It replaces an earlier
  rule, by which a theory rewriter was a reference with its caller's
  lifetime. A `Weak` whose rewriter is gone is a bug, and panics.
- **Proof DAGs.** A `Pf` is an `Rc<ProofNode>`. The rule and checked flag
  use `Cell`, and the step's children and arguments use `RefCell`; the
  conclusion is immutable after construction by `ProofNodeManager`.
  `getChildren` and `getArguments` return owned snapshots, so a shared step
  can be replaced while a caller inspects its old contents or invokes a
  checker callback. `ProofNode::clone(&pf)` performs a deep copy preserving
  DAG sharing; `Rc::clone` shares the existing node. Raw proof-node pointers
  are identity keys for caches only, never dereferenced. In
  `ProofNodeToSExpr` the pointer cache lives for one traversal. The
  argument cache uses the format and the node together, since one numeral
  can stand for different identifiers in different positions. The checker owns
  registered callbacks through `Rc`; its manager owns the checker and holds
  a weak reference to the rewriter. This follows the shared rewriter and
  mutable-state conventions above. These internal checkers do not replace
  pathos's required acceptance of every emitted `unsat`.
- **Proof assembly.** `CDProof` stores `Option<Pf>` in the existing
  `CDHashMap`, since a default/null shared pointer is `None`. Proof database
  constructors take the `ProofNodeManager` directly. `CDProof` holds it
  weakly so the solver owns the manager even when `Env` keeps proof-producing
  top-level substitutions. The dummy context remains owned by `CDProof`, and
  the map also keeps its context alive under the existing context convention.
  `ProofGenerator` is a
  trait with shared (`&self`) methods, since the concrete generators already
  use context-dependent maps and interior-mutability helpers. Step-buffer
  getters return snapshots as proof-node getters do. Calls importing another
  generator do not keep a borrow across its callback.
- **Lazy proof generators.** Nonowning generator links in `LazyCDProof` and
  `LazyCDProofChain` use `Weak<dyn ProofGenerator>`, following the rewriter's
  callback convention: owners must retain their generators, and an expired
  link is a bug and panics. Inheritance of `CDProof` is composition with
  `Deref`, as with other ported base classes. A `CDProof*` that may point at
  any derived proof (`OptimizedClausesManager::d_parentProof`, a
  `LazyCDProofChain` or a `LazyCDProof`) is a `Weak<dyn Deref<Target =
  CDProof>>`, and the owner holds the derived proof in an `Rc`. The
  persistent visited-node set
  is a context-dependent map from identity pointers to weak proof references.
  A weak reference reserves the allocation's identity without retaining the
  proof's children or terms, preventing address reuse from confusing the
  cache. Closure checks snapshot their enabling option values before calling
  a generator. Derived maps are cleared before dropping the base database,
  matching cvc5's destruction order.
  A `CDProof*` that a method is lent and passes on as a generator (the
  cases are the term conversion of a fixed-point rule in
  `RewriteDbProofCons::ensureProofInternal`, and the term conversions that
  expand `SUBS` in `smt::ProofPostprocessCallback::expandMacros`) cannot be
  the `Weak` link, since the method does not own it: the method copies the
  proofs that the generator will be asked for into a local `Rc<CDProof>`
  without automatic symmetry, which it keeps until the conversion is done,
  and passes that. The copy is made after the method's last step into the
  lent proof and before the conversion. The proof nodes are the same; a step
  that cvc5's generator would find added to the lent proof after the copy
  cannot arise, since the conversion asks for the steps at once (decided by
  an assistant, 2026-12-14;
  [src/rewriter/rewrite_db_proof_cons.rs](../src/rewriter/rewrite_db_proof_cons.rs),
  [src/smt/proof_post_processor.rs](../src/smt/proof_post_processor.rs)).
- **Proof updaters and their callbacks.** A `ProofNodeUpdater` or
  `ProofNodeConverter` borrows its callback mutably for as long as it lives
  (`&mut dyn ProofNodeUpdaterCallback`), as the callbacks change their own
  state. A cvc5 class that owns both a callback and an updater referring to
  it (`prop::ProofPostprocess`, `smt::ProofPostprocess`) would refer to
  itself, which Rust does not allow: the class keeps what cvc5 gives the
  updater (whether it merges subproofs, its free assumptions) and makes the
  updater each time it runs it, which is the same updater, since cvc5's
  keeps nothing else from one run to the next (decided by an assistant,
  2026-12-14; [src/smt/proof_post_processor.rs](../src/smt/proof_post_processor.rs),
  [src/prop/proof_post_processor.rs](../src/prop/proof_post_processor.rs)).
- **The proof manager and the environment.** cvc5's `PfManager` makes its
  proof postprocessor in its constructor, before `Env::finishInit` is given
  the manager; eikon's generators take the proof node manager when they
  are made ("Proof assembly", above), which the environment has only after
  `finishInit`. So `PfManager` makes the postprocessor on its first use,
  with what cvc5's constructor gives it, and makes its finalizer when
  `checkFinalProof` runs it (above). `Env::finishInit` takes the proof
  manager, as cvc5's does; `Env::finishInit_pnm` takes a proof node manager
  alone, for the unit tests and the comparison driver, which make their own
  as cvc5's drivers do by setting `d_proofNodeManager` as friends (decided
  by an assistant, 2026-12-14; [src/smt/proof_manager.rs](../src/smt/proof_manager.rs),
  [src/smt/env.rs](../src/smt/env.rs)). Statistics are registered in a
  different order, which is not compared.
- **Trust nodes and eager generators.** `TrustNode` copies its formula and a
  weak generator link, following the lazy-generator convention. Its factories
  retain cvc5's assertion-only availability checks. Eager methods that return
  a trust node pointing back to the generator take `self: &Rc<Self>`, so they
  can create that weak link without an ownership cycle. The constructor still
  returns `Self`, as for the other proof generators; callers share it with
  `Rc`. A propagation obligation proves `exp => lit`, and its `getNode` returns
  the explanation `exp`, matching the theory interface.
  As an eager generator takes the proof node manager, a class that cvc5
  gives one whatever the options, and uses it only when proofs are enabled
  (the linear arithmetic solver's `TheoryArithPrivate`,
  `ArithCongruenceManager` and `ConstraintDatabase`), has an
  `Option<Rc<EagerProofGenerator>>`, made when there is a proof node
  manager (decided by an assistant, 2026-12-15;
  [src/theory/arith/linear/congruence_manager.rs](../src/theory/arith/linear/congruence_manager.rs)).
  The same holds of the other generators that take the proof node manager:
  the bit-vector bit-blaster's term conversion and bit-blast proof
  generators (`BBProof`), and the eager generator of
  `BVSolverBitblastInternal`
  ([src/theory/bv/bitblast/proof_bitblaster.rs](../src/theory/bv/bitblast/proof_bitblaster.rs)).
- **Statistics.** A statistic's data is shared by the registry and its
  proxies (`Rc`), where cvc5's proxies point into the registry. What a
  `ReferenceStat` or a `SizeStat` refers to is shared by it and its owner, as
  an `Rc<Cell<T>>` for a number. Proxies without a destructor in cvc5 are
  `Clone`, so that a class keeps a copy where cvc5's keeps a pointer to a
  member of another (the string rewriter's `HistogramStat<Rewrite>`). The
  operators are methods: `<<` and `+=` are `add`, `++` is `inc`, and `=` is
  `set`.
- **Options and the resource manager.** `Options` that an owner may change
  while others read them (`Env`'s) are an `Rc<RefCell<Options>>`, borrowed
  only to read or set a value. The `ResourceManager` is shared, and what it
  points to without owning it, its listeners and its parent, are `Weak`s: one
  that is gone is not notified, or asks for nothing. cvc5 would use a
  dangling pointer there.
- **Solver environment.** The solver owns `Env` and `EnvObj` holds a weak
  reference to it. Callers borrow the options briefly through the shared
  options handle. `getLogicInfo` returns the shared logic for the current
  initialization, and `setLogicInfo` replaces that value. The proof node
  manager has a weak link from `Env`, since the solver's proof manager owns
  it. Boolean term skolems use the user context, so SAT backtracking leaves
  them registered and user backtracking restores their prior registration.
- **Equality engine.** Vector indices name nodes, use-list entries and
  explanation edges. Optional indices represent empty links. Context
  counters restore first, then the pop callback rewinds the vectors and
  lookup tables. One context-dependent entry stores the premises and tags
  shared by both directions of a disequality. Immutable `Rc` trigger sets
  replace the packed allocator. The update log restores earlier sets and
  callback preparation keeps the sets it needs alive. Notification
  back-references are weak.
  The engine finishes the relevant graph update and releases its mutable
  borrow before each callback, so a constant-conflict handler can explain
  the conflict immediately. Its master engine is also a weak reference.
  Class iterators return owned nodes and borrow the live class lists on each
  advance. Equality proofs share immutable subproofs through `Rc`, and the
  directed explanation cache records completed subproofs for reuse.
- **MiniSat clause storage.** `CRef` keeps the reference allocator's logical
  word offset. `ClauseAllocator` uses those offsets as keys to owned clauses
  with typed fields. It counts words as cvc5's `Solver` and `SimpSolver` do,
  so the extra field and one-literal clause of the SimpSolver count too.
  Deleted clauses stay available to occurrence-list cleanup until
  relocation.
  `SimpSolver` holds its `Solver` as `base` and dereferences to it, as for
  other base classes. cvc5's `garbageCollect` is virtual and SimpSolver's
  override also relocates its occurrence lists, subsumption queue and
  one-literal clause. The solver cannot reach the SimpSolver that holds it,
  so a method of the derived class that the base's code would call
  virtually is called on the derived object (the rule of `CDQueue::push`,
  under "Conventions"): where `simplify` and `reduceDB` would collect,
  search returns `SearchStep::GarbageCollect`, as it returns at a theory
  callback, and continues after the collection on the next call. Outside
  search, `simplify` tells its caller to collect; it collects before it
  rebuilds the order heap in cvc5 and after it here, which changes nothing,
  since neither reads what the other changes. Heap comparisons and occurrence deletion tests
  are passed to the operations that need them so they can borrow the
  solver's current state. A user pop removes the variables it retires from
  the decision heap and drops their scores, where cvc5 keeps them in the
  heap and its comparisons read their scores past the end of `activity`
  ("What must match"; cvc5-changes.md, "A user pop leaves retired
  variables in MiniSat's decision heap").
  The solver owns the assignment vector and the adapter reads it through
  a weak reference. With a theory proxy, search returns to the adapter at
  each callback that can reach back into the SAT solver (a decision request,
  a theory check, the backtrack and restart notifications), and the next
  call continues with what follows the callback in cvc5, inside
  `updateLemmas` and between conflict analysis and learning too. So
  callbacks allocate SAT literals and submit lemmas between solver borrows,
  in cvc5's order. The callbacks that collect theory propagations, explain
  one, or ask the decision engine whether it is done only read SAT
  assignments, and run inside the borrow. As in cvc5, the trail stays where a search ended
  until `resetTrail`. The standalone Boolean backend, which has no
  counterpart in cvc5, returns to the root level after each search and
  honors a request to stop once its active clauses are satisfied, including
  clauses added directly through its SAT interface.
  MiniSat's `SatProofManager` keeps no pointer (`d_solver`) to the solver
  that owns it: the solver lends itself, as `&mut Solver`, to each method
  that reads it, and such a method takes the `CRef` of a clause where cvc5
  takes the clause, since explaining a literal can allocate clauses. The
  solver holds the manager in an `Rc`, because `PropPfManager` points at it.
- **Logic names and comparison.** `LogicInfo` keeps the cached spelling in a
  `RefCell`, because cvc5 computes it through a const getter. Logic inclusion
  implements `PartialOrd`, with incomparable logics yielding `None`.
  `MethodId` keeps cvc5's encoding and declines unknown integer values at
  decoding, as the other proof identifiers do.
- Rewriter cache tags use const generic integers for `TheoryId`'s payload, since a
  user-defined type cannot be a const generic on stable Rust. Their lazy
  attribute ids are indexed by `(pre, theoryId)`: a static in a generic impl
  is shared by all instantiations in Rust.
- `std::stoll`, `std::stoull` and `std::to_string`, whose results decide
  which option values cvc5 accepts, keep their C++ names in
  [src/base/std_string.rs](../src/base/std_string.rs), as `strtoll` and
  `printf`'s `%f` compute them, and throw what libc++ throws.
- A graph whose nodes point to one another, with cycles, and which one
  vector owns, is that vector, and a pointer to a node is its index in it.
  A method that follows pointers takes the vector, and the node as an index
  instead of `this`
  (`NfaState` in [src/theory/strings/regexp_eval.rs](../src/theory/strings/regexp_eval.rs)).
  `Rc` would leak the cycles, and `Weak` would need a check at each step for
  what the vector already guarantees.
- A class with virtual methods whose own objects cvc5 makes, not only those
  of classes derived from it (`OutputChannel`, one per theory, made by the
  theory engine; `TheoryState`; `TheoryInferenceManager`), has its
  `<Class>_data` implement the trait, with cvc5's methods and an accessor
  that returns itself; a derived class still holds it as `base` (decided by
  an assistant, 2026-12-14;
  [src/theory/output_channel.rs](../src/theory/output_channel.rs)).
- A class whose port is partial while code already ported keeps pointers to
  it is a trait of its name with the methods that code calls, reached as
  `dyn <Class>`. A friend's read or write of one of its private members is
  a method named for the member. When the class is ported, the trait
  becomes the struct, and the tests that implement the trait with a mock are
  rewritten with dummy theories, as cvc5's test_smt.h does (decided by
  an assistant, 2026-12-14). `TheoryEngine` was such a trait until its port; its
  friends now reach its members, which are `pub(crate)`, as any friend
  does. The prop tests run the real engine, with dummy theories in the
  slots of the Booleans and UF that record what they are told, a
  `TheoryEngineModule` that records the facts, checks, presolves and
  postsolves, and a decision strategy that asks for what a test scripts
  ([test/unit/prop/theory_proxy.rs](../test/unit/prop/theory_proxy.rs)).
- A class template specialised for each value of an enum
  (`TheoryTraits<THEORY_UF>`, which mktheorytraits.py generates) is a unit
  struct with the value's integer as a const generic,
  `TheoryTraits<const THEORY_ID: u32>`, and each specialisation an inherent
  `impl TheoryTraits<{ THEORY_UF.0 }>`, whose `static const bool` members
  are associated constants. Its `typedef`s stay as comments: an inherent
  impl cannot have an associated type on stable Rust, and nothing reads
  them. A macro that is defined anew before each expansion of another macro
  that uses it (`CVC5_FOR_EACH_THEORY_STATEMENT` in `CVC5_FOR_EACH_THEORY`)
  is a local `macro_rules!` of its name, and the outer macro takes it by
  name, `CVC5_FOR_EACH_THEORY!(CVC5_FOR_EACH_THEORY_STATEMENT)`: a
  `macro_rules!` that another macro expands is resolved where it is
  written, not where it is expanded. `addTheory`'s template parameter, the
  class it makes, is bound by a role trait, `TheoryClass`, with the
  constructor that cvc5 calls. `CVC5_FOR_EACH_THEORY` lists all the theories
  in scope, and `TheoryConstructor` provides their generated constructors
  (decided by an assistant, 2026-12-14;
  [src/theory/theory_traits_template.rs](../src/theory/theory_traits_template.rs),
  [src/theory/theory_engine.rs](../src/theory/theory_engine.rs)).
- A member that cvc5 initialises from the object under construction
  (`TheoryInferenceManager::d_out(t.getOutputChannel())`, where `t` is the
  theory that is making it) is read through that object when it is used
  (`d_out()`): the `Weak` from `Rc::new_cyclic` cannot be followed until the
  constructor returns. The value is the same, as the theory never changes
  its output channel (decided by an assistant, 2026-12-14;
  [src/theory/theory_inference_manager.rs](../src/theory/theory_inference_manager.rs)).
- **SetDefaults changes a copy of the options.** cvc5's
  `SolverEngine::finishInit` passes `SetDefaults::setDefaults` the
  environment's own options, which SetDefaults also reads through the
  environment while it changes them (`options().base.safeMode`, the output
  tags, the verbosity). In eikon the environment's options are in a
  `RefCell`, which cannot be borrowed for writing and reading at once. So
  the caller copies them (`Options::copyValues`), SetDefaults changes the
  copy, and the caller copies it back. What SetDefaults reads through the
  environment it never changes, so it reads the same values as cvc5's
  (decided by an assistant, 2026-12-14;
  [src/smt/set_defaults.rs](../src/smt/set_defaults.rs)).
- **A subsolver's setup info holds copies.** cvc5's `SubsolverSetupInfo`
  holds references to the options and the logic it is given, often the
  environment's, which eikon keeps in a `RefCell` and an `Rc`. A reference
  would keep the environment's options borrowed for as long as the info
  lives. Every user in cvc5 makes the info as a local just before it starts
  the subsolver, so eikon's info holds copies of the options and the logic,
  taken when it is made, which are the values cvc5's subsolver reads; the
  parent's resource manager is a `Weak` (decided by an assistant, 2026-12-14;
  [src/theory/smt_engine_subsolver.rs](../src/theory/smt_engine_subsolver.rs)).
- **The parser's objects** (decided by an assistant, 2026-12-14;
  [include/cvc5/cvc5_parser.rs](../include/cvc5/cvc5_parser.rs),
  [src/parser/parser.rs](../src/parser/parser.rs),
  [src/parser/smt2/smt2_parser.rs](../src/parser/smt2/smt2_parser.rs)).
  An `InputParser<'a>` borrows its solver for `'a`, as does the parser it
  makes, an `Rc<dyn Parser<'a> + 'a>`, and every part of that parser. The
  symbol manager is shared: the API's `SymbolManager` is a `Clone` handle
  to an `Rc<SymManager>`, so cvc5's pair `d_allocSm`/`d_sm` (the manager an
  `InputParser` makes when given none, and the one it uses) is one member.
  The parser and its state hold `Weak`s to it. `Lexer`, `Parser` and
  `ParserState` are traits with their data in `<Class>_data` (above). The
  smt2 parser is made with `Rc::new_cyclic`: it owns its lexer, state and
  term parser in `Rc`s, and the term and command parsers reach them, and
  the state reaches the parser (its callback), through `Weak`s. A grammar
  that cvc5 passes as a `Grammar*` the parser keeps alive in a list for is
  passed by value (`Option<Grammar>`, `None` for null), as its copies share
  it. A parse error is a panic (`parseError(..) -> !`), so the code after
  it in cvc5, which never runs, is not ported.
- **The API's objects** (decided by an assistant, 2026-12-14;
  [include/cvc5/cvc5.rs](../include/cvc5/cvc5.rs),
  [src/api/cpp/cvc5.rs](../src/api/cpp/cvc5.rs),
  [src/api/cpp/cvc5_checks.rs](../src/api/cpp/cvc5_checks.rs)).
  - What an API object wraps through a `std::shared_ptr` (a sort's
    `TypeNode`, a term's or operator's `Node`, a datatype's `DType`, a
    grammar, a proof node) it holds in an `Rc`, or an `Option<Rc<_>>` where
    the object may be null; a `NodeManagerSharedPtr` is an
    `Option<Rc<NodeManager>>`, `None` for null. A copy shares, and the
    wrapped node lives exactly as long as in cvc5, so ids stay the same.
    Comparisons of shared pointers are `Rc::ptr_eq`. A grammar, which its
    methods change through the shared pointer, is in a `RefCell`.
  - `Solver`'s methods take `&self`, as cvc5's are `const`; what
    `resetInternal` replaces (the engine, the random generator) and what
    `setInfo(":filename")` writes (the original options) are in
    `RefCell`s. A call into the engine first clones its `Rc` (`slv()`), so
    no borrow is held across it. The terminator is an `Rc<dyn Terminator>`
    that the solver shares, where cvc5 keeps the caller's pointer.
  - The check macros take the message's items as arguments where cvc5
    streams them (`CVC5_API_CHECK!(cond, "a", b)`); a macro that reads a
    member of the object takes `self` first; `CVC5_API_TRY_CATCH!({ body })`
    replaces the pair `CVC5_API_TRY_CATCH_BEGIN`/`END` around a body.
  - A nested class sits beside its class; where two classes nest one of the
    same name, it takes its class's name as a prefix
    (`Term_const_iterator`, `Datatype_const_iterator`,
    `Statistics_iterator`). An iterator's `operator==` is `PartialEq` (an
    inherent `eq` would lose to `Iterator::eq`), and each iterator is also a
    Rust `Iterator`. `Statistics_iterator`'s position is an index in the
    map's order.
  - The members that friends read are `pub(crate)`. The parser's commands
    and the driver's command executor, friends of `Solver`, `Term`, `Sort`
    and `Grammar` in cvc5, are in other packages (above, "Where a cvc5 file
    is in eikon"), which `pub(crate)` does not reach: what they read is
    `pub`, hidden from the documentation (`#[doc(hidden)]`), with a comment
    that names the friend (`Solver::slv`, `Term::getNode`,
    `Sort::getTypeNode`, `Grammar::resolve` and the others the parser's
    `Cmd` reads).

**Mutual references** (decided by an agent with the maintainer's leave,
2026-12-12; [src/base/pointer.rs](../src/base/pointer.rs)). The solver's
components point at one another. The theory engine owns the theories and
their output channels, and each theory points back to the engine through
its output channel and its valuation. A theory owns its state and its
inference manager, which point back to it and to each other. The equality
engine, which the engine's equality-engine manager owns, calls the theory
back through the theory's notification object. The prop engine and the
theory engine point at each other. No lifetime can express these cycles.
One rule covers them all, the one that the rewriter, the proof generators
and the equality engine already follow (above):

- Ownership is cvc5's. An object that something else points to lives in an
  `Rc`, held by its owner: the class that has it as a member or in a
  `unique_ptr`, or that deletes it (`TheoryEngine::d_theoryTable`). An
  object that nothing else points to stays a plain member.
- A pointer or reference member that does not own its object is a `Weak`
  (`Weak<dyn Theory>` where the class is a trait), and `get()` follows it.
  `get()` panics if the object is gone, where cvc5 would read freed memory.
  A parameter that the callee keeps that way is a `&Rc<T>`.
  - A pointer that may be null is an `Option<Weak<T>>`.
  - One that cvc5 assigns after construction (`setEqualityEngine`,
    `finishInit`) is in a `RefCell`.
  - A member that points to the object under construction (`d_im(env,
    *this, d_state)`), or a class that passes `this` on (`Valuation(this)`),
    gets a `Weak` to it from `Rc::new_cyclic`. Such a constructor returns
    `Rc<Self>`, and the class gives itself out with `this()`, as the
    `NodeManager` and the `Context` do.
  - A member that points to a member of the same owner made after it
    (TheoryStrings's `d_im(env, ..., d_extTheory, ...)`, while
    `d_extTheory(env, d_extTheoryCb, d_im)` points back) is made inside
    the later member's `Rc::new_cyclic`: the later member's constructor
    takes a function that makes the earlier one from the `Weak` to it
    (`ExtTheory::new_with`), and the owner keeps both `Rc`s. The order of
    construction stays cvc5's (decided by an assistant, 2026-12-16, to confirm;
    [src/theory/ext_theory.rs](../src/theory/ext_theory.rs)).
  - A base class's pointer to a member of its derived class
    (`Theory::d_theoryState = &d_state`) is a `Weak` to that member, which
    the derived class holds in an `Rc`.
- Their methods take `&self`. What they change is in `Cell`s, `RefCell`s and
  context-dependent objects. A borrow lasts for one read or one write, never
  across a call to another object, so a call that comes back finds the
  object as cvc5's does. Two such calls happen by default:
  - With `--preregister-mode=eager`, a lemma that a theory sends from
    `check` is clausified at once, and its new atoms are preregistered with
    the theories, the sender included, before `check` returns
    ([cnf_stream.cpp:222](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/cnf_stream.cpp#L222),
    [theory_preregistrar.cpp:75-85](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/prop/theory_preregistrar.cpp#L75-L85),
    [theory_engine.cpp:298-330](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/theory_engine.cpp#L298-L330)).
  - The conflict handler of an equality engine asks it to explain a merge
    that it has not finished
    ([equality_engine.cpp:2259-2276](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/uf/equality_engine.cpp#L2259-L2276),
    [ee_manager_central.cpp:309-325](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/theory/ee_manager_central.cpp#L309-L325)).
  A loop whose body calls out reads its container by index and reads the
  length again at each step, as cvc5's index loops do. Where cvc5 iterates
  with iterators across such a call, a change to the container would be
  undefined behaviour. That place goes into cvc5-changes.md.
- An iterator that an object keeps into another object's map (a
  constraint's `d_variablePosition`, into its variable's `std::map` of
  values) is not kept: its key is, and is looked up where cvc5 follows the
  iterator. A loop over such a map steps from key to key, looking the next
  one up at each step, as a `std::map` iterator, which insertions do not
  invalidate, steps (decided by an assistant, 2026-12-15, to confirm;
  [src/theory/arith/linear/constraint.rs](../src/theory/arith/linear/constraint.rs)).
- A context-dependent list's cleanup that calls the list's owner (the
  partial model's `LowerBoundCleanUp`, which restores a bound) does nothing
  when the owner is gone. cvc5 runs the cleanups when the list is
  destroyed, inside its owner's destructor, where they restore state that
  is being destroyed; in eikon the owner's `Weak` no longer upgrades there
  (decided by an assistant, 2026-12-15, to confirm;
  [src/theory/arith/linear/partial_model.rs](../src/theory/arith/linear/partial_model.rs)).
- A pointer that a method returns into a map its object owns, valid until
  the object next changes the map (`TermDb::getTermArgTrie`, a
  `TNodeTrie*` into the tries it rebuilds each round), is a handle: the
  map's values are `Rc`s, and the handle (`TNodeTrieRef`) holds the value
  and, for a pointer to a child, the child's key, and dereferences to it.
  A trie is complete when it is lent: it is built before it is put in the
  map (decided by an assistant, 2026-12-15, to confirm;
  [src/theory/quantifiers/term_database.rs](../src/theory/quantifiers/term_database.rs)).
- A pair of iterators into the state of an object that the caller reaches
  only for the length of a call (`Valuation::factsBegin` and `factsEnd`, into
  a theory's queue of facts, through the theory engine) is one method that
  copies the range (`Valuation::facts`, decided by an assistant, 2026-12-15, to
  confirm; [src/theory/valuation.rs](../src/theory/valuation.rs)). cvc5's
  callers read the range without changing the queue.

The reason: a `Weak` breaks each cycle where cvc5's pointer does not own, and
objects die where cvc5's do, which keeps node ids the same (above, "Order of
destruction"). `&self` with short borrows lets the calls back that cvc5
relies on happen; `&mut self`, or a borrow held across a call, would refuse
them, at compile time or with a panic. The cost is a reference-count update
for each pointer followed. cvc5 needs one change for this, which eikon makes:
`Theory::d_careGraph` stands for an argument, pointing to a local of its
caller only during `getCareGraph` (cvc5-changes.md, "A theory's care graph
points to a local of its caller").

**The driver's use of the operating system** (decided by an assistant,
2026-12-14; [src/main/](../src/main/)). cvc5's driver calls the C library
for five things, which eikon, calling no C, does otherwise:

- The command line: `getopt_long` is reimplemented in
  [src/main/getopt.rs](../src/main/getopt.rs), as the safe build's behaves
  on cvc5's option string (abbreviations of long options, `--name=value`
  and `--name value`, clusters of short options, `-` and `--`). The
  generated parser of the command line (main/options.cpp, from
  [src/main/options_template.rs](../src/main/options_template.rs)) calls it
  as cvc5's calls the C library's.
- The time limit (`--tlimit`): a thread that waits on a channel, cvc5's own
  variant for systems without `setitimer`, where cvc5 uses `setitimer` and
  `SIGALRM`. It prints cvc5's message and aborts as cvc5 does, without the
  statistics, which the thread cannot reach.
- Signal handlers: none. SIGINT, SIGTERM, SIGXCPU, SIGILL and SIGSEGV end
  eikon as they end any process, without cvc5's message and statistics; a
  CPU limit (`ulimit -t`) ends it by SIGXCPU where cvc5 aborts. An exception
  that no `catch` takes gets cvc5's message from `main`, which then aborts,
  as `std::set_terminate` makes cvc5 do.
- The stack: cvc5 raises the soft limit of its stack to the hard limit,
  which is often unlimited. eikon runs cvc5's `main` on a thread with a
  stack of 1 GiB, which is reserved and used only as it is needed.
- Whether standard input is a terminal (`isatty`): Rust's `IsTerminal`.

The reason: these need `unsafe` code or a dependency that binds C, which
eikon allows neither of, and the alternatives change nothing that an answer
depends on. The globals of main.h are not globals: `pExecutor` holds the
command executor, which borrows the solver that `main` owns, so it is a
local of `main` that `runCvc5` is lent; `progName` is a local of `runCvc5`
(its other reader is the SIGSEGV handler); `progPath` is never read.

**Iterators kept as members** (decided by an assistant, 2026-12-15;
[src/theory/uf/equality_engine_iterator.rs](../src/theory/uf/equality_engine_iterator.rs)).
cvc5 keeps some equality-engine iterators as members, which it advances
over several calls: a candidate generator for e-matching keeps one into a
class (`d_eqc_iter`) and its next candidate (`getNextCandidate`) moves it on.
An `EqClassIterator` or `EqClassesIterator` borrows its engine, which the
equality-engine manager owns, so it cannot be kept in an object that
outlives the borrow. The iterators are generic over how they hold the
engine: `new` borrows it, as before, for a loop, and `new_rc` holds it in an
`Rc` for a member, which keeps the iterator's position as cvc5's does. The
reason: a snapshot of the class at `reset` would read differently if the
class changed between two calls, and a lifetime on each generator would
spread to the trigger and its database, which keep them for the run.

**Not yet decided**, and code that depends on one waits:

- **A case of inheritance** that the rule above does not cover: a
  `dynamic_cast` to a derived class. (An override that calls the version of
  a class it derives from, concrete or the trait's own, is decided, among
  the conventions decided by an agent.)
- **Templates** in general. Two kinds are decided (above): a template whose
  code calls static members of its type arguments, and one that forwards a
  variadic pack to a constructor.
- **White tests' access to private members.** cvc5 compiles its white tests
  with `-fno-access-control`, so they call private members
  (`NodeManager::mkVar(const TypeNode&)`) and read private fields
  (`Node::s_null`, `NodeBuilder::d_nv`). Rust's tests see only `pub` items.
  The tests that need them wait (node_white, attribute_white's
  `attributes`).

## The rule for `unsat`

eikon answers `unsat` only when pathos's verified checker returns `correct`
on the CPC proof of that `unsat`, unless the user has turned proof checking
off (below). No other path produces an `unsat`. pathos's
theorem then says the proof's assumptions are unsatisfiable under logos's
semantics. What eikon must add is that those assumptions are its input, and
that is trusted, in the same way pathos's own front end is trusted: eikon's
parser and the step that turns the input into the proof's assumptions are
tested, not verified.

**Proofs are checked by default; `--no-check-proofs` turns them off**
(decided by the maintainer, 2026-12-14; the spelling by an assistant). By default
eikon runs as cvc5 does with `--check-proofs`: proofs are produced, at
`dsl-rewrite` granularity, and safe mode makes the check complete
(`check-proofs-complete`,
[set_defaults.cpp:183-191](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/set_defaults.cpp#L183-L191)),
so a trusted step fails it. The one difference is the final check of an
`unsat`: where cvc5's `SolverEngine::checkProof` checks the proof with its
own `PfManager::checkFinalProof`
([solver_engine.cpp:1721-1758](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/solver_engine.cpp#L1721-L1758)),
eikon asks pathos. With `--no-check-proofs` eikon runs as cvc5 does with
its defaults: it produces no proofs, does not call pathos, and answers
`unsat` unchecked, as cvc5 does. That mode exists to compare eikon with
cvc5 as cvc5 is usually run; it is the only other path to `unsat`, and only
the user takes it. `check-proofs` is cvc5's own option, of category
`common`, so turning it off does not use up the one regular option that
safe mode allows. eikon changes only its default: SetDefaults sets it when
the user has not, before safe mode's options are set (a comment there names
this section).

**eikon calls pathos's checker in-process, through its own adapter, not
through text** (decided by the maintainer, 2026-12-14). eikon adapts its
proof DAG to CPC terms, assumptions and commands and calls
`Store::check_proof`, the structured API that pathos's compiled checker has
now; pathos may later offer a better API, and eikon does not wait for it.
CPC text remains an export format and a way to cross-check the adapter
against pathos's front end; the checking path does not print and reparse a
proof. **Only pathos's `correct` gives `unsat`, and any other outcome is an
error** (decided by the maintainer, 2026-12-14): `incorrect`,
`incomplete`, a proof the adapter cannot represent, or a checker error
ends the check with an error, whose wording need not match cvc5's (which
fails with an internal error). The adapter, including
the connection from active input assertions to proof assumptions, is trusted
and must be tested.

**The adapter is a print channel of the CPC printer**
([src/proof/eo/eo_pathos_channel.rs](../src/proof/eo/eo_pathos_channel.rs),
eikon only). cvc5's `EoPrinter` prints a proof through an
`EoPrintChannel`, which is told each assumption and each step with its rule,
premises, arguments and conclusion; `EoPathosChannel` is a third channel
beside cvc5's two, which builds terms of the checker's store where
`EoPrintChannelOut` writes text. So the checker is given the proof that
`get-proof` prints, from the same traversal, letification aside: the
assumptions, `assume-push`, `step` and `step-pop` commands, with premises as
indices into the checker's state, and a `check_proven` for each printed
conclusion (pathos's own adapter, `crates/pathos/src/adapter.rs`, gives
commands the same way). eikon changes cvc5's printer in one place: it drives
any channel, printing declarations and the let list only on one that has a
text stream (`EoPrintChannel::getTextStream`, eikon only). What the adapter
decides, and what is trusted, is how a converted term becomes a term of the
store: each term becomes what pathos's front end makes of its printed text,
read against the CPC signature. The file's header lists the rules (symbols
of the input numbered one to one, curried applications, the attributes of
`and`, `or` and `distinct`, Ethos's lists, `@var`, skolems by their
definition, `@const`, since the arrays theory `Array`, `select` and
`store`, and since linear arithmetic `Int`, `Real`, numerals, rationals and
the arithmetic operators, `+` and `*` ending in the zero or one of their
first argument's type, as the front end computes their nil, and `-`
resolved by its number of arguments, as the front end resolves the
overload; since bit vectors their types, constants and operators; and since
datatypes, `declare-datatypes` blocks and parametric instances declared as
pathos's adapter declares them, constructors and selectors looked up by
name in the datatype of the term, `is`, `update`, `as` and tuples; and
since sets, `Set`, the empty set as `set.empty` with its type, and the set
operators, `set.insert` folded from the right; and since strings, `String`
as `(Seq Char)`, `Seq`, `RegLan`, the empty sequence as `seq.empty` with its
type, and the string, sequence and regular expression operators, `str.++`
ending in the empty sequence of its first argument's type (`""` for
`String`), as the front end computes its nil, and `re.++`, `re.inter` and
`re.union` in `(str.to_re "")`, `re.all` and `re.none`). An explicit
application `(_ f a ...)` is curried like any other, including when
`f` is a constructor annotated with its type. Each distinct application
of a user sort constructor gets its own uninterpreted sort, as in
pathos's `is_sort` and `sort_of`.

The adapter still requires arithmetic arguments of a single type. Internal
subsolvers keep mixed arithmetic in their assertions and proofs. For
pathos, `PfManager::checkWithPathos` eliminates subtypes from both the
assertions and a copy of the proof, then reconstructs newly introduced
trusted steps with the same DSL postprocessor as a top-level solver.
The scope is checked against the converted input and any remaining
trusted step fails the check.

With `--proof-granularity=macro`, `rewrite` or `theory-rewrite`, the proof
requested for printing can contain trusted steps. When checking is on,
eikon also builds the rewrite database and runs DSL reconstruction on a
deep copy for pathos. In the first two modes it expands macros before
eliminating subtypes, since expansion can introduce more mixed arithmetic.
The original remains available at the requested granularity
through `get-proof`, the API and `-o trusted-proof-steps`.

A term outside that fragment is refused. Extending the adapter requires
matching the CPC signature for each additional operator or type.

**The gate** is `checkRefutation` in that file, which
`PfManager::checkWithPathos` (eikon only) calls from
`SolverEngine::checkProof` after cvc5's own check, on the proof that
`connectProofToAssertions` closes with a scope over the input
(`ProofScopeMode::UNIFIED`). It checks that the proof is a scope over a
refutation, that each assumption of the scope is an input assertion
(`PfManager::getAssertions`, which the scope is built from), and that pathos
answers `correct`; otherwise `checkProof` raises an internal error with the
reason. cvc5 discards that scoped proof and checks only its own
(solver_engine.cpp:1721-1758, linked above).

**The adapter's limits and build are pathos's binary's** (decided by an assistant,
2026-12-14, so that a proof pathos's binary accepts is accepted here): the
store limits neither terms nor calls, and nests calls as deep as the
checker's default, which its stack is sized for; caching is on. The checker
crate is built with overflow checks (Cargo.toml) and the adapter does not
compile on a platform below 64 bits, the two conditions of pathos's theorem
(pathos's [account of what is proved and what is trusted](https://github.com/daniel-larraz/pathos/blob/98f7af801f10892a09e87abdfebd20b04c73c8ec/docs/trust.md)).

**Initial validation (2026-12-14).** On cvc5's
regress0 run without their options and with MiniSat, in eikon's default
mode (proofs checked), 54 `unsat` answers reach the gate; pathos answers
`correct` on each through the adapter, and each run prints what cvc5 prints
with `--check-proofs` (one of them, cores/unsat-core-lemmas, since the unsat
core manager, src/smt/unsat_core_manager.rs, is ported). The smoke test
[test/pathos](../test/pathos/main.rs), run by
[scripts/check-pathos](../scripts/check-pathos), checks a refutation of
Boolean symbols through the gate, refuses it once an assumption is no longer
in the input, has pathos answer `incorrect` on a proof that eikon did not
check, and gives the accepted proof's text to the pathos binary, which also
answers `correct`.

The CPC printer (src/proof/eo) produces CPC for `get-proof` and
`--dump-proofs`, and `-o rare-db` prints the RARE database. The
database is cvc5's line for line. With `--no-check-proofs --produce-proofs
--dump-proofs`, the proofs of those 54 inputs are cvc5's except for two
hash orders (above, "Hash tables iterate in their own order"): in 31 the
declarations come in another order, and in one a lemma's conjuncts do. The
pathos binary at the pin answers `correct` on each of eikon's 54 proofs, as
on cvc5's. See [Current state](#current-state) for the broader December 16
comparison, covering all theories in scope.

Open:

- a comparison of the adapter with pathos's front end, term for term: the
  terms the adapter builds for a proof against those pathos's adapter builds
  from its text. pathos's adapter is in its binary crate, with no library
  target, so eikon cannot call it; until pathos offers one, the two are
  compared by verdict only (both `correct` on the 54 regress0 proofs);
- how "no other path" is checked. One cheap way is a result type whose
  `unsat` can be built only from pathos's `correct`, or, when proof
  checking is off, from a solver whose options say so, which keeps the
  argument inside one module;
- `get-qe` and `get-qe-disjunct` answer `true` or `false` when their
  query, a single call to the engine's SMT solver, is `unsat`, and build
  other answers from the instances of a `sat` or `unknown` query; cvc5
  checks the proof of neither, also with `--check-proofs`, as the query
  does not go through `SolverEngine::checkSatInternal`. eikon follows it,
  so such an `unsat` does not reach pathos, and the subsolvers of nested
  elimination check no proofs either (`SetDefaults::disableChecking`;
  cvc5's safe build does check them, which eikon does not copy: "What
  must match"). Whether eikon should check the proof
  of the query's refutation (from the assertions and the negated formula)
  is for the maintainer to decide;
- `get-timeout-core` (src/smt/timeout_core_manager.rs, 2026-12-16)
  answers `unsat` when the last of its subsolvers, given a subset of the
  preprocessed assertions with the top-level substitutions applied, answers
  `unsat`. The subsolver inherits this solver's options, so with proofs
  checked its refutation goes to pathos as any check-sat's does, including
  regress0/proofs/issue12630-timeout-core-mixed-arith.smt2. What pathos
  checks is a refutation of the formulas
  the subsolver was given, and the preprocessing that made them from the
  input is not checked. Whether eikon should instead check a proof from the
  input (of the core converted to input assertions, say) is for the
  maintainer to decide;
- CPC compatibility across safe mode (the pin is settled: "The reference",
  above). A smoke check with
  pathos `b0c45276` (2026-12-07) accepted three CPC proofs from the pinned cvc5
  safe build with MiniSat: a Boolean resolution proof, UF congruence, and a
  UF conflict explained by theory propagation. The pathos CPC front end
  rejected the Boolean proof after one assumption was replaced.

`sat` and `unknown` carry no guarantee from pathos.
