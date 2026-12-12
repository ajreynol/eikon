# eikon

**eikon is a port of cvc5 to Rust, and it does not solve anything yet.** Its
aim is the same solver, file for file, made memory safe, with every `unsat`
it gives checked by a verified checker. It ports cvc5's safe build
(`configure.sh safe`, which runs with `--safe-mode=safe`) at one pinned
revision, and leaves out what safe mode excludes. It keeps cvc5's
architecture, file layout and names, so that a cvc5 developer can find their
way around it, and it is held to cvc5 by differential testing. What exists
is the start of the term layer: `Node`, `TypeNode`, `NodeManager` and their
attributes, with cvc5's `Kind` generated from cvc5's own kinds files by its
generator ported to write Rust; the payloads of constants in `src/util`;
the parts of `src/base` and `src/theory` they rest on; cvc5's options,
generated from its options files the same way, with the handlers that set
them by name; the context-dependent
objects of `src/context`; and the printers of `src/printer` (SMT-LIB and
AST), through which nodes, types, kinds, models (`src/smt/model`), unsat
cores (`src/proof/unsat_core`) and SyGuS grammars (`src/expr/sygus_grammar`)
print; the evaluator (`src/theory/evaluator`) and conversions of symbolic
indexed operators; and the core rewriter (`src/theory/rewriter`), with its
caches, Boolean, builtin, UF, BV, arithmetic, array, set and datatype pre/post rewriting, Boolean
NNF and ACI normalization, the node converters they use, ordered substitution
utilities (`src/expr/subs`, `src/theory/arith/arith_subs`), and the BV rules and
strategies; and arithmetic/BV polynomial normalization (`src/theory/arith/arith_poly_norm`)
and arithmetic monomial-sum helpers (`src/theory/arith/arith_msum`) and
factor/summand ordering (`src/theory/arith/rewriter/ordering`) and arithmetic
node construction (`src/theory/arith/rewriter/node_utils`), sum accumulation
and product distribution (`src/theory/arith/rewriter/addition`), and arithmetic
atom normalization (`src/theory/arith/rewriter/rewrite_atom`).
Constant-word utilities (`src/theory/strings/word`), string/sequence
arithmetic entailment (`src/theory/strings/arith_entail`) and
its arithmetic named rules, and regular expression entailment and evaluation
(`src/theory/strings/regexp_entail`, `src/theory/strings/regexp_eval`), and
the utilities of the theory of strings (`src/theory/strings/theory_strings_utils`)
and its cache of skolems (`src/theory/strings/skolem_cache`), and the string
and sequence rewriter with its entailment tests
(`src/theory/strings/strings_entail`, `src/theory/strings/sequences_rewriter`,
`src/theory/strings/strings_rewriter`), and the extended rewriter
(`src/theory/quantifiers/extended_rewrite`) with its utilities
(`src/theory/quantifiers/term_util`) are also ported. The quantifier attribute
layer (`src/theory/quantifiers/quantifiers_attributes`) classifies annotations,
caches names and instantiation settings, and marks formulas whose structure
must be preserved. Polarity analysis (`src/theory/quantifiers/quant_util`) and
datatype splitting (`src/theory/quantifiers/quant_split`) are also ported;
the restricted bit-vector equality inverter and its condition builders
(`src/theory/quantifiers/bv_inverter`, `bv_inverter_utils`), including the
Boolean inversion proof rule, are ported too. CEGQI's word-level BV inversion
is excluded by safe mode. The quantifier rewriter
(`src/theory/quantifiers/quantifiers_rewriter`) is also ported: miniscoping,
prenexing, variable elimination, datatype expansion and named rules. Of the solver's
core there are the statistics (`src/util/statistics_*`), the identifiers of inferences
(`src/theory/inference_id`) and the resource manager
(`src/util/resource_manager`), which counts the rewriter's steps. Arithmetic definition expansion
still waits for its dependencies. The proof DAG, assumption tracking and
manager/checker framework (`src/proof/proof_node*`, `proof_checker`,
`proof_rule_checker`) are now ported. Context-dependent proof assembly,
step buffers and the generator interface, with assumption and buffered
proof generators (`src/proof/proof`, `proof_step_buffer`, `proof_generator`,
`assumption_proof_generator`, `buffered_proof_generator`), are ported too.
Lazy assumption expansion and recursive proof-chain connection
(`src/proof/lazy_proof`, `lazy_proof_chain`), including cycle handling and
eager closure checks (`proof_ensure_closed`), are also ported.
Trust-node obligations, trust/rewrite identifier encoding, eager proof caching
and trusted-step generation (`src/proof/trust_node`, `trust_id`,
`eager_proof_generator`, `trust_proof_generator`, `src/rewriter/rewrites`)
are ported, including the previously deferred trusted-step wrappers.
The Boolean and UF proof-rule checkers (`src/theory/{booleans,uf}/proof_checker`)
are ported, including resolution, Boolean deductions, CNF clauses, equality,
congruence and unsigned BV conversion bounds. The built-in proof checker
handles scope, evaluation, normalization and named theory rewrites.
The remaining rules, generators, serialization and theory solvers are ahead.
The solver environment (`src/smt/env`, `env_obj`) now shares options,
rewriting, evaluation, resource accounting and separate SAT and user contexts.
Logic names and theory inclusion (`src/theory/logic_info`) and the rewrite
and substitution method IDs (`src/proof/method_id`) are ported. The solver's
initialization and proof-producing rewriter are still in progress.
The equality engine (`src/theory/uf/equality_engine`) now registers terms,
closes congruence, explains equalities and disequalities, and backtracks with
the SAT context. It propagates predicate and tagged-term triggers, forwards
terms and merges to a master engine, and exposes class iterators. It also
reconstructs intermediate equality proofs (`EqProof`) and expands them into
checked `CDProof` steps. `ProofEqEngine` and the solver proof pipeline remain
ahead.
The full safe-mode port is estimated at
about 20% complete (15–25%); see the
[progress assessment](docs/porting.md#progress-assessment-2026-12-11).
The rules of the port are in [docs/porting.md](docs/porting.md).

## What it is for

The question it answers is whether cvc5, as it is written, can be had in a
memory-safe language with its refutations checked by a verified checker,
without being redesigned.

- **Faithful** means the same verdicts (`sat`, `unsat`, `unknown`) and the
  same models as cvc5 on the same input and options. cvc5 at the commit in
  [scripts/deps.lock](scripts/deps.lock) is the ground truth, and a
  difference from it is a bug in eikon, but for bugs in cvc5, which eikon
  does not copy: it does what cvc5 will do once they are fixed, and records
  them for cvc5's maintainers in
  [docs/cvc5-changes.md](docs/cvc5-changes.md). Proofs need not be
  identical to cvc5's.
- **Safe mode only, and nothing outside it.** cvc5's safe mode admits no
  expert options or theories, and no feature without full proof and model
  support
  ([`set_defaults.cpp`](https://github.com/cvc5/cvc5/blob/2a078f06930b52bdfaa46e31d8443504b2a98c63/src/smt/set_defaults.cpp#L134-L197)).
  What it excludes is not ported, and is deleted where it was: separation
  logic, bags, finite fields, floating point, the theories' expert
  extensions, and code that only libraries absent from the safe build
  reach. Code that safe mode makes unreachable, such as branches for option
  values it never allows, is simplified away. This is the main liberty eikon
  takes with cvc5's code, as ava6 does; the others are low-level details
  that answers do not depend on, such as the wording of errors.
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
  independent producer of CPC. Porting cvc5 closely does turn up what looks
  wrong in it, and that is written down for cvc5's maintainers in
  [docs/cvc5-changes.md](docs/cvc5-changes.md).
- **Whether `sat` is right.** pathos checks refutations, not models. A model
  from eikon is checked only as cvc5 checks its own (`--check-models`).
- **How an SMT solver should be designed.** [telos](https://github.com/ajreynol/telos)
  ports cvc5's behaviour to Lean, takes total liberty with the architecture,
  and proves its answers correct. eikon's design is cvc5's: it leaves out
  what safe mode excludes, and otherwise diverges only where Rust forces it
  to.
- **Anything outside safe mode.**

## The cvc5 it follows

eikon follows cvc5 1.5.0, the release tagged on 2026-12-09 at commit
[2a078f06](https://github.com/cvc5/cvc5/tree/2a078f06930b52bdfaa46e31d8443504b2a98c63)
("Bump version to 1.5.0") on cvc5's `main` branch, so every ported file is
that commit's file. Its first port followed 3c7bf3e8 of 2026-12-07, a
development version after 1.4.2; the 17 commits to 1.5.0 changed nothing
eikon ports but what it had already deleted (`eqrange`, which cvc5 removed).
[scripts/deps.lock](scripts/deps.lock) pins it, every link into cvc5 in this
repository is to it, and each eikon file says on its first lines which cvc5
files it ports.

`scripts/check-pin` checks that the reference in `deps/cvc5`, its build, the
links and those first lines agree with the pin; the comparison scripts check
the reference and its build before they compare. The pin moves only
deliberately ([docs/porting.md](docs/porting.md), "Re-pinning is
deliberate"): `scripts/pin-diff <commit>` lists what moving it would touch,
the cvc5 files changed since the pin with the eikon files that port them,
and the entries of [docs/cvc5-changes.md](docs/cvc5-changes.md) to look at
again.

## Running it

Nothing runs yet. `cargo build` builds the library and `cargo test` runs
the unit tests ported from cvc5. The build needs Rust 1.100 or later, and
runs cvc5's code generators, ported, with Python 3.11 or later (or an older
Python with the `tomli` package); set `PYTHON` to choose the interpreter.
`scripts/fetch-cvc5` fetches and builds the reference cvc5 into `deps/`;
`scripts/compare-generated`, `scripts/compare-arith` and
`scripts/compare-nodes` then compare eikon's generated code, numbers, term
layer, context-dependent objects and printing (of terms, models, unsat
cores and grammars) with cvc5's.
`scripts/compare-nodes --evaluator` compares evaluation under substitutions,
cached evaluations and indexed-operator conversions, including their node ids.
`scripts/compare-nodes --rewriter` compares Boolean/builtin rewriting,
Boolean NNF and its independent named rules, evaluation with rewriting,
and node conversion. It uses the builtin
rewriter's identity cases for theories whose rewriters are not ported yet.
Add `--assertions --self-check` to run its randomized assertions separately
from the release-reference comparison.
`scripts/compare-nodes --uf-rewriter` adds UF rewriting: beta reduction,
capture avoidance, lambda normalization, distinct, integer/bit-vector
conversions and named-rule dispatch and lookup. This mode keeps arithmetic
and BV terms unchanged; `--bv-rewriter` adds BV normalization.
This mode also supports `--assertions --self-check`.
`scripts/compare-nodes --bv-rules` compares the BV core, constant and
operator-elimination, simplification and normalization rules and their child
and linear rewrite strategies directly, including applicability checks and
node ids. It also supports `--assertions --self-check`. Use
`--count 100000` to include coefficient-map garbage-collection stress.
`scripts/compare-nodes --bv-rewriter` adds BV pre/post/full rewriting,
response statuses, named-rule dispatch/lookup, overflow expansion, caches and
evaluation with rewriting. This mode also supports `--assertions --self-check`.
Proof production remains ahead.
`scripts/compare-nodes --poly-norm` compares polynomial operations and
normal forms for Int, Real and BV terms, relation scaling, premises and
attribute caches. This mode also supports `--assertions --self-check`;
`--count 100000` includes temporary-monomial garbage-collection stress.
`scripts/compare-nodes --arith-msum` compares monomial extraction,
construction, decomposition, equation/inequality isolation and failure
outputs. It also supports `--assertions --self-check`; it expects the
documented rejection of an upstream equality-isolation bug.
`scripts/compare-nodes --arith-ordering` compares arithmetic leaf and product
comparators, including sorted outputs. It also supports
`--assertions --self-check`.

`scripts/compare-nodes --arith-node-utils` compares arithmetic constant and
product construction, zero-child lookup and Int/Real coercions, including
their node ids. It also supports `--assertions --self-check`.

`scripts/compare-nodes --arith-addition` compares arithmetic sum buffers,
coefficient cancellation, cast removal, reconstruction and multiplication
distribution. It also supports `--assertions --self-check`.

`scripts/compare-nodes --arith-atom` compares relation evaluation, coefficient
normalization, integer bound tightening, equality orientation and arithmetic
decomposition. It also supports `--assertions --self-check`.

`scripts/compare-nodes --arith-rewriter` compares safe arithmetic pre/post
and full rewriting, caches, evaluation with rewriting, two core integer
named rules, extended equality normalization and inequality conversion to
bit-vectors. It also compares flattening and shared-DAG coefficient
collection. It supports `--assertions --self-check`.

`scripts/compare-nodes --aci-norm` compares associative/commutative/idempotent
normal forms, neutral and absorbing elements, structural equivalence and
their caches. It includes Boolean, bit-vector, regexp, string and sequence
terms, and supports `--assertions --self-check`.

`scripts/compare-nodes --substitutions` compares ordered substitutions,
forward/reverse application, duplicate and null mappings, fresh skolems,
range updates and self-aliasing. Use `--count 100000` for reclamation stress;
it also supports `--assertions --self-check`.

`scripts/compare-nodes --arith-substitutions` compares arithmetic substitution
with foreign-theory and nonlinear traversal boundaries, mixed Int/Real
replacements, subterm search and arithmetic term-context propagation. It also
supports `--assertions --self-check`.

`scripts/compare-nodes --arith-entail` compares string/sequence length
introduction, integer entailment, approximation witnesses, bounds, assumptions,
explanations, caches and the three arithmetic string named rules. It also
reproduces two documented C++ crashes in isolated processes and checks the
corrected Rust results. It supports `--assertions --self-check`.

`scripts/compare-nodes --words` compares constant string/sequence construction,
character and element extraction, search, overlap, updates, splitting and
reversal, including output parameters and node ids. It supports
`--assertions --self-check`.

`scripts/compare-nodes --regexp-entail` compares regular expression
consumption, constness, nullability, membership of constant strings, length
bounds, generalization of strings and inclusion. cvc5's side is compiled with
one documented correction, and inclusion is also compared with the code at the
pin. It supports `--assertions --self-check`.

`scripts/compare-nodes --strings-utils` compares the cached skolems, lemmas and
rule conclusions of the theory of strings, and the terms its utilities build,
with and without a rewriter. It supports `--assertions --self-check`.

`scripts/compare-nodes --strings-rewriter` compares the string and sequence
rewriter, its named rules and its entailment tests, and checks that a term
keeps its value when it is rewritten. It supports `--assertions --self-check`.

`scripts/compare-nodes --extended-rewriter` compares the extended rewriter,
which SyGuS, model-based instantiation and quantifier elimination use, over
the theories whose rewriters are ported, and checks values in the same way. It
supports `--assertions --self-check`.

`scripts/compare-nodes --arrays-rewriter` compares array pre/post/full rewriting,
constant and operator normalization, named rules and lookup, caches and evaluation.
It includes symbolic indices, arrays with Boolean indices, and arrays whose values
are arrays. It also checks that rewriting preserves scalar values under random
assignments, and supports `--assertions --self-check`.

`scripts/compare-nodes --sets-rewriter` compares safe set pre/post/full rewriting,
constant-set evaluation and its named rule, normal-form construction and extraction,
membership expansion, caches and evaluation under random assignments. It includes
sets of sets and arrays, and preserves the opaque `set.card` terms that safe-mode
code builds internally. It supports `--assertions --self-check`.

`scripts/compare-nodes --datatypes-rewriter` compares datatype pre/post/full
rewriting, named rules, constructor ascriptions, selector and updater expansion,
tuple projection, size and height bounds, and SyGuS evaluation. It includes
recursive and parametric datatypes, shared selectors, tuples and partial SyGuS
terms. The reference printer has the documented shared-tuple-selector correction.
It supports `--assertions --self-check`.

`scripts/compare-nodes --quantifiers-attributes` compares quantifier annotations,
cached classification, names, internal markers and instantiation levels. It
checks reused attribute records, mutable markers, repeated computation and
integer boundaries, and supports `--assertions --self-check`.

`scripts/compare-nodes --quantifiers-rewriter` compares safe quantifier
rewriting, all 17 named rules, annotations, option variations and capture
checks, with independent finite-domain truth tests. It also supports
`--assertions --self-check`.

`scripts/compare-nodes --quantifiers-utils` compares phase requirements,
ordinary and entailed polarity, and splitting datatype quantifiers over
their constructors. It covers annotations, parametric and recursive types,
cached variable identities, and supports `--assertions --self-check`.

`scripts/compare-nodes --bv-inverter-utils` compares the positive-equality
condition builders reached in safe mode, their printed formulas, node
identities and evaluation. Native tests independently enumerate small domains.
`--bv-inverter` adds restricted equality inversion, paths and failures,
cached solve variables, the Boolean proof rule and proof-rule lookup.
Both support `--assertions --self-check`.

`scripts/compare-nodes --proof-database` compares proof assembly, overwrite
policies, context push/pop, shared and copied imports, step-buffer uniqueness,
checking and generated proofs. It checks two documented cvc5 defects against
the original code and compares the corrected behavior. It also compares lazy
expansion, generated proof chains, cycles, cache rollback and closure checks.
Trust-node keys, eager caching, scoped obligations and trusted-step wrappers
are compared too, with a third documented cvc5 proof-construction correction.
It supports
`--assertions --self-check`.

`scripts/compare-nodes --proofs` compares proof DAG sharing and cloning,
assumption and subproof queries, scope repair, checking modes, registration
and statistics using small rule-callback fixtures, plus the production Boolean
and UF proof rules. It also supports `--assertions --self-check`. The remaining rule
checkers and CPC output remain ahead.

`scripts/compare-nodes --resources` compares resource managers, with their
limits, terminators and listeners, and the statistics. The modes that rewrite
also compare how many steps the rewriter spends and, for strings, how often
each rewrite applies. It supports `--assertions --self-check`.

## The name

From the Greek εἰκών, "likeness" or "image": the same solver rendered in
another material, as a portrait is the same face in paint. In Platonic
usage an εἰκών is an inferior copy, which is the risk of the project rather
than its aim. In English it reads as *icon*.

## Neighbours

[cvc5](https://github.com/cvc5/cvc5) is what is ported and the reference for
every comparison. [ava6](https://github.com/ajreynol/ava6), a C++ reduction
of cvc5 to a fixed core close to safe mode, is a map of what safe mode
reaches, and the model for what eikon deletes. It is out of date and never
the reference. pathos's `pathos-eo`
applied the same method at checker scale, as a faithful Rust port of Ethos
kept equal to it by differential testing.

## Licence

Modified BSD, as cvc5; see [LICENSE](LICENSE). eikon is derived from cvc5,
whose notice and authors are in [licenses/](licenses/). It is linked against
Malachite, under the LGPLv3, and crates under permissive licenses;
[licenses/THIRD-PARTY.md](licenses/THIRD-PARTY.md) lists them with their
notices.

## How this repository is maintained

During rapid porting, routine code commits get formatting and compile checks,
with focused regressions when useful. The broad validation runs daily at
03:17 America/Chicago in [Daily validation](.github/workflows/daily-validation.yml),
and is reviewed informally. It is not a merge requirement. Run the same checks
locally with `scripts/check-daily`, or inspect the commands with `--dry-run`.
The summary records the tested commit, seed and failed commands. Full unit
suites, both-feature Clippy, pin/generated checks and differential/assertion
corpora belong to this daily pass; multiple large seeds are reserved for
investigating a concrete failure.

This repository is part of the **Eunoia ecosystem** and follows its
shared repository policy.
CI checks it against policy contract `1`.

The work is written by AI coding agents under the direction of a human
maintainer, who sets the scope, decides the pins and the differences Rust
forces, and decides what reaches `main`; agents work on branches. That
supervision does not check the port line by
line against cvc5's C++. Whether eikon behaves as cvc5 does is for
differential testing against cvc5 to establish. The utility, generated-code,
term-layer, evaluator and rewriter comparisons run now; solver verdicts and models
await the solver.
Whether an `unsat` is right is for pathos's verified checker, not for review.
