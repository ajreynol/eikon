# eikon

eikon is a port of cvc5 to Rust: cvc5's safe build (`configure.sh safe`) at
the commit pinned in `scripts/deps.lock`, file for file, with cvc5's layout
and names, so that a cvc5 developer can navigate it, and without what safe
mode excludes. It is held to cvc5 by differential testing (same verdicts, same
models), it is memory safe, and it answers `unsat` only when pathos's verified
checker accepts its CPC proof. The port has begun with the term layer.

Read first: `README.md`, then `docs/porting.md` (the rules: the reference, what
must match, where a cvc5 file goes, and what is still undecided).

## Commands

- `cargo build`, `cargo test`, `cargo clippy --all-targets -- -D warnings`,
  `cargo fmt`. Keep all four clean, and the tests and Clippy also with
  `--features assertions`.
- The build runs cvc5's generators, ported (`src/expr/mk*.py`), with
  `$PYTHON` (default `python3`), which needs Python 3.11+ or `tomli`. The
  reference build's interpreter has it: `PYTHON=deps/cvc5/build/venv-*/bin/python3`.
- `scripts/fetch-cvc5` restores `deps/cvc5` at the pin and builds the
  reference binary `deps/cvc5/build/bin/cvc5`; `--source` only fetches.
- `scripts/check-pin` checks that `deps/cvc5`, its build, every link into
  cvc5 and every file's "Port of" line agree with the pin in
  `scripts/deps.lock`. The compare scripts run its `--reference` part
  first; run the whole of it after adding links or ported files.
- `scripts/pin-diff <commit>` lists what moving the pin to `<commit>` would
  touch: changed cvc5 files with the eikon files that port them, and the
  `docs/cvc5-changes.md` entries to look at again. It changes nothing.
- `scripts/compare-generated` compares eikon's generated code with cvc5's;
  run it after changing a generator, a template, a kinds file or an options
  file.
- `scripts/compare-arith` runs cvc5's own `Integer`, `Rational` and other
  `src/util` classes, compiled from `deps/cvc5`, beside eikon's on random
  cases; run it after changing `src/util/`.
- `scripts/compare-nodes` runs cvc5's own `NodeManager` and context-dependent
  objects, linked from the reference build, beside eikon's on random scripts,
  and compares node ids, printed nodes and the order in which the objects
  free what they hold; run it after changing `src/expr/node*`,
  `src/expr/skolem_manager.rs`, `src/expr/sygus_*`, `src/context/`,
  `src/printer/`, `src/smt/model.rs`, `src/proof/unsat_core.rs` or
  `src/theory/datatypes/*_utils.rs`.
- `scripts/compare-nodes --evaluator` uses the same drivers for the evaluator
  without a rewriter, substitutions, visited caches and indexed operators;
  run it after changing `src/theory/evaluator.rs`,
  `src/theory/builtin/generic_op.rs` or `rewriteApplyIndexedSymbolic`.
- `scripts/compare-nodes --rewriter` compares Boolean/builtin pre/post and
  full rewriting, NNF and its independent named rules, caches, evaluation
  with rewriting and node conversion;
  run it after changing the rewriter, its theory rewriters or node converters.
  `--rewriter --assertions --self-check` runs its randomized assertion checks;
  extra debug allocations can change term order, so it does not compare them
  with the release reference.
- `scripts/compare-nodes --uf-rewriter` adds UF pre/post/full and named
  rewriting: beta reduction, capture avoidance, lambda normalization,
  distinct and integer/bit-vector conversions. Run it after changing the UF
  rewriter or its helpers; also run `--uf-rewriter --assertions --self-check`.
- `scripts/compare-nodes --bv-rules` compares the ported BV core, constant,
  operator-elimination, simplification and normalization
  rule predicates and checked/unchecked execution, child adapters and linear
  strategies. Run it after changing these rules or their BV utilities; also
  run `--bv-rules --assertions --self-check`.
  Use `--count 100000` to include coefficient-map garbage-collection stress.
- `scripts/compare-nodes --bv-rewriter` adds full BV pre/post rewriting,
  response statuses, named-rule dispatch/lookup, overflow expansion, caches
  and evaluation. Run it after changing `src/theory/bv/theory_bv_rewriter.rs`;
  also run `--bv-rewriter --assertions --self-check`.
- `scripts/compare-nodes --poly-norm` compares arithmetic/BV polynomial
  operations, typed normal forms, relation scaling, premises and caches.
  Run it after changing `src/theory/arith/arith_poly_norm.rs`; also run
  `--poly-norm --assertions --self-check`. Use `--count 100000` to include
  temporary-monomial garbage-collection stress.
- `scripts/compare-nodes --arith-atom` compares arithmetic relation evaluation,
  normalization, orientation and decomposition. Run it after changing
  `src/theory/arith/rewriter/rewrite_atom.rs`; also run
  `--arith-atom --assertions --self-check`.
- `scripts/compare-nodes --arith-rewriter` compares arithmetic pre/post/full
  rewriting, caches, evaluation, independent integer rules and flattening.
  Run it after changing `src/theory/arith/arith_rewriter.rs` or
  `src/expr/algorithm/flatten.rs`; also run
  `--arith-rewriter --assertions --self-check`.
- `scripts/compare-nodes --aci-norm` compares ACI normal forms, structural
  equivalence, neutral/absorbing elements and caches. Run it after changing
  `src/expr/aci_norm.rs`; also run `--aci-norm --assertions --self-check`.
- `scripts/compare-nodes --substitutions` compares Subs lookup, ordered entries,
  application, range updates and aliasing. Run it after changing
  `src/expr/subs.rs`; also run `--substitutions --assertions --self-check`.
  Use `--count 100000` for temporary range-node reclamation stress.
- `scripts/compare-nodes --arith-substitutions` compares ArithSubs application,
  traversal/search boundaries and ArithSubsTermContext. Run it after changing
  `src/theory/arith/arith_subs.rs`, `isExtendedNonLinearKind` or the base
  `TermContext` interface; also run
  `--arith-substitutions --assertions --self-check`.
- `scripts/compare-nodes --arith-entail` compares string arithmetic entailment,
  approximation witnesses, assumptions, bounds, explanations, caches and the
  arithmetic string named rules. Run it after changing ArithEntail or its
  Word/getConcat helpers; also run `--arith-entail --assertions --self-check`.
  The release comparison isolates two documented reference crashes and checks
  their corrected Rust results.
- `scripts/compare-nodes --words` compares the constant string/sequence Word
  utilities, including output parameters and node ids. Run it after changing
  `src/theory/strings/word.rs`; also run `--words --assertions --self-check`.
- `scripts/compare-nodes --regexp-entail` compares regular expression
  consumption, constness, nullability, constant membership, length bounds,
  generalization and inclusion. Run it after changing
  `src/theory/strings/regexp_entail.rs`, `src/theory/strings/regexp_eval.rs`
  or the regular expression helpers in `theory_strings_utils.rs`; also run
  `--regexp-entail --assertions --self-check`. cvc5's `regexp_entail.cpp`,
  `evaluator.cpp`, `arith_msum.cpp` and `extended_rewrite.cpp` are each
  compiled with one documented correction, for every mode (`CORRECTED` in the
  script); this one also runs the first as it is at the pin, and expects its
  missed inclusions, and so do `--evaluator`, `--arith-msum` and
  `--extended-rewriter` for the others.
- `scripts/compare-nodes --strings-utils` compares the string utilities, their
  lemmas and rule conclusions, and the skolem cache. Run it after changing
  `src/theory/strings/theory_strings_utils.rs`,
  `src/theory/strings/skolem_cache.rs` or
  `src/theory/quantifiers/fmf/bounded_integers.rs`; also run
  `--strings-utils --assertions --self-check`.
- `scripts/compare-nodes --strings-rewriter` compares string and sequence
  pre/post/full rewriting, named rules, extended equality rewriting and the
  entailment tests, and evaluates terms and their rewrites under random
  values. Run it after changing `src/theory/strings/strings_entail.rs`,
  `src/theory/strings/sequences_rewriter.rs`,
  `src/theory/strings/strings_rewriter.rs` or anything in
  `src/theory/strings/` that they use; also run
  `--strings-rewriter --assertions --self-check`.
- `scripts/compare-nodes --extended-rewriter` compares the extended rewriter,
  aggressive and not, `TermUtil` and `Theory::theoryOf` of a node, and
  evaluates terms and their rewrites under random values. Run it after changing
  `src/theory/quantifiers/extended_rewrite.rs`,
  `src/theory/quantifiers/term_util.rs`, `src/theory/theory.rs` or
  `getSubtermsKind`; also run `--extended-rewriter --assertions --self-check`.
- `scripts/compare-nodes --arrays-rewriter` compares array pre/post/full and
  named rewriting, constant and operator normalization, caches and evaluation,
  including finite arrays and symbolic indices. Run it after changing
  `src/theory/arrays/theory_arrays_rewriter.rs`; also run
  `--arrays-rewriter --assertions --self-check`.
- `scripts/compare-nodes --sets-rewriter` compares safe set pre/post/full and
  named rewriting, normal forms, membership expansion, caches and evaluation.
  Run it after changing `src/theory/sets/theory_sets_rewriter.rs` or
  `src/theory/sets/normal_form.rs`; also run
  `--sets-rewriter --assertions --self-check`.
- `scripts/compare-nodes --datatypes-rewriter` compares datatype pre/post/full
  and named rewriting, constructor ascriptions, shared-selector and updater
  expansion, tuple projection and SyGuS evaluation. Run it after changing
  `src/theory/datatypes/datatypes_rewriter.rs` or the tuple projection helper;
  also run `--datatypes-rewriter --assertions --self-check`. The reference
  printer is compiled with the documented shared-tuple-selector correction.
- `scripts/compare-nodes --quantifiers-attributes` compares quantifier annotation
  classification and caching, names, internal markers and instantiation levels.
  Run it after changing `src/theory/quantifiers/quantifiers_attributes.rs`;
  also run `--quantifiers-attributes --assertions --self-check`.
- `scripts/compare-nodes --quantifiers-rewriter` compares safe quantifier
  pre/post/full and named rewriting, annotations, safe option variations and
  capture checks. Run it after changing `quantifiers_rewriter.rs` or its node
  algorithm helpers; also run `--quantifiers-rewriter --assertions --self-check`.
- `scripts/compare-nodes --quantifiers-utils` compares phase requirements and
  polarity analysis and the datatype quantifier splitting computation. Run it
  after changing `src/theory/quantifiers/quant_util.rs` or `quant_split.rs`;
  also run `--quantifiers-utils --assertions --self-check`.
- `scripts/compare-nodes --bv-inverter-utils` compares the positive-equality
  condition builders reached in safe mode, node identities and evaluation.
  Run it after changing `src/theory/quantifiers/bv_inverter_utils.rs`;
  also run `--bv-inverter-utils --assertions --self-check`.
- `scripts/compare-nodes --bv-inverter` adds safe equality inversion, paths,
  failure outputs, cached solve variables and the Boolean inversion proof rule.
  Run it after changing `bv_inverter.rs` or `getBvInvertSolve`; also run
  `--bv-inverter --assertions --self-check`.
- `scripts/compare-nodes --proof-database` compares `CDProof`, step buffers
  and the assumption/buffered/lazy/eager/trust generators and chains, trust
  nodes, identifier encoding, closure checks, cycle handling, cache rollback,
  backtracking and the three
  documented cvc5 corrections. Run it after changing these proof classes;
  also run `--proof-database --assertions --self-check`.
- `scripts/compare-nodes --proofs` compares proof DAGs, cloning, assumption
  tracking, manager updates/scope repair, checker dispatch and statistics.
  Run it after changing `src/proof/proof*.rs`; also run
  `--proofs --assertions --self-check`. Its rule callbacks are test fixtures.
- `scripts/compare-nodes --resources` compares resource managers (limits per
  call and in all, terminators, parents, listeners) and the statistics, with
  every ported `Resource` and `InferenceId`. Run it after changing
  `src/util/resource_manager.rs`, `src/util/statistics_*.rs` or
  `src/theory/inference_id.rs`; also run `--resources --assertions --self-check`.
  The rewriting modes also compare the number of rewrite steps, and
  `--strings-rewriter` how often each `Rewrite` applies.
- `scripts/compare-nodes --arith-msum` compares monomial maps, construction,
  decomposition, isolation and failure outputs, with documented corrections
  to unsafe mixed equalities. Run it after changing
  `src/theory/arith/arith_msum.rs` or `castToReal`; also run
  `--arith-msum --assertions --self-check`.
- `scripts/compare-nodes --arith-ordering` compares arithmetic leaf/product
  comparisons and sorted outputs. Run it after changing
  `src/theory/arith/rewriter/ordering.rs`; also run
  `--arith-ordering --assertions --self-check`.
- `scripts/compare-nodes --arith-node-utils` compares arithmetic construction,
  zero-child lookup and coercions. Run it after changing
  `src/theory/arith/rewriter/node_utils.rs`; also run
  `--arith-node-utils --assertions --self-check`.
- `scripts/compare-nodes --arith-addition` compares arithmetic sum buffers and
  multiplication distribution. Run it after changing
  `src/theory/arith/rewriter/addition.rs`; also run
  `--arith-addition --assertions --self-check`. Use `--count 100000` for
  temporary-monomial garbage-collection stress.

## Rules

- **cvc5 at the pin is the ground truth.** Port from its source in
  `deps/cvc5`, not from memory of cvc5 or from another revision. Match the
  binary's behaviour, not your reading of the code: when unsure, run
  `deps/cvc5/build/bin/cvc5` (a safe build) on a small input. Never edit
  `deps/cvc5`.
- **Notice what is wrong in cvc5, and write it down for cvc5.** A bug, a
  check that lets through what safe mode means to exclude, a message that
  suggests an option safe mode refuses, dead code: add it to
  `docs/cvc5-changes.md`, which is addressed to cvc5's maintainers, with an
  input, the safe build's output, links into cvc5's source at the pin, why it
  is wrong, and a suggested change.
- **Don't copy cvc5's bugs.** Once a bug is shown (on the binary, or with
  cvc5's own code), eikon does the right thing, as cvc5 will once it is
  fixed: usually the change suggested in `docs/cvc5-changes.md`, whose entry
  then says what eikon does. Comment the place in eikon with what cvc5 does
  and the entry's title, make the comparison scripts expect the difference,
  and list it in `docs/porting.md` ("What must match"). Behaviour that is
  only unusual is matched.
- **ava6 is not the reference.** It can show which code safe mode reaches,
  and the kind of deletion wanted; it is out of date and restructured, so
  never port from it, and never delete because ava6 did.
- **Never change `scripts/deps.json` or `scripts/deps.lock` without the
  user.** They define what "faithful" means.
- **A cvc5 developer must find the code where they would look for it.**
  Same path (`src/X/y.{h,cpp}` is `src/X/y.rs`), same identifiers, the same
  order of definitions, and a first line naming the cvc5 files ported. Diverge
  only where Rust forces it, or where safe mode lets code go (below).
- **A difference forced by Rust is decided once.** The open ones are listed in
  `docs/porting.md`, "Where Rust forces a difference". Decide one with the
  user, record it there with its reason, and apply it the same way everywhere;
  do not invent a local workaround.
- **Only safe mode, and delete what it excludes.** Do not port code that safe
  mode cannot reach, and delete what eikon already has of it: the theories it
  disables, the extensions it rejects, code that only libraries absent from
  the safe build reach, and branches for option values safe mode never has.
  Before deleting, check in cvc5's source that safe mode rejects every use
  and builds none internally (search for the payload class and in the RARE
  files too), and check on the reference binary; when unsure, keep it. What
  safe mode means to exclude but lets through (its option is expert) goes
  too, and the leak goes into `docs/cvc5-changes.md`. Remove whole entries
  and say in the file what was left out. The list and the rules are in
  `docs/porting.md`, "Safe mode decides the scope".
- **Take liberties in low-level details that answers do not depend on.**
  Enumerations are numbered without what was deleted, and error messages
  need not match cvc5's word for word. Note what such a liberty could change
  in the comparison with cvc5, at the level of answers on cvc5's regressions
  (`docs/porting.md`).
- **Memory safety is a requirement.** Never relax `unsafe_code = "forbid"`.
  No dependency that binds C or C++; ask the user before adding any dependency
  that contains `unsafe` code.
- **`unsat` comes only from pathos's `correct`.** Never add another path.
- **No special cases for particular inputs.** Every fix follows from cvc5's
  behaviour in general.

## Git

Commit as you go, on a branch of its own, with messages that say what changed
and why. For now, while development is rapid, merge finished work into `main`
(fast-forward) and push `main`. Don't rewrite history or force-push without
the user.

## Reporting

The user reads your report without having watched the work. Say what was
ported (which cvc5 files), what was compared with cvc5 and on what inputs, what
was hard, what you decided and why, and what the user needs to decide. Point to
files and commits.
