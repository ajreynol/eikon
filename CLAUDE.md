# eikon

eikon is a port of cvc5 to Rust: cvc5's safe build (`configure.sh safe`) at
the commit pinned in `scripts/deps.lock`, file for file, with cvc5's layout
and names, so that a cvc5 developer can navigate it, and without what safe
mode excludes. It is held to cvc5 by differential testing (same verdicts, same
models), it is memory safe, and it answers `unsat` only when pathos's verified
checker accepts its CPC proof when proof checking is enabled, as it is by
default. All theories in scope are implemented with MiniSat. CaDiCaL and
remaining proof-adapter coverage, validation and bug fixes are outstanding.

Read first: `README.md`, then `docs/porting.md` (the rules: the reference, what
must match, where a cvc5 file goes, and what is still undecided).

## Validation cadence

Prioritize validating and maintaining the safe-mode port, fixing differences
with the reference and closing the remaining gaps. Broad validation runs
daily and is reviewed informally. It is not a required check before each
commit or merge.

- **Routine code commits:** run `cargo fmt --check` and `cargo check --locked`
  for the affected Rust targets.
  Run a focused regression or a small, single-seed comparison when it helps
  resolve a concrete uncertainty. Documentation-only changes need no Rust
  build. Do not repeat full unit suites, both-feature Clippy runs, large
  differential corpora or multiple seeds on each commit.
- **Daily:** `.github/workflows/daily-validation.yml` runs on main at 03:17
  America/Chicago, and can be dispatched manually. `scripts/check-daily` runs
  the full unit suites and Clippy, default and assertions, pin/generated-code
  checks, arithmetic and regress0 with and without proof checking, and every
  node comparison mode, followed by their supported assertion self-checks.
  It uses one date-based seed per day and records the tested commit,
  commands and failures in its summary.
- **Follow-up:** inspect the latest daily result at the start of the working
  day. Report and track failures, fix them in a focused follow-up, and
  continue independent maintenance work. Do not silently waive failures or
  change expected results to hide a regression. A daily failure does not
  automatically block all new commits.
- Maintain useful upstream tests and extend existing differential fixtures
  as needed. Batch expensive harness work and validation. Avoid elaborate
  new fuzz infrastructure for every helper. A suspected
  cvc5 defect still needs a minimal reproducer before it is reported or fixed.

## Commands

- Set `PYTHON` to Python 3.11+ or an interpreter with `tomli`, with
  `pyparsing`. The local reference build has
  `deps/cvc5/build/venv-*/bin/python3`.
- `cargo fmt --check`, `cargo check --locked --workspace`: routine code
  checks (`--workspace` takes in `eikon-parser` in `src/parser/` and
  `eikon-bin` in `src/main/`).
- `scripts/check-daily [--dry-run]`: the daily validation plan, also usable
  locally after `scripts/fetch-cvc5`. `COUNT` and `SEED` override its daily
  randomized workload; defaults are 100000 operations and the local date.
  Add new comparison modes to this daily plan when introducing them.
- `scripts/fetch-cvc5`: restore and build the pinned safe reference;
  `--source` fetches only. Never edit `deps/cvc5`.
- `scripts/fetch-pathos`: restore pinned pathos into `deps/pathos`, which the
  build needs (Cargo takes its checker from there), and build its binary;
  `--source` fetches only. Never edit `deps/pathos`.
- `scripts/check-pin`: check the reference, its build, source links, port
  headers, and that pathos's logos agrees with the one cvc5 pins.
  Comparison scripts check the reference themselves.
- `scripts/pin-diff <commit>`: read-only report of what moving the pin touches.
- `scripts/compare-generated`: compare generated tables and incremental enums.
- `scripts/compare-arith --count N --seed N`: numeric/utilities comparison.
- `scripts/run-regress [PATH...]`: run the `eikon` executable on eikon's
  own regressions (`test/regress/cli`, cvc5's layout and `EXPECT`
  directives), with proofs checked and without; no reference needed. CI
  runs it on every push to main (`.github/workflows/regress.yml`). A fixed
  bug gets a small reduced input here, checked first against the
  reference.
- `scripts/compare-regress [PATH...]`: run the `eikon` executable and the
  reference binary on cvc5's regressions (default regress0) with
  `--no-check-proofs --sat-solver=minisat`, and compare their output;
  `--check-proofs` runs both with proofs checked, eikon's by pathos.
- `scripts/compare-nodes [MODE] --count N --seed N`: differential comparison;
  supported modes and their source files are described in docs/porting.md.
  Rewriting/proof/resource modes also support
  `--assertions --self-check`; the base and evaluator modes do not.
- Full checks, normally daily: `cargo build --locked --workspace`,
  `cargo test --locked --workspace`,
  `cargo clippy --locked --workspace --all-targets -- -D warnings`, and
  tests/Clippy with `--features assertions`.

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
  The one exception is the user's `--no-check-proofs`, which runs eikon as
  cvc5 runs without proofs, for comparison (docs/porting.md, "The rule for
  `unsat`"). Proof checking is the default.
- **No special cases for particular inputs.** Every fix follows from cvc5's
  behaviour in general.

## Git

Commit as you go, directly on `main` (no feature branches), with messages
that say what changed and why, and push `main`. Don't rewrite history or
force-push without the user.

## Reporting

The user reads your report without having watched the work. Say what changed
(which cvc5 files where relevant), what was compared with cvc5 and on what
inputs, what was hard, what you decided and why, and what the user needs to
decide. Point to files and commits.
