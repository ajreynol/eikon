# eikon

eikon is a port of cvc5 to Rust: cvc5's safe mode (`--safe-mode=safe`) at the
revision pinned in `pins.env`, file for file, with cvc5's layout and names, so
that a cvc5 developer can navigate it. It is held to cvc5 by differential
testing (same verdicts, same models), it is memory safe, and it answers
`unsat` only when pathos's verified checker accepts its CPC proof. Nothing is
ported yet.

Read first: `README.md`, then `docs/porting.md` (the rules: the reference, what
must match, where a cvc5 file goes, and what is still undecided).

## Commands

- `cargo build`, `cargo test`, `cargo clippy --all-targets -- -D warnings`,
  `cargo fmt`. Keep all four clean.

## Rules

- **cvc5 at the pin is the ground truth.** Port from its source at `CVC5_REV`,
  not from memory of cvc5 or from another revision. Match the binary's
  behaviour, not your reading of the code: when unsure, run cvc5 with
  `--safe-mode=safe` on a small input. Behaviour you think is a bug in cvc5
  still gets matched, and recorded.
- **ava6 is not the reference.** It can show which code safe mode reaches;
  it is out of date and restructured, so never port from it.
- **Never change `pins.env` without the user.** It defines what "faithful"
  means.
- **A cvc5 developer must find the code where they would look for it.**
  Same path (`src/X/y.{h,cpp}` is `src/X/y.rs`), same identifiers, the same
  order of definitions, and a first line naming the cvc5 files ported. Diverge
  only where Rust forces it.
- **A difference forced by Rust is decided once.** The open ones are listed in
  `docs/porting.md`, "Where Rust forces a difference". Decide one with the
  user, record it there with its reason, and apply it the same way everywhere;
  do not invent a local workaround.
- **Only safe mode.** Do not port code that safe mode cannot reach.
- **Memory safety is a requirement.** Never relax `unsafe_code = "forbid"`.
  No dependency that binds C or C++; ask the user before adding any dependency
  that contains `unsafe` code.
- **`unsat` comes only from pathos's `correct`.** Never add another path.
- **No special cases for particular inputs.** Every fix follows from cvc5's
  behaviour in general.

## Git

Commit as you go, on a branch of its own, with messages that say what changed
and why. Don't push, merge into `main` or rewrite history without the user.

## Reporting

The user reads your report without having watched the work. Say what was
ported (which cvc5 files), what was compared with cvc5 and on what inputs, what
was hard, what you decided and why, and what the user needs to decide. Point to
files and commits.
