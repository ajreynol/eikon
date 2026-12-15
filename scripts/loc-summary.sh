#!/usr/bin/env bash
# Count code, comment, and blank lines by language in the tracked checkout,
# in three groups:
#
#   Solver   the Rust compiled into eikon's library and executable (src/ and
#            include/): the code that runs when eikon solves.
#   Build    what `cargo build` runs or reads to produce the code it
#            generates into the solver: the build scripts, the Python
#            generators ported from cvc5, the kinds, options and RARE rewrite
#            definitions they read, and the Cargo manifests.
#   Support  what checks eikon and is no part of it: the unit tests, the
#            comparison drivers (Rust, and the C++ ones that link the cvc5
#            reference), the scripts and CI.
#
# Code generated at build time is not tracked, so not counted. Arguments are
# passed to each cloc run.
set -euo pipefail

if ! command -v cloc >/dev/null 2>&1; then
  printf '%s\n' 'scripts/loc-summary.sh requires cloc on PATH.' >&2
  exit 127
fi

cd "$(dirname "$0")/.."

solver=()
build=()
support=()
while IFS= read -r -d '' file; do
  case $file in
    build.rs | */build.rs) build+=("$file") ;;
    src/*.rs | include/*.rs) solver+=("$file") ;;
    src/* | Cargo.toml | Cargo.lock | rust-toolchain.toml) build+=("$file") ;;
    *) support+=("$file") ;;
  esac
done < <(git ls-files -z)

# cvc5's RARE rule files (src/theory/*/rewrites*), which cloc does not know.
rare_def='RARE
    filter remove_matches ^\s*;
    3rd_gen_scale 1.00
'

count() {
  local title=$1
  shift
  printf '\n%s\n' "$title"
  # The comparison drivers include C++ code from .inc files.
  cloc --quiet --hide-rate --force-lang=C++,inc \
    --exclude-lang=Markdown,Text --read-lang-def=<(printf '%s' "$rare_def") \
    "$@" | sed '/^github\.com\/AlDanial\/cloc/d'
}

# In the build group, the files without an extension are the RARE rule files,
# as in cvc5's REWRITES_FILES.
count 'Solver: the Rust compiled into eikon (src/, include/)' \
  --list-file=<(printf '%s\n' "${solver[@]}") "$@"
count 'Build: build scripts, generators and the definitions they read' \
  --lang-no-ext=RARE --list-file=<(printf '%s\n' "${build[@]}") "$@"
count 'Support: tests, comparison drivers, scripts and CI' \
  --list-file=<(printf '%s\n' "${support[@]}") "$@"
