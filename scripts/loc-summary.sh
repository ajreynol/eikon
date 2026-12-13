#!/usr/bin/env bash
# Count code, comment, and blank lines by language in the tracked checkout.
set -euo pipefail

if ! command -v cloc >/dev/null 2>&1; then
  printf '%s\n' 'scripts/loc-summary.sh requires cloc on PATH.' >&2
  exit 127
fi

cd "$(dirname "$0")/.."
# The comparison drivers include C++ code from .inc files.
exec cloc --vcs=git --quiet --force-lang=C++,inc --exclude-lang=Markdown,Text "$@"
