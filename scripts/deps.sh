#!/bin/bash
# The import graph of `Base`, `Core` and `Algebra`, from Detective, as data for the viewer in
# `deps/`. Bash 3.2 compatible.
#
#     scripts/deps.sh          # writes deps/data.js
#     scripts/deps.sh --open   # and opens the viewer, deps/index.html
#
# Detective reads the compiled `.olean`s, so the libraries are built first (else the graph could
# be stale). check.py runs too, for the colours: its cache is rebuilt only when the sources
# changed. Needs Graphviz's `dot` on the PATH, for the layouts.

cd "$(dirname "$0")/.." || exit 1

out=.lake/detective
mkdir -p "$out" || exit 1

command -v dot >/dev/null 2>&1 || { echo "deps.sh: Graphviz's \`dot\` not found" >&2; exit 1; }

lake build Base Core Algebra detective >/dev/null || { echo "deps.sh: build failed" >&2; exit 1; }
lake exe detective > "$out/imports.dot" || exit 1
# check.py exits 1 when something is conditional: the report is not wanted here, only its cache
uv run --quiet scripts/check.py >/dev/null
uv run --quiet scripts/deps.py "$out/imports.dot" || exit 1

if [ "$1" = "--open" ]; then
  open deps/index.html
fi
