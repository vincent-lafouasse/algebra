#!/bin/bash
# The import graph of `Core` and `Algebra`, from Detective: data for the viewer in `deps/`, and a
# Graphviz drawing. Bash 3.2 compatible.
#
#     scripts/deps.sh          # writes deps/data.js and .lake/detective/imports.{dot,svg}
#     scripts/deps.sh --open   # and opens the viewer, deps/index.html
#     scripts/deps.sh --svg    # and opens the SVG
#
# Detective reads the compiled `.olean`s, so the libraries are built first (else the graph could
# be stale). Needs Graphviz's `dot` on the PATH.

cd "$(dirname "$0")/.." || exit 1

out=.lake/detective
mkdir -p "$out" || exit 1

command -v dot >/dev/null 2>&1 || { echo "deps.sh: Graphviz's \`dot\` not found" >&2; exit 1; }

lake build Core Algebra detective >/dev/null || { echo "deps.sh: build failed" >&2; exit 1; }
lake exe detective > "$out/imports.dot" || exit 1
dot -Tsvg "$out/imports.dot" -o "$out/imports.svg" || exit 1
uv run --quiet scripts/deps.py "$out/imports.dot" || exit 1

case "$1" in
  --open) open deps/index.html ;;
  --svg) open "$out/imports.svg" ;;
esac
