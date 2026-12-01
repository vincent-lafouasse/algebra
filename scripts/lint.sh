#!/bin/bash
# Run the Batteries environment linters on `Base` and `Algebra`, ignoring missing docstrings
# (`docBlame`: this project documents with `--` comments). Bash 3.2 compatible.
#
#     scripts/lint.sh
#
# Exits 1 if any other linter reports something, or if the linter itself fails.
#
# The linters read the compiled `.olean`s, so the libraries are built first (else the report
# could be stale). The report is cached in `.lake/lint-cache` under a hash of the sources, the
# toolchain, the lakefile, the manifest and this script: on an unchanged tree a second run
# recites the cache without building or linting.

cd "$(dirname "$0")/.." || exit 1

CACHE=.lake/lint-cache

# everything the report depends on, file names included (a rename changes the hash)
key=$(
  {
    for f in lean-toolchain lakefile.toml lake-manifest.json Base.lean Algebra.lean scripts/lint.sh; do
      printf '%s\0' "$f"
      cat "$f"
    done
    find Base Algebra -name '*.lean' | LC_ALL=C sort | while read -r f; do
      printf '%s\0' "$f"
      cat "$f"
    done
  } | shasum -a 256 | cut -d' ' -f1
)

# cache layout: line 1 the key, line 2 the exit status, then the report
if [ -f "$CACHE" ] && [ "$(head -n 1 "$CACHE")" = "$key" ]; then
  tail -n +3 "$CACHE"
  exit "$(sed -n 2p "$CACHE")"
fi

# build first, straight to the terminal (`--log-level=error` hides the `sorry` warnings)
lake build --log-level=error Base Algebra || exit 1

# the two libraries in parallel: each run spends most of its time loading the environment
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
lake exe runLinter Base >"$tmp/base" 2>&1 &
pid1=$!
lake exe runLinter Algebra >"$tmp/algebra" 2>&1 &
pid2=$!
wait "$pid1"
status=$?
wait "$pid2"
status2=$?
[ "$status" -eq 0 ] && status=$status2
out=$(cat "$tmp/base" "$tmp/algebra")

ignored=$(printf '%s\n' "$out" | grep -c 'missing documentation string')
errors=$(printf '%s\n' "$out" | grep 'error:' | grep -v 'missing documentation string')

if [ -n "$errors" ]; then
  report=$errors
  code=1
elif [ "$status" -ne 0 ] && [ "$ignored" -eq 0 ]; then
  # runLinter failed, and not because of docstrings: show everything
  report=$out
  code=$status
else
  report="lint: ok ($ignored missing docstrings ignored)"
  code=0
fi

printf '%s\n' "$report"
printf '%s\n%s\n%s\n' "$key" "$code" "$report" >"$CACHE"
exit "$code"
