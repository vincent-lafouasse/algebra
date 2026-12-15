# Tag audit: Mathlib locations of existing declarations

Checks that every declaration says where Mathlib keeps it, so surveys and relocation passes do
not take an untagged declaration as already in place. Distinct from the stub survey
(`stub-survey.md`), which looks for Mathlib declarations missing from the repo.

## Rule

1. A declaration Mathlib puts in another module carries its own comment directly above it,
   with that Mathlib file's path: `-- (Mathlib: \`Order/Defs/Unbundled.lean\`)`. Never "as the
   next N", never a section docstring or the file header standing in for it.
2. A file that flattens a Mathlib subtree (`A/B.lean` holding `A/B`, `A/B/C`, `A/B/D`) cites
   every one of those files in full (`Mathlib/A/B/C.lean`, no `…/`) in its module docstring;
   their declarations need no tag.
3. "Not in Mathlib" tags are optional.

## Tools (`.claude/tag-audit/`), run from the repo root

- `index.py`: indexes Mathlib (`~/.cache/mathlib4-src/Mathlib`) and the toolchain's core
  source; writes `idx.json` (~390k names, a minute or two).
- `scan.py`: every Core/Algebra declaration with its Mathlib files, its header citations and
  the comment above it; writes `res.json`.
- `need.py`: prints the declarations breaking rule 1 or 2.

```
python3 -I .claude/tag-audit/index.py && python3 -I .claude/tag-audit/scan.py \
  && python3 -I .claude/tag-audit/need.py
```

## Known output (2026-12-15)

- False positives: `is` (`Core/Basic/SetLike/Basic`, `Core/Topology/Order`, a parse artefact)
  and `sInf_le_sInf` (`Core/Order/CompleteLattice/Defs`, a name collision).
- `Core/Order/Lattice.lean`: all 79 hits; the file is Mathlib's `Order/Defs/Lattice` and is
  recorded in ROADMAP's deferred translocations instead of tagged per declaration.
- Not detected: declarations with no Mathlib name (layered instances, class-level departures
  such as `op_zpow` over `Group`); these were tagged by hand.
