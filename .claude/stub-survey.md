# Mathlib stub survey: state for continuation

Task: for each live Core/Algebra module, scan the corresponding Mathlib file(s) and pull in
results as `sorry` stubs; complete near-matching files. Delivered in batches, each built,
checked and documented before the next.

## Conventions (all batches)

- Statements only, every body `sorry`. Exceptions: class/structure fields (they are part of the
  statement) and bodies of pure naming Prop predicates (e.g. `IsLocallyClosed`).
- Exact Mathlib names and shapes (source: `~/.cache/mathlib4-src/Mathlib`). Deviations get a
  one-line comment: `(Mathlib: …)`.
- Opaque definitions: a new `def` is `sorry`, with an interface lemma (`_def`, `mem_…`,
  `…_apply`); interface names not in Mathlib are marked `(not in Mathlib, …)`.
- Mathlib default-argument proofs become plain arguments (commented).
- `Decidable.*` lemmas with an instance unused in the type get
  `set_option linter.extra.unusedDecidableInType false in` (the linter's exemption only sees a
  root `Decidable` namespace, not `My.Decidable`).
- Out of scope, skipped: additive twins, `div` lemmas, `Nat.iterate` (`f^[n]`), `Fintype`,
  `Option`, `Pi`/`Prod` orders, `Set` `insert`/`{x, y}`, the `OneHom`/`MulHom`/`…Class`
  hierarchy, deprecated names, `to_dual` aliases (`LE.le.ge`, …).
- Each batch: `lake build`, `python3 scripts/check.py`, update `.claude/files.md` rows; new files
  also get a `ROADMAP.md` row. Layout mismatches go to ROADMAP "Layout: deferred
  translocations" (or are fixed when nothing blocks them, after asking).
- Moving declarations: verbatim; afterwards compare non-`sorry` declaration bodies against
  HEAD (none lost, none gained).

## Tools (`.claude/stub-survey/`)

- `cov.py`: run from the repo root; for each Core/Algebra file, the Mathlib files cited in its
  header and which of their declaration names exist in the repo. Writes `cov.json`
  (`file`, `mathlib`, `have`, `ml`, `missing`).
- `sig.py MATHLIB_PATH name…`: prints each Mathlib signature (up to `:=`) and nearby
  `variable` lines, e.g. `python3 -I .claude/stub-survey/sig.py Order/Bounds/Basic IsLUB.mono`.
- `ins.py FILE ANCHOR TEXTFILE`: inserts TEXTFILE after the declaration whose first line
  contains ANCHOR (unique, unindented), or before `end NS` with ANCHOR `END:NS`.

## Done (812 → 892 postulated at last check; tree committed at `36a4de6`)

- A: near-complete files: `Order/Lattice`, `Order/Defs/PartialOrder`, `Interval/Set/Defs`,
  `Bounds/Defs` (cofinal), `Logic/Pairwise`, `Function/Conjugate` (`Semiconj₂`),
  `Regular/Defs`, `Group/Semigroup`, `Group/Commute`, `Topology/Defs/Basic`.
- B1: `Group/Hom`, `Group/Equiv`.
- B2: `Subgroup/Defs` (copy, inclusion, normalizer), `Lattice`, `Map`, `Ker`, `Basic`
  (normalizer). Map/Ker import order flipped to Mathlib's.
- B3: `QuotientGroup/Defs` and `Basic`; `lift`/`map` moved to `Defs`; `congr`.
- C1: `Order/Monotone/Defs` (StrictAnti, …On variants), `Order/Basic` (comparisons,
  `DenselyOrdered`).

## Next: C2 (started, nothing written yet)

- `Core/Order/Bounds/Defs.lean`: add interfaces `isLeast_def`, `isGreatest_def`, `isLUB_def`,
  `isGLB_def` (Mathlib: `IsLeast s a := a ∈ s ∧ a ∈ lowerBounds s`, `IsGreatest` dual,
  `IsLUB s := IsLeast (upperBounds s)`, `IsGLB s := IsGreatest (lowerBounds s)`).
- New `Core/Order/Bounds/Basic.lean` (Mathlib path), importing `Bounds/Defs`,
  `Interval/Set/Defs`, `BoundedOrder`, `Max`: monotonicity of bounds, `IsLeast`/`IsLUB`
  relations and uniqueness, unions/intersections, intervals (`isLeast_Ici`, `isLUB_Iic`,
  `upperBounds_Icc`, …), singleton/empty/univ, `IsCofinalFor.rfl/trans/mono_*`,
  `IsLUB.exists_between`, `lt_isLUB_iff`. Signatures already extracted with `sig.py`. Skip
  `BddAbove.union` (needs `IsDirectedOrder`). Needs ROADMAP + files.md rows.
- `Core/Order/Max.lean`: add `isMin_def`, `isBot_def`, `minimal_def`; classes `NoMaxOrder`,
  `NoMinOrder`, `NoTopOrder`, `NoBotOrder`; `IsBot.isMin`, `IsMin.not_lt`,
  `not_isMin_of_lt`, `isMin_iff_forall_not_lt`, `not_isMin_iff`, `Subsingleton.isBot`,
  `IsMin.eq_of_le`/`eq_of_ge`, `IsBot.lt_of_ne`, `IsTop.lt_of_ne`, `IsBot.mono`, `IsMin.mono`,
  and the `Max`/`Top` duals.
- New `Core/Order/Minimal.lean` (Mathlib `Order/Minimal`) for `Maximal`/`Minimal` lemmas:
  `Minimal.mono`, `minimal_iff_forall_lt`, `Minimal.not_lt`, `Minimal.eq_of_ge`,
  `minimal_iff_isMin`, `IsLeast.minimal`, `Minimal.le`, … (definitions stay in `Max` until the
  ROADMAP translocation to `Order/Defs/Unbundled`).

## Remaining batches

- C3: `GaloisConnection/Defs` (16/38), `CompleteLattice/Defs` (4/40), `Order/Disjoint`
  (17/97), `BoundedOrder` (6/74), `Order/Hom/Basic` (6/257), `Antichain`, `Atoms`, `Cover`,
  `Setoid/Basic`, `Setoid/Partition`, `BooleanAlgebra`.
- D: `Data/Set` (Basic 24/280, Image 26/301, Function 14/290, Disjoint), `Logic/Function`
  (Basic 24/233), `Logic/Equiv` (28/218), `Logic/Relation`, `Data/Quot`, `Basic/Finite/Defs`,
  `SetLike/Basic`, `Cardinal/Finite`.
- E: `Topology/Basic`, `Closure`, `Continuous`, `Order`.
- F: `Group/End` (22/135), `Units/Defs`, `Units/Equiv`, `Group/Action`, `GroupAction`,
  `Coset`, `Pointwise/Set`, `Subgroup/ZPowers`, `Center`, `Centralizer`, `Opposite(s)`,
  `Order/Monoid`, `Exact/Basic`, `Group/Basic` (84/221).
- Per file: 10–40 stubs that state real facts in current scope; prefer completing a file when
  close.
