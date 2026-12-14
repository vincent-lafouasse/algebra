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

- C2: `Bounds/Defs` (interfaces), new `Bounds/Basic`, `Max` (`No*Order`, `IsMin`/`IsBot`
  lemmas, `Minimal.prop`), new `Minimal`.
- C3: `BoundedOrder`, `Disjoint` (+`IsCompl`, `ComplementedLattice`), `CompleteLattice/Defs`,
  `GaloisConnection/Defs` (+`GaloisCoinsertion`), `Defs/LinearOrder` (min/max), `Hom/Basic`,
  `Antichain`, `Atoms`, `Cover`, new `BooleanAlgebra/Basic`, `Setoid/Basic` (order, `comap`),
  `Setoid/Partition`, `Setoid.ext` in `Data/Quot`. Check: 1578.

- D: `Logic/Function` (inverses, composition), `Logic/Equiv` (coercion, `symm`, congr
  equivalences), `Data/Set` (membership, empty/univ, `∪`/`∩`), `Set/Image`, `Equiv/Set`
  (`ofInjective`, `image`, `setCongr`), `Logic/Relation` (`ReflTransGen` cases/induction,
  Church–Rosser with `ReflGen` spelled out), `Data/Quot` (`Quot.lift₂`, `out`, …),
  `SetLike/Basic`, `Set/Function`, `Set/Disjoint`, `Finite/Defs` (`Set.Infinite`).
  Skipped: `Cardinal/Finite` (needs `Fintype`/`ENat`).
- E: `Topology/Basic`, `Closure` (dense sets), `Continuous` (closure, `DenseRange`), `Order`
  (`generateFrom`, discrete/indiscrete). Filters/`nhds`/induced topologies out of scope.
  Check after E: 2070.
- New tool: `sig2.py MATHLIB_PATH name…` resolves names declared inside `namespace` blocks
  (`sig.py` only finds fully qualified ones).

- F: `Group/End` (powers fixing points, `subtypePerm`, `MulAut.toPerm`), `Units/Defs`
  (`IsUnit.unit`, now imports `Group/Pow`), `Units/Equiv` (`toUnits`, `Units.mulLeft`),
  `Group/Basic` + `Group/Pow` (non-`div` remainder, with `-- Mathlib:` provenance in `Pow`),
  `Group/Action` (`SMulCommClass`, `IsScalarTower`), `GroupAction` (orbits, `fixedBy`),
  `Subgroup/ZPowers` (now imports `Subgroup/Map`, as Mathlib), `Center`, `Centralizer`,
  `Coset` (coset translation, `QuotientGroup.mk` lemmas, `quotientEquivOfEq`).
  Then `Opposite(s)` (powers, `SemiconjBy`/`Commute`), `Pointwise/Set` (`s⁻¹`, `1`, basic
  algebra of `s * t`; now imports `Group/Defs`), `Order/Monoid` (core of
  `Unbundled/Basic`; `Unbundled/Defs` now imports `PartialOrder` and `Group/Monoid`),
  `Exact/Basic`. Check after F: 2294.

## Remaining

- The long tail of `Order/Monoid/Unbundled/Basic` (strict and mixed variants, `min`/`max`,
  `MulLECancellable`, `Monotone.mul'`), `Unbundled/Defs` covariance plumbing, and the
  `LinearMap` half of `Exact/Basic` (no modules yet).
- Skipped for missing infrastructure: `Cardinal/Finite` (`Fintype`, `ENat`), filters/`nhds`,
  induced topologies, `Nat.iterate`, `Set` `insert`, `⋃ i`, order on relations (`r ≤ p`
  stubs use the `∀ x y` form).
