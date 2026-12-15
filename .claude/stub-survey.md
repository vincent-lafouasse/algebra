# Mathlib stub survey: state for continuation

Task: for each live Core/Algebra module, scan the corresponding Mathlib file(s) and pull in
results as `sorry` stubs; complete near-matching files. Delivered in batches, each built,
checked and documented before the next.

## Conventions (all batches)

- Statements only, every body `sorry`. Exceptions: class/structure fields (they are part of the
  statement) and bodies of pure naming Prop predicates (e.g. `IsLocallyClosed`).
- Exact Mathlib names and shapes (source: `~/.cache/mathlib4-src/Mathlib`). Deviations get a
  one-line comment: `(Mathlib: …)`. A declaration that Mathlib keeps in another module carries
  that file's path on its own comment (rules and checker: `.claude/tag-audit.md`).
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
  HEAD (none gained; a proof lost to a realignment, e.g. lowering a class, is listed).

## Tools (`.claude/stub-survey/`)

- `cov.py`: run from the repo root; for each Core/Algebra file, the Mathlib files cited in its
  header and which of their declaration names exist in the repo. Writes `cov.json`
  (`file`, `mathlib`, `have`, `ml`, `missing`).
- `sig.py MATHLIB_PATH name…`: prints each Mathlib signature (up to `:=`) and nearby
  `variable` lines, e.g. `python3 -I .claude/stub-survey/sig.py Order/Bounds/Basic IsLUB.mono`.
- `ins.py FILE ANCHOR TEXTFILE`: inserts TEXTFILE after the declaration whose first line
  contains ANCHOR (unique, unindented), or before `end NS` with ANCHOR `END:NS`.

## Done (812 → 892 postulated at last check; tree committed at `36a4de6`)

- A: near-complete files: `Order/Defs/Lattice`, `Order/Defs/PartialOrder`, `Interval/Set/Defs`,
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

- Done after F: `Order/Monoid/Unbundled/Basic` (new file, imported by `Order/Monoid/Defs` as in
  Mathlib) and the `Unbundled/Defs` covariance plumbing. Nothing left outside ROADMAP
  "Deferred stubs: missing infrastructure", deprecated names and `to_dual` aliases.
- Skipped for missing infrastructure: recorded in ROADMAP "Deferred stubs: missing
  infrastructure".

## More tools

- `sig2.py MATHLIB_REL_PATH name…`: like `sig.py`, but resolves names declared inside
  `namespace` blocks, e.g.
  `python3 -I .claude/stub-survey/sig2.py Algebra/Group/Opposite MulOpposite.op_pow`.
- An ad-hoc extractor (not kept) turned a whole Mathlib file into stubs: section/variable
  skeleton, statements cut at `:=`, `lemma` → `theorem`, `fun` → `λ`, aliases restated in full
  with `(Mathlib: alias of …)`, existing names skipped. Rebuild it for another whole-file job;
  check the result for missing classes and empty sections.
- Class comparison per declaration (used for `Order/Max`, `Order/Minimal`): scan Mathlib and repo
  files, tracking `section`/`namespace` and `variable [C α]`, and print declarations whose order
  classes differ. `to_dual`-generated names have no Mathlib source line: compare their primal.

## Departure sweep (2026-12-15)

Audit of every comment in `Core/` and `Algebra/` that marks a departure from Mathlib
(`(not in Mathlib …)`, `Mathlib: …`, path pointers `→ X/Y`, header paragraphs that state a
departure), one comment block as the unit. Each classified: **reason gone** (the missing piece
now exists), **stale** (no longer describes the code), **unclear** (no reason recorded; often a
class restricted beyond Mathlib's), **justified** (grouped by reason). `Algebra/Group/Pow.lean`
was excluded (every declaration already carries its Mathlib path).

Result at `fcfe854`: 298 comments in 75 files; 12 reason gone, 14 unclear, 0 stale, 272
justified. Acted on in the following session: classes lowered to Mathlib's (`Group/Conj`,
`MulAction`, `MonoidHom`, `IsMax`/`Maximal`, `CommSemigroup` lemmas, `IsMulCommutative`,
`GeneralizedBooleanAlgebra`), `αᵐᵒᵖ` instances moved to `Algebra/Opposites`, `Commute` as
`SemiconjBy a b b`, `Set.range` over `Sort`, missing instances stubbed. Lowering a class is
done even when it costs proofs (each lost proof listed). Not ready → ROADMAP "Deferred stubs".
Done afterwards: coset `•` as Mathlib's `Set.smulSet`, `Basic/IsEmpty/Defs` and `Basic/Unique`,
`CompleteSemilatticeSup`/`Inf` under `CompleteLattice`, the monoid and group hierarchy on
`αᵐᵒᵖ`, `out_eq'` as `mk a.out` (root `export` aliases in `Data/Quot`); then per-declaration
relocation tags throughout (`.claude/tag-audit.md`).

Rerun when a batch of infrastructure lands: grep the comments, classify, report, then act.
