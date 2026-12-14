# Departure-comment sweep (Core/, Algebra/)

progress: done: 75 / 75 files, 298 / 298 comments

Scope: every comment block in `Core/` and `Algebra/` that marks a departure
from Mathlib: `(not in Mathlib …)`, `Mathlib: …` / `(Mathlib: …)`, or a path
pointer (`→ X/Y`). File-header source citations (`Mathlib: \`Mathlib/…\``) are
skipped, except the four header paragraphs that also state a departure
(`Algebra/Group/Opposite.lean:6`, `Core/Data/Set/Image.lean:6`,
`Core/Data/Set/Lattice.lean:7`, `Core/Order/Setoid/Basic.lean:7`).

Counting unit: one comment block (a run of `--` lines, one paragraph of a `/- …
-/` block, or one trailing `--` comment). Line numbers are the block's first
line, at commit `fcfe854`.

Counts: 364 comments in 76 files (360 outside file headers + 4 header
paragraphs). Algebra/: 33 files, 221 comments; Core/: 43 files, 143 comments.

Excluded: `Algebra/Group/Pow.lean` (66 comments), left out of the sweep on
purpose. Mathlib has no such file: its results are spread over
`Algebra/Group/Monoid.lean`, `DivInvMonoid.lean`, `Basic.lean`,
`Commute/Defs.lean` and `Commute/Basic.lean`; every declaration there carries
the path of the Mathlib file it belongs to, so the file is already fully mapped
(split pending `DivInvMonoid`, ROADMAP "Layout"). In scope: 298 comments in 75
files.

Categories: **reason gone**, **stale**, **unclear**, **justified** (grouped by
reason).

## Summary

| category | comments |
|---|---|
| reason gone | 12 |
| stale | 0 |
| unclear | 14 |
| justified | 272 |

- **reason gone**: `Algebra/Group/Basic.lean:58`, `:265`;
`Algebra/Group/Conj.lean:32`; `Algebra/Group/Subgroup/Defs.lean:253`;
`Algebra/GroupTheory/GroupAction.lean:115`; `Algebra/Opposites.lean:10` (in
part); `Algebra/Order/Monoid/Unbundled/Basic.lean:13` (in part);
`Core/Logic/Relation.lean:77`, `:149`, `:153`;
`Core/Order/Setoid/Basic.lean:7`, `:166`. Only `Conj.lean:32` (`ConjClasses`,
`IsConj.setoid`) touches definitions that other proofs depend on.
- **stale**: none. Every comment checked still describes the code next to it.
- **unclear**: `Algebra/Group/Action.lean:9`, `:135`, `:142`;
`Algebra/Group/Commute.lean:8`; `Algebra/Group/Hom.lean:7`;
`Algebra/Group/Opposite.lean:6`, `:76`; `Algebra/GroupTheory/Coset.lean:37`,
`:45`, `:308`; `Core/Data/Set/Image.lean:382`;
`Core/Order/BooleanAlgebra/Basic.lean:8`;
`Core/Order/CompleteLattice/Defs.lean:14`; `Core/Order/Minimal.lean:13`. Most
are a class restricted beyond Mathlib's (`Group` for
`Monoid`/`MulOneClass`/`Mul`, `Preorder` for `LE`, `Type` for `Sort`) where no
reason is recorded and the more general class now exists. Like the `IsConj`
case, these may be expired reasons that were never written down. Fitting
Mathlib would change a definition others depend on for `MulAction`,
`MonoidHom`, the `αᵐᵒᵖ` instances, `Set.smulSet`, `Set.range`,
`CompleteLattice`, `IsMax`/`Maximal`/…
- **justified**, by reason (details per file below): opaque-definition
interface lemmas; `simps`/`@[ext]`/`alias` generated in Mathlib; agreement
notes and source records; helper lemmas not in Mathlib; library-wide `namespace
My` (dot notation, root names); still-missing infrastructure: `to_additive`,
`to_dual`, `Pi`/`Prod` orders and instances, `on`, `ReflGen`,
`MulHom`/`MonoidHomClass`/`FunLike`/`EquivLike`, `Submonoid`, `InvolutiveInv`,
`IsCancelSMul`, `ConjAct`, `Fintype`, `Cardinal`, `RelIso`, `iSup`,
`CompleteSemilatticeSup`, `OrderSupSet`, `liftCompleteLattice`, Heyting
algebras, filters, `Con`, `comap_id`/`comap_comap`/`comap_mono`,
`IsOrderedAddMonoid`; ROADMAP deferred translocations whose reasons still hold
(`conj_*` import cycle, `normal_ker`, `PartialOrder (Set α)`,
`Data/Set/Lattice`, `Order/Defs/Unbundled`, Heyting lemmas,
`Finite.surjective_of_injective`).
- Header citations written as Markdown links (`Core/Data/{Int,Nat}/Notation`,
`Core/Data/Set/Disjoint`, `Core/Order/Disjoint`, `Core/Topology/*`) were caught
by the extraction and counted as justified; they are 10 of the 272.

## Files to process

- [x] `Algebra/Exact/Basic.lean` (3)
- [x] `Algebra/Group/Action.lean` (9)
- [x] `Algebra/Group/Basic.lean` (5)
- [x] `Algebra/Group/Commute.lean` (6)
- [x] `Algebra/Group/Conj.lean` (5)
- [x] `Algebra/Group/Defs.lean` (3)
- [x] `Algebra/Group/End.lean` (6)
- [x] `Algebra/Group/Equiv.lean` (2)
- [x] `Algebra/Group/Hom.lean` (6)
- [x] `Algebra/Group/MinimalAxioms.lean` (6)
- [x] `Algebra/Group/Monoid.lean` (2)
- [x] `Algebra/Group/Opposite.lean` (2)
- [x] `Algebra/Group/Pointwise/Set.lean` (3)
- [—] `Algebra/Group/Pow.lean` (66): excluded, see below
- [x] `Algebra/Group/Quasigroup.lean` (1)
- [x] `Algebra/Group/Semigroup.lean` (5)
- [x] `Algebra/Group/Subgroup/Basic.lean` (4)
- [x] `Algebra/Group/Subgroup/Defs.lean` (6)
- [x] `Algebra/Group/Subgroup/Ker.lean` (1)
- [x] `Algebra/Group/Subgroup/Lattice.lean` (10)
- [x] `Algebra/Group/Subgroup/ZPowers.lean` (1)
- [x] `Algebra/Group/Units/Equiv.lean` (4)
- [x] `Algebra/GroupTheory/Coset.lean` (9)
- [x] `Algebra/GroupTheory/GroupAction.lean` (4)
- [x] `Algebra/GroupTheory/Out.lean` (6)
- [x] `Algebra/GroupTheory/Perm/Subgroup.lean` (1)
- [x] `Algebra/GroupTheory/QuotientGroup/Basic.lean` (2)
- [x] `Algebra/GroupTheory/QuotientGroup/Defs.lean` (5)
- [x] `Algebra/GroupTheory/Subgroup/Center.lean` (3)
- [x] `Algebra/Opposites.lean` (1)
- [x] `Algebra/Order/Monoid/Unbundled/Basic.lean` (32)
- [x] `Algebra/Order/Monoid/Unbundled/Defs.lean` (1)
- [x] `Algebra/Quotient.lean` (1)
- [x] `Core/Basic/ExistsUnique.lean` (2)
- [x] `Core/Basic/Finite/Defs.lean` (5)
- [x] `Core/Basic/SetLike/Basic.lean` (2)
- [x] `Core/Data/Int.lean` (2)
- [x] `Core/Data/Int/Notation.lean` (1)
- [x] `Core/Data/Nat/Notation.lean` (1)
- [x] `Core/Data/Quot.lean` (4)
- [x] `Core/Data/Set.lean` (9)
- [x] `Core/Data/Set/Disjoint.lean` (1)
- [x] `Core/Data/Set/Function.lean` (1)
- [x] `Core/Data/Set/Image.lean` (5)
- [x] `Core/Data/Set/Lattice.lean` (1)
- [x] `Core/Logic/Equiv.lean` (4)
- [x] `Core/Logic/Equiv/Set.lean` (3)
- [x] `Core/Logic/Function.lean` (5)
- [x] `Core/Logic/Pairwise.lean` (3)
- [x] `Core/Logic/Relation.lean` (12)
- [x] `Core/Order/Antichain.lean` (6)
- [x] `Core/Order/Atoms.lean` (3)
- [x] `Core/Order/Basic.lean` (1)
- [x] `Core/Order/BooleanAlgebra/Basic.lean` (1)
- [x] `Core/Order/BooleanAlgebra/Defs.lean` (9)
- [x] `Core/Order/Bounds/Basic.lean` (1)
- [x] `Core/Order/Bounds/Defs.lean` (7)
- [x] `Core/Order/CompleteLattice/Defs.lean` (2)
- [x] `Core/Order/Defs/LinearOrder.lean` (1)
- [x] `Core/Order/Defs/PartialOrder.lean` (2)
- [x] `Core/Order/Disjoint.lean` (3)
- [x] `Core/Order/Hom/Basic.lean` (6)
- [x] `Core/Order/Interval/Set/Defs.lean` (1)
- [x] `Core/Order/Lattice.lean` (4)
- [x] `Core/Order/Max.lean` (8)
- [x] `Core/Order/Minimal.lean` (3)
- [x] `Core/Order/Monotone/Defs.lean` (2)
- [x] `Core/Order/Notation.lean` (1)
- [x] `Core/Order/Setoid/Basic.lean` (7)
- [x] `Core/Order/Setoid/Partition.lean` (5)
- [x] `Core/SetTheory/Cardinal/Finite.lean` (1)
- [x] `Core/Topology/Basic.lean` (1)
- [x] `Core/Topology/Closure.lean` (1)
- [x] `Core/Topology/Continuous.lean` (2)
- [x] `Core/Topology/Defs/Basic.lean` (2)
- [x] `Core/Topology/Order.lean` (2)

## Results by file

### `Algebra/Exact/Basic.lean` (3)

- justified
  - waits on `Pi` instances (`1`, `*` on functions; still absent: the only
  `One` on a function-like type is `One (M →* N)`,
  `Algebra/Group/Hom.lean:167`): `Algebra/Exact/Basic.lean:33`, `:37`
  - records Mathlib's own name (no departure): `:78`

### `Algebra/Group/Action.lean` (9)

- unclear
  - `:9` `MulAction` takes `[Group G]` ("Mathlib asks only for a monoid"). The
  comment gives a design reason (every `g • ·` a bijection), not a blocker.
  `Monoid` now exists (`Algebra/Group/Monoid.lean:46`), so nothing prevents
  Mathlib's `[Monoid M]`. Fitting it would change the parameter of the class
  itself (`Algebra/Group/Action.lean:22`), which `Group/Subgroup/Actions`,
  `GroupTheory/GroupAction` and `GroupTheory/Perm/Subgroup` use; the bijection
  results (`inv_smul_smul`, `toPerm`) would keep `[Group G]`.
  - `:135` the instance is named `Group.toMulAction` (Mathlib:
  `Monoid.toMulAction`) and `:142` `FaithfulSMul G G` is for groups (Mathlib:
  any `MulOneClass`): both follow from `:9`, so they stand or fall with it.
- justified
  - `ConjAct` not built (ROADMAP "Actions", ○): `:14`
  - agreement note ("as in Mathlib"), no departure: `:30`, `:162`
  - source record in a flattened file: `:71`, `:94`, `:148`

### `Algebra/Group/Basic.lean` (5)

- reason gone
  - `:58` `mul_left_comm` is stated for `[CommMonoid M]`; Mathlib's is for
  `[CommSemigroup G]`. `CommSemigroup` now exists
  (`Algebra/Group/Semigroup.lean:99`, and `CommMonoid` extends it,
  `Algebra/Group/Monoid.lean:48`). No definition changes; only the lemma's
  class gets weaker.
  - `:265` `inv_unique` is a group lemma (no commutativity); Mathlib's
  `inv_unique` is for `[CommMonoid M]`
  (`Mathlib/Algebra/Group/Basic.lean:221`). `CommMonoid` exists
  (`Algebra/Group/Monoid.lean:48`). The comment gives Mathlib's reason, not a
  local blocker. Same name, different statement. No definition depends on it,
  and there are no other uses (`git grep inv_unique`).
- justified
  - agreement note ("Mathlib keeps both", "Mathlib then gets …"): `:126`,
  `:262`
  - deferred translocation, import cycle still there (`Group/End.lean:287` uses
  `conj_mul`, `Group/Conj.lean:1` imports `Group/End`; ROADMAP "Layout"):
  `:380`

### `Algebra/Group/Commute.lean` (6)

- unclear
  - `:8` `Commute a b` is defined as `a * b = b * a` (`:17`, `@[irreducible]`),
  not as `SemiconjBy a b b`. The comment gives no reason. `SemiconjBy` now
  exists (`Algebra/Group/Semigroup.lean:83`), so Mathlib's definition is
  available. The definition is irreducible behind `commute_iff_eq`, so only the
  interface lemmas look at its body.
- justified
  - interface lemma for an opaque definition: `:33`
  - source record (file holds `Commute/Defs` and `Commute/Basic`): `:96`
  - agreement note (orientation or name as in Mathlib): `:150`, `:173`, `:179`

### `Algebra/Group/Conj.lean` (5)

- reason gone
  - `:32` "Mathlib states `IsConj.refl`, … for a `Monoid` …; here they are for
  groups". Units now exist (`Algebra/Group/Units/Defs.lean`) and `IsConj`
  itself is now defined for `[Monoid α]` (`:29`, commit `fcfe854`). The
  `variable … [Group G]` at `:35` still covers everything below, including
  `ConjClasses`, `conjugatesOf` and `isConj_iff_eq` (Mathlib: `CommMonoid`).
  Fitting Mathlib changes no definition other proofs depend on (`IsConj` is
  already monoidal), but these lemmas currently rest on `isConj_iff` (`:38`),
  which is a group statement (`c * a * c⁻¹`). `IsConj.setoid` (`:106`) and
  `ConjClasses` (`:110`) carry an explicit `[Group G]`; widening them changes
  definitions that the rest of the file (`mk`, `map`, `carrier`, `mkEquiv`) is
  built on.
- justified
  - agreement note (the definition is Mathlib's): `:8`
  - helper definition and its interface, not in Mathlib: `:41`, `:43`, `:59`

### `Algebra/Group/Defs.lean` (3)

- justified
  - `DivInvMonoid` and `npow`/`zpow`/`div` fields left out, pending
  `to_additive` and the "`npow`, `zpow`, `div` as fields" decision (ROADMAP
  "Decisions pending"); `mul_inv_cancel` as a field follows from the same
  layering: `:9`
  - agreement note: `:27`, `:37`

### `Algebra/Group/End.lean` (6)

- justified
  - agreement note (`abbrev`, composition convention as in Mathlib): `:8`,
  `:10`
  - Mathlib's default argument / `rfl`-built hypothesis needs `Perm`'s
  operations to unfold; here they are opaque: `:123`, `:128`
  - source record and pointer to where the translations live
  (`Algebra/Group/Units/Equiv.lean`, which matches Mathlib's `Equiv.mulLeft`
  file): `:153`
  - interface lemma for an opaque definition: `:267`

### `Algebra/Group/Equiv.lean` (2)

- justified
  - `MulHom` still not defined (`git grep 'structure MulHom'`: none): `:7`
  - `EquivLike` still not defined: `:25`

### `Algebra/Group/Hom.lean` (6)

- unclear
  - `:7` `MonoidHom` takes `[Monoid M] [Monoid N]` (`:22`); Mathlib takes
  `[MulOneClass M] [MulOneClass N]`. The comment records the difference without
  a reason. `MulOneClass` now exists (`Algebra/Group/Monoid.lean:28`). Fitting
  Mathlib changes the parameters of the `MonoidHom` structure, which every hom,
  kernel, image and quotient file is built on.
- justified
  - `MonoidHomClass` / `MulHomClass` / `FunLike` still absent (ROADMAP
  "Deferred stubs": `OneHom`, `MulHom`, `MonoidHomClass`): `:12`, `:72`, `:225`
  - notation not in Mathlib (`∘*`): `:120`
  - agreement note: `:216`

### `Algebra/Group/MinimalAxioms.lean` (6)

- justified
  - agreement note (`abbrev`s, "reducible non-instances"): `:11`
  - helper lemmas not in Mathlib (Mathlib inlines them as local `have`s):
  `:15`, `:26`, `:41`, `:66`, `:81`

### `Algebra/Group/Monoid.lean` (2)

- justified
  - `npow` field left out, pending the "`npow`, `zpow`, `div` as fields"
  decision (ROADMAP "Decisions pending"); bare `MulOne` class left out by
  design, nothing waits on it: `:7`
  - agreement note (`CancelCommMonoid extends CommMonoid M, LeftCancelMonoid
  M`, as at `Mathlib/Algebra/Group/Monoid.lean:663`): `:69`

### `Algebra/Group/Opposite.lean` (2)

- unclear
  - `:6` (header) and `:76`: `Mul`, `One`, `Inv` on `αᵐᵒᵖ` and `op_mul`, … are
  under `[Group α]` (`variable [Group α]`, `:26`) and live in `Group/Opposite`;
  Mathlib has them under `[Mul α]`, `[One α]`, `[Inv α]` in
  `Algebra/Opposites`. Neither comment nor the ROADMAP "Layout" entry names a
  blocker, and what Mathlib's statements need is core's `Mul`, `One`, `Inv`,
  which `Algebra/Opposites.lean` can already use (it imports only
  `Core.Logic.Equiv`). Fitting Mathlib changes the hypotheses of the
  `Mul`/`One`/`Inv` instances on `αᵐᵒᵖ` that `instGroup` (`:37`) and the `Gᵐᵒᵖ`
  action in `Group/Action` are built on.

### `Algebra/Group/Pointwise/Set.lean` (3)

- justified
  - design choice, no blocker named: pointwise instances global, not `scoped`
  (consistent with `a • s` in `Coset.lean`): `:8`, `:91`
  - `InvolutiveInv` still not defined (no such class in `Core/` or `Algebra/`):
  `:124`

### `Algebra/Group/Quasigroup.lean` (1)

- justified
  - own definitions, Mathlib has no quasigroups: `:6`

### `Algebra/Group/Semigroup.lean` (5)

- justified
  - agreement note: `:7`, `:58`, `:69` (`mul_comm'` is Mathlib's,
  `Mathlib/Algebra/Group/Semigroup.lean:204`)
  - interface lemma for an opaque definition, with a pointer to `Commute`'s own
  definition (that pointer is accurate; whether `Commute` should now be
  `SemiconjBy a b b` is under `Algebra/Group/Commute.lean:8`): `:75`
  - helper lemma not in Mathlib: `:104`

### `Algebra/Group/Subgroup/Basic.lean` (4)

- justified
  - opaque definition, interface named (`normalClosure`): `:9`
  - helper lemma not in Mathlib: `:51`
  - agreement note: `:152`
  - deferred translocation, reason still holds: the proof goes through
  `normal_comap` (`:114`, this file), and `Subgroup/Basic` imports
  `Subgroup/Ker`, not the other way (ROADMAP "Layout"): `:186`

### `Algebra/Group/Subgroup/Defs.lean` (6)

- reason gone
  - `:253` `normal_of_isMulCommutative` takes `[CommGroup G]`; Mathlib takes
  `[IsMulCommutative G]`. `IsMulCommutative` now exists
  (`Algebra/Group/Semigroup.lean:63`). No definition changes; only this lemma's
  hypothesis (no other uses: `git grep normal_of_isMulCommutative`).
- justified
  - `Submonoid`, `Subsemigroup` still not defined, so `Subgroup` cannot extend
  them: `:9`
  - agreement note: `:12`, `:122`, `:228`
  - interface lemma for an opaque definition: `:141`

### `Algebra/Group/Subgroup/Ker.lean` (1)

- justified
  - interface lemma for an opaque definition: `:197`

### `Algebra/Group/Subgroup/ZPowers.lean` (1)

- justified
  - Mathlib's anonymous-constructor form needs membership to unfold; here
  `zpowers` is opaque: `:50`

### `Algebra/Group/Subgroup/Lattice.lean` (10)

- justified
  - order structure built in layers (`OrderTop`, `OrderBot`, `SemilatticeInf`,
  `Max`, then `CompleteLattice` at `:278`) instead of Mathlib's single
  `GaloisInsertion.liftCompleteLattice`. `GaloisInsertion` exists
  (`Core/Order/GaloisConnection/Defs.lean:201`), `liftCompleteLattice` does not
  (`git grep liftCompleteLattice`: only this comment); the layering is also a
  design choice: `:11`, `:183`, `:283`
  - `closure` written as an explicit intersection behind the interface
  `mem_closure` (opaque, any construction): `:109`, `:122`
  - simpler `closure_induction` motive (Mathlib's dependent `p`), a recorded
  shape choice; nothing missing: `:153`
  - agreement note: `:189`, `:193`, `:260`
  - indexed `⨆` still absent ("Not here yet", `Core/Order/SetNotation.lean:8`),
  so `iSup_eq_closure` waits: `:274`

### `Algebra/Group/Units/Equiv.lean` (4)

- justified
  - agreement note (same name and statement; `_root_` placement in Mathlib,
  reopened namespace here): `:54`
  - `simps`-generated in Mathlib: `:67`, `:82`, `:96`

### `Algebra/GroupTheory/Coset.lean` (9)

- unclear
  - `:37`, `:45` `•` on sets is `Set.smulSet [Mul α] : SMul α (Set α)` (`:30`)
  and `Set.opSmulSet [Mul α] : SMul αᵐᵒᵖ (Set α)` (`:46`); Mathlib has one
  pointwise `SMul α (Set β)` for any `[SMul α β]`, fed by `Mul.toSMul` /
  `Mul.toSMulMulOpposite`. Since then `Group/Action` has `Group.toMulAction`
  and `Mul.toSMulMulOpposite` (`Algebra/Group/Action.lean:136`, `:153`), but
  only for groups, and `Coset.lean` does not import `Group/Action`; there is
  still no `Mul.toSMul` for a bare `Mul`. Fitting Mathlib changes the instance
  through which every coset `a • (H : Set G)` is defined.
  - `:308` `out_eq'` states `mk (Quotient.out a)` (Mathlib: `a.out`).
  `Quotient.out` now exists (`Core/Data/Quot.lean:118`); whether `a.out` would
  resolve on `G ⧸ H` was not checked (no build).
- justified
  - design choice, global pointwise `•` (no `scoped`): `:12`
  - helper lemma not in Mathlib: `:49`
  - source record: `:58`, `:159`, `:324`
  - name clash (`H` is the subgroup): `:263`

### `Algebra/GroupTheory/GroupAction.lean` (4)

- reason gone
  - `:115` the orbit as a type is written `{ b // b ∈ orbit G a }`
  (`orbitEquivQuotientStabilizer`, `:120`); Mathlib coerces `orbit G a` to a
  type. `CoeSort (Set α)` exists (`Core/Data/Set.lean:109`, older than this
  comment). Only the statement's surface changes, no definition.
- justified
  - `ConjAct` not built; the name `fixedPoints` matches Mathlib: `:97`
  - shape not in Mathlib; Mathlib's form needs `IsCancelSMul`, still absent:
  `:132`, `:136`

### `Algebra/GroupTheory/Out.lean` (6)

- justified
  - own definitions not in Mathlib (`Inn`, `Out`, `quotientCenterEquivInn`) and
  their interface: `:6`, `:20`, `:26`, `:39`, `:47`
  - Mathlib's statement is about `MulAut.conj.range`, which is what `Inn G` is
  defined as (`:22`): `:33`

### `Algebra/GroupTheory/Perm/Subgroup.lean` (1)

- justified
  - `Fintype` still absent (ROADMAP "Deferred stubs"): `:8`

### `Algebra/GroupTheory/QuotientGroup/Basic.lean` (2)

- justified
  - helper lemma not in Mathlib: `:51`
  - `h` explicit, as Mathlib's section `variable (h : N ≤ K)` also is: only
  where it is declared differs: `:136`

### `Algebra/GroupTheory/QuotientGroup/Defs.lean` (5)

- justified
  - agreement note (`G ⧸ H` placed as in Mathlib's `Coset/Defs`): `:8`
  - helper lemma; Mathlib's `lift` goes through `Con`, which does not exist
  here: `:183`
  - Mathlib's default arguments are built from `Subgroup.comap_id`, `map_id`,
  `comap_mono`, `comap_comap`; none of them exists yet (`git grep`): `:267`,
  `:276`, `:315`

### `Algebra/GroupTheory/Subgroup/Center.lean` (3)

- justified
  - helper lemma not in Mathlib: `:29`, `:78`
  - `FunLike` / `MonoidHomClass` still absent (ROADMAP "Deferred stubs"): `:58`

### `Algebra/Group/Pow.lean` (66): not swept

Not in Mathlib as a file. Each of its 66 comments is the Mathlib file its
declaration belongs to, so the file is already completely mapped; the split
waits on `DivInvMonoid` (ROADMAP "Layout: deferred translocations"). Not
counted in the totals.

### `Algebra/Opposites.lean` (1)

- reason gone (in part)
  - `:10` lists among "Not here" the instances `Nontrivial`, `Unique`,
  `DecidableEq` on `αᵐᵒᵖ`. `Nontrivial` now exists
  (`Core/Basic/Nontrivial/Defs.lean:12`) and `DecidableEq` is core's; `Unique`
  is still absent, and `AddOpposite` still waits on `to_additive`. Adding the
  instances changes no definition. The rest of the comment (`MulOpposite` as
  the structure itself, not a `def` over one) is a design choice with no
  blocker.

### `Algebra/Order/Monoid/Unbundled/Defs.lean` (1)

- justified
  - position record within the same Mathlib file: `:106`

### `Algebra/Quotient.lean` (1)

- justified
  - agreement note: `:15`

### `Algebra/Order/Monoid/Unbundled/Basic.lean` (32)

- reason gone (in part)
  - `:13` "Mathlib's `[IsMulCommutative α]` is `CommMagma` (or `CommMonoid`
  over `MulOneClass`) here". `IsMulCommutative` now exists
  (`Algebra/Group/Semigroup.lean:63`, added 2026-12-14). Mathlib's file uses it
  6 times and `CommMagma`/`CommMonoid` 0 times; this file uses
  `CommMagma`/`CommMonoid` 7 times. Fitting Mathlib changes only lemma
  hypotheses, no definition. The rest of the paragraph still holds: additive
  copies wait on `to_additive`, and `IsBotOneClass` and `cmp` are still absent
  (ROADMAP "Deferred stubs").
- justified
  - ℕ/ℤ instances given directly: `IsOrderedCancelAddMonoid` /
  `IsOrderedAddMonoid` still absent (they wait on `AddCommMonoid`,
  `Algebra/Order/Monoid/Defs.lean:13`): `:30`
  - Mathlib's `alias` command comes from Batteries; the v4.36.0 toolchain has
  none and the repo defines none, so the aliases are theorems. All targets were
  checked against Mathlib: `:420`, `:424`, `:428`, `:432`, `:436`, `:458`,
  `:462`, `:466`, `:470`, `:489`, `:493`, `:498`, `:502`, `:506`, `:525`,
  `:529`, `:534`, `:538`, `:542`, `:546`, `:550`, `:554`, `:558`, `:562`,
  `:566`, `:570`, `:574`, `:578`, `:582`
  - interface lemma for an opaque definition: `:817`

### `Core/Basic/ExistsUnique.lean` (2)

- justified
  - notation restricted to one identifier (Mathlib's general binders need its
  binder-predicate machinery); a recorded scope choice, no blocker named: `:10`
  - `My.ExistsUnique` for Mathlib's root one: whole library lives in `namespace
  My`: `:17`

### `Core/Basic/Finite/Defs.lean` (5)

- justified
  - agreement note (`Finite` as a `Prop`, `Fintype` the data version): `:8`,
  `:18`
  - named instance, Mathlib gets it through `Fintype`, still absent: `:39`
  - deferred translocation to `Data/Fintype/Card` ⇒ `Fintype`, still absent
  (ROADMAP "Layout"): `:45`
  - interface lemma for an opaque definition: `:102`

### `Core/Basic/SetLike/Basic.lean` (2)

- justified
  - source record: `:84`
  - agreement note (Mathlib's `PartialOrder.ofSetLike` is built the same way,
  `Mathlib/Basic/SetLike/Basic.lean:269`): `:116`

### `Core/Data/Int.lean` (2)

- justified
  - helper lemmas not in Mathlib: `:30`, `:35`

### `Core/Data/Int/Notation.lean` (1)

- justified
  - file-header source citation (written as a link, so the header filter missed
  it): `:5`

### `Core/Data/Nat/Notation.lean` (1)

- justified
  - file-header source citation (written as a link, so the header filter missed
  it): `:5`

### `Core/Data/Quot.lean` (4)

- justified
  - display-only difference (`↑s x y` vs `s x y`), nothing waited on: `:26`
  - interface lemma for an opaque definition: `:209`, `:218`
  - dot notation `q.out` would resolve in root `Quot`, not `My.Quot`
  (library-wide `namespace My`): `:247`

### `Core/Data/Set.lean` (9)

- justified
  - agreement note: `:59`, `:63`, `:104`, `:212`
  - deferred translocation, reason still holds: `Order/BooleanAlgebra/Set.lean`
  now exists, but it imports `Data/Set` and sets need their order first
  (ROADMAP "Layout"): `:123`
  - source record in a file holding `Data/Set/{Defs,Operations,Basic}`: `:131`,
  `:201`, `:265`, `:271`

### `Core/Data/Set/Disjoint.lean` (1)

- justified
  - file-header source citation (written as a link, so the header filter missed
  it): `:6`

### `Core/Data/Set/Function.lean` (1)

- justified
  - agreement note: `:76`

### `Core/Data/Set/Image.lean` (5)

- unclear
  - `:382` `range_comp` takes `ι : Type w` (Mathlib: `Sort*`), "as for
  `range`": `Set.range` itself takes its domain in `Type`
  (`Core/Data/Set.lean:224`, from the file's `variable`), while Mathlib's takes
  `ι : Sort*`. No reason is recorded and nothing missing explains it. Fitting
  Mathlib means changing the universe of `range`'s domain, which
  `rangeFactorization` and every `range` lemma share.
- justified
  - flattened layout: definitions in `Data/Set` (Mathlib
  `Data/Set/{Defs,Operations}`): `:6`
  - source record: `:114`, `:137`, `:148`

### `Core/Data/Set/Lattice.lean` (1)

- justified
  - deferred translocation, reason still holds: the layered order instances and
  `_eq_` lemmas come before the Boolean algebra (ROADMAP "Layout":
  `Data/Set/Lattice`): `:7`

### `Core/Logic/Equiv.lean` (4)

- justified
  - `@[ext]` / `simps` generate these in Mathlib: `:47`, `:322`, `:331`
  - more general than Mathlib (`Sort` instead of `Type*`); nothing waits on it:
  `:342`

### `Core/Logic/Equiv/Set.lean` (3)

- justified
  - `simps` / `simps!` generate these in Mathlib: `:83`, `:91`, `:99`

### `Core/Logic/Function.lean` (5)

- justified
  - interface lemma for an opaque definition: `:37`
  - source record in a file holding `Function/{Defs,Basic}`: `:43`, `:89`,
  `:109`
  - helper lemma not in Mathlib: `:149`

### `Core/Logic/Pairwise.lean` (3)

- justified
  - `on` (`Function.onFun`) still not defined; spelled out: `:9`
  - interface lemma for an opaque definition: `:12`, `:69`

### `Core/Logic/Relation.lean` (12)

- reason gone
  - `:77` `reflTransGen_swap` spells out `λ x y => r y x` (Mathlib:
  `Function.swap r`). `My.Function.swap` exists
  (`Core/Logic/Function.lean:23`). `Relation.lean` imports nothing, and
  `Logic/Function` does not import `Relation`, so there is no cycle. Only the
  statement changes.
  - `:149`, `:153` `Join.symm` / `Join.refl` are theorems (Mathlib: instances
  `Std.Symm (Join r)`, `Std.Refl (Join r)` from `[Std.Refl r]`). `Std.Symm` and
  `Std.Refl` are core classes (`Init/Core.lean:2439`, `:2454`, v4.36.0),
  already used in `Core/Logic/Pairwise.lean:59`, `:90` and
  `Algebra/Group/Commute.lean:50`. No definition changes. `Join.refl`'s
  explicit `hr` would become an instance argument.
- justified
  - opaque `def`s instead of inductives, `_def` interface (house policy):
  `:11`, `:15`
  - agreement note: `:60`
  - order on relations (`Pi` order) still absent (ROADMAP "Deferred stubs");
  stated as `∀ x y`: `:67`, `:84`, `:112`
  - `on` still not defined: `:72`
  - `ReflGen` still not defined: `:157`, `:164`

### `Core/Order/Antichain.lean` (6)

- justified
  - complement of a relation (`rᶜ`, a `Pi` `Compl` instance) still absent:
  `:12`, `:77`
  - interface lemma for an opaque definition: `:15`, `:89`
  - order on relations (`Pi` order) still absent: `:60`, `:98`

### `Core/Order/Atoms.lean` (3)

- justified
  - interface lemma for an opaque definition: `:16`
  - `to_dual` still absent (ROADMAP "Infrastructure"): `:53`, `:72`

### `Core/Order/Basic.lean` (1)

- justified
  - design: `<` comes with `Preorder` and the subtype order is lifted, so there
  is no separate `LT (Subtype p)`; nothing waited on: `:52`

### `Core/Order/BooleanAlgebra/Basic.lean` (1)

- unclear
  - `:8` the `\` lemmas are stated for `BooleanAlgebra` "which carries the
  `OrderBot` that `Disjoint` needs", instead of Mathlib's
  `GeneralizedBooleanAlgebra`. Here `GeneralizedBooleanAlgebra`
  (`Core/Order/BooleanAlgebra/Defs.lean:21`) extends `Bot` exactly as Mathlib's
  does. Mathlib then derives `OrderBot` by an instance,
  `GeneralizedBooleanAlgebra.toOrderBot`
  (`Mathlib/Order/BooleanAlgebra/Basic.lean:65`). That instance has no
  counterpart here, but nothing it needs is missing (`OrderBot` is at
  `Core/Order/BoundedOrder.lean:21`). Fitting Mathlib changes no definition; it
  adds one instance and weakens the lemmas' class. The rest of the paragraph
  ("Not here: `⇨`/`￢`, `Prod`, `Pi`, `OrderDual` instances") still holds.

### `Core/Order/BooleanAlgebra/Defs.lean` (9)

- justified
  - no `⇨` (Heyting algebras absent); `sdiff_eq` as a plain field follows from
  that: `:13`
  - source record in a file holding `BooleanAlgebra/{Defs,Basic}`: `:32`,
  `:79`, `:96`, `:180`
  - deferred translocation to `Order/Heyting/Basic` ⇒ Heyting algebras, still
  absent (ROADMAP "Layout"): `:60`, `:85`, `:106`, `:113`

### `Core/Order/Bounds/Basic.lean` (1)

- justified
  - `to_dual` still absent: duals written out: `:14`

### `Core/Order/Bounds/Defs.lean` (7)

- justified
  - `to_dual` still absent: `:8`
  - interface lemmas for opaque definitions; `OrderSupSet`/`OrderInfSet` still
  not defined: `:11`, `:70`, `:74`, `:78`, `:82`
  - agreement note (`SupSet` is in Mathlib's `Order/Bounds/Defs.lean:73` too):
  `:21`

### `Core/Order/CompleteLattice/Defs.lean` (2)

- unclear
  - `:14` `CompleteLattice`'s fields are the four inequalities, with `⊤`/`⊥`
  from `OrderTop`/`OrderBot`. Mathlib's class extends
  `CompleteSemilatticeSup`/`Inf` (fields through `IsLUB`/`IsGLB`) and
  `BoundedOrder`. The comment records no reason. `IsLUB`/`IsGLB`
  (`Core/Order/Bounds/Defs.lean`) and `BoundedOrder`
  (`Core/Order/BoundedOrder.lean:24`) exist; `CompleteSemilatticeSup`/`Inf` do
  not (see `:52`). Fitting Mathlib changes the fields of the class every
  `CompleteLattice` instance provides (sets, subgroups, setoids).
- justified
  - `CompleteSemilatticeSup`/`CompleteSemilatticeInf` still not defined: `:52`

### `Core/Order/Defs/LinearOrder.lean` (1)

- justified
  - fields without defaults; `maxDefault`, `minDefault`, `cmp` and `LinOrd` not
  here (`cmp` is listed in ROADMAP "Deferred stubs"); a recorded scope choice:
  `:7`

### `Core/Order/Defs/PartialOrder.lean` (2)

- justified
  - agreement note: `:43`
  - flattened placement (`WCovBy`, `CovBy`) with an opaque-definition
  interface: `:119`

### `Core/Order/Disjoint.lean` (3)

- justified
  - file-header source citation (written as a link, so the header filter missed
  it): `:5`
  - `to_dual` still absent: `Codisjoint` half written out: `:11`
  - source record (Mathlib section): `:187`

### `Core/Order/Hom/Basic.lean` (6)

- justified
  - `RelIso` still not defined (`git grep RelIso`: only this comment), so `≃o`
  is its own structure: `:12`
  - agreement note, with `OrderEmbedding`, `OrderHomClass` and the
  `Prod`/`Pi`/`OrderDual` instances still absent: `:16`
  - opaque instance, `le_def` its interface (Mathlib's `Preorder.lift` route
  named for reference): `:225`, `:229`
  - `simps`-generated in Mathlib: `:248`, `:269`

### `Core/Order/Interval/Set/Defs.lean` (1)

- justified
  - interface lemmas for opaque definitions: `:12`

### `Core/Order/Lattice.lean` (4)

- justified
  - design: the lattice classes extend core's `Max`/`Min` so that existing
  `⊔`/`⊓` instances plug in; nothing waited on: `:12`
  - Mathlib's `alias` comes from Batteries, which this repo does not have:
  `:114`, `:253`
  - agreement note (`DistribLattice.ofInfSupLe` is Mathlib's `abbrev`,
  `Mathlib/Order/Defs/Lattice.lean:297`): `:390`

### `Core/Order/Max.lean` (8)

- justified
  - agreement note (`isMax_def`, `:39`, uses Mathlib's `≤` spelling): `:9`
  - interface lemmas for opaque definitions: `:14`, `:57`, `:61`, `:65`
  - `to_dual` still absent: `:18`
  - deferred translocation to `Order/Defs/Unbundled`, still in `ShadowRealm/`
  (ROADMAP "Layout"): `:69`
  - Mathlib's name, which there comes from `to_dual`: `:80`

### `Core/Order/Minimal.lean` (3)

- unclear
  - `:13` "Mathlib's `[LE α]` lemmas take `[Preorder α]` here, since `Minimal`
  is defined on preorders". That is true of the code: `IsMax`, …, `Maximal`,
  `Minimal` sit under `variable … [Preorder α]` (`Core/Order/Max.lean:25`). But
  nothing missing explains that choice (`LE` is core's), and `Max.lean` itself
  has no departure comment for it. Fitting Mathlib changes the class of six
  definitions that `Order/Minimal`, `Order/Atoms` and their users depend on.
- justified
  - order on predicates (`Pi` order) still absent: `:53`, `:57`

### `Core/Order/Monotone/Defs.lean` (2)

- justified
  - interface lemmas for opaque definitions: `:29`, `:41`

### `Core/Order/Notation.lean` (1)

- justified
  - agreement note: `:7`

### `Core/Order/Setoid/Basic.lean` (7)

- reason gone (omission, not a wrong statement)
  - `:7` (header) and `:166` say that Mathlib's file also makes `Setoid α` a
  `CompleteLattice`, "not here". The comments still describe the code: there is
  no `CompleteLattice (Setoid α)` instance. What it would need now exists: the
  `CompleteLattice` class (`Core/Order/CompleteLattice/Defs.lean:22`, which
  imports only `BoundedOrder`, `Bounds/Defs`, `Data/Set`), `EqvGen`
  (`Core/Logic/Relation.lean`), and `PartialOrder (Setoid α)` (`:168`). Adding
  it changes no definition; it adds instances on top of the existing order.
- justified
  - helper lemmas not in Mathlib: `:53`, `:86`, `:125`
  - opaque `≤` on setoids, so `H` goes through `le_def`: `:174`
  - dot notation would resolve in root `Setoid`, not `My.Setoid`: `:202`

### `Core/Order/Setoid/Partition.lean` (5)

- justified
  - interface lemmas for opaque definitions: `:43`, `:55`, `:81`, `:135`
  - dot notation would resolve in root `Setoid`, not `My.Setoid`: `:114`

### `Core/SetTheory/Cardinal/Finite.lean` (1)

- justified
  - `Cardinal` not built; `Nat.card` defined from `Fin` with Mathlib's name,
  convention and interface: `:7`

### `Core/Topology/Basic.lean` (1)

- justified
  - file-header source citation (written as a link, so the header filter missed
  it): `:5`

### `Core/Topology/Closure.lean` (1)

- justified
  - file-header source citation (written as a link, so the header filter missed
  it): `:7`

### `Core/Topology/Continuous.lean` (2)

- justified
  - file-header source citation (written as a link, so the header filter missed
  it): `:7`
  - filters / `nhds` still absent (ROADMAP "Deferred stubs", "Decisions
  pending"): `:9`

### `Core/Topology/Defs/Basic.lean` (2)

- justified
  - file-header source citation (written as a link, so the header filter missed
  it): `:6`
  - agreement note (`IsClosed` is a class here too, `:56`; `Continuous` a
  structure as in Mathlib): `:12`

### `Core/Topology/Order.lean` (2)

- justified
  - file-header source citation (written as a link, so the header filter missed
  it): `:6`
  - complete lattice stated directly (no `liftCompleteLattice`, see
  `Algebra/Group/Subgroup/Lattice.lean`); `le_def` waits on the order on
  predicates (`Pi` order, still absent); induced/coinduced topologies still
  absent: `:16`

