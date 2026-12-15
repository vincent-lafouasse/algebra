# Roadmap

An index of what is in the library, what each piece needs, and where it leads.
Per-file proof counts live in `uv run scripts/check.py`; this file is about dependencies.

**Status:** ✓ proved · ◐ partly proved · ○ stubbed · · not in the repo yet

Files that are all stubs and that nothing imports wait in `ShadowRealm/` (same paths, not built);
their ○ entries below still apply.

**Prerequisites:** ⇒ *hard*: the statement or the proof cannot be written without it.
→ *soft*: motivation, an analogy or a shortcut; optional.

---

## The main line

| # | Milestone | Status | Where |
|---|---|---|---|
| 0 | Foundations: sets, functions, `Quot`, monoids and groups, homs, subgroups, cosets | ✓ | see below |
| 1 | **Noether 1**: `G ⧸ ker f ≃* range f` | ✓ | `QuotientGroup/Basic` |
| 2 | **Lagrange**: the order of a subgroup divides the order of the group | · | needs a cardinality layer |
| 3 | **Noether 2, 3**, correspondence theorem | ○ | `QuotientGroup/Basic` |
| 4 | **Zassenhaus → Schreier → Jordan–Hölder**: composition series are unique up to order and isomorphism | · | not in Mathlib for groups |
| 5 | Actions: orbit–stabilizer, Cayley | ○ | `GroupAction`, `ConjAct` |
| 6 | `Finset` and `∑` | · | `Core/Data/` |
| 7 | Class equation, Cauchy, p-groups, **Sylow** | · | |
| 8 | Permutations: cycles, **sign**, `Aₙ` simple for `n ≥ 5` | · | |
| 9 | Rings, ideals, quotient rings, CRT, PID/UFD | · | |
| 10 | Modules, bases, dimension, rank–nullity | · | |
| 11 | **Structure theorem over a PID**: finite abelian groups, Jordan form | · | |
| 12 | Polynomials, symmetric polynomials, field extensions and their degree, **Galois**, Abel–Ruffini | · | |
| 13 | Representations (optional): Schur's lemma, Maschke, Burnside's `pᵃqᵇ` | · | after 10 |
| 14 | Lie algebras (optional): solvable, nilpotent, **Engel**, **Lie's theorem**, Killing form, Cartan's criterion | · | after 10 |

Three branches after 1, independent of each other: **finite groups** 2 → 5 → 6 → 7 → 8, **series** 3 → 4, and **rings** 9 → 10 → 11 → 12. The rings branch needs only 1
and `to_additive`; it borrows per theorem: the correspondence for ideals (3), `∑` (6), Lagrange
for Euler (2), the class equation for Wedderburn (7), `Solvable` ○ and `A₅` (8) for Abel–Ruffini.

### 0. Foundations — what clears it

Done: `Set`, `Logic/Function`, `Logic/Equiv`, `Group/Semigroup`,
`Group/Monoid`, `Group/Basic`, `Group/Commute`, `Group/Hom`, `Group/Equiv`, `MinimalAxioms`,
`Subgroup/Defs`, `Subgroup/Ker`, `Coset`, `Set/Image`, `Data/Quot`, `Setoid/Basic`,
`Subgroup/Map`, `Order/Lattice`, `Order/BoundedOrder`, `Algebra/Opposites`,
`Order/Basic`, `SetLike/Basic`, `Group/Pow`, `Center`, `ExistsUnique`, `Logic/Equiv/Set`,
`Group/Units/Equiv`.

Live files in the same areas that belong elsewhere, so they don't hold 0 open:
- milestone 2: `Subgroup/ZPowers`, `Cardinal/Finite`, `Fin/Pigeonhole`
- milestone 3: `Subgroup/Lattice` (`closure`, `⊔`, the `CompleteLattice`; then derive `OrderTop`,
  `OrderBot`, `SemilatticeInf` from it)
- presentations (`FreeGroup`, `PresentedGroup`): `Subgroup/Basic` (`normalClosure`; its normal
  subgroups are done),
  `Logic/Relation` (`EqvGen`)
- the Order theme: `Set/Lattice`, `Order/SetNotation`, `BooleanAlgebra/Set`, `Order/Max`,
  `Order/Minimal`, `Order/Bounds/Defs`, `Order/Bounds/Basic`, `BooleanAlgebra/Basic`,
  `Order/Disjoint`, `Interval/Set/Defs`, `Logic/Pairwise`
- double cosets: `Group/Pointwise/Set`
- instances on `αᵐᵒᵖ` (`Algebra/Opposites`): `Basic/IsEmpty/Defs`, `Basic/Unique` (⇒
  `Basic/IsEmpty/Defs`, `ExistsUnique`, `Logic/Function`)
- no consumer yet: `Set/Function` (`MapsTo`, `InjOn`, `BijOn`), `Logic/Function/Conjugate`,
  `Setoid/Partition`

### 1. Noether 1 — hard prerequisites

- ⇒ `Subgroup.Normal`: `Normal.conj_mem'`, `MonoidHom.normal_ker` (`Subgroup/Defs`, `Subgroup/Basic`) ✓
- ⇒ `G ⧸ N` as a group: the instance, `mk'`, `ker_mk'` (`QuotientGroup/Defs`) ✓
  - ⇒ `G ⧸ H` as a set: `QuotientGroup.mk`, `eq`, `induction_on` (`Coset`) ✓
  - ⇒ `leftRel`, `leftRel_apply` (`Coset`) ✓
  - ⇒ `Quotient.map₂`, `Quotient.out` (`Core/Data/Quot`) ✓
  - ⇒ `Group.ofLeftAxioms` (`MinimalAxioms`) ✓
- ⇒ `rangeRestrict`, `ker`, `range` (`Subgroup/Ker`) ✓
- ⇒ `MulEquiv.ofBijective` (`Group/Equiv`) ✓
- → `Setoid.quotientKerEquivRange`, the same theorem for sets (`Core/Order/Setoid/Basic`) ✓

### 2. Lagrange — hard prerequisites

Independent of Noether: only the coset relation `leftRel` and `G ⧸ H` *as a set*, both in
`Coset` (✓), for any subgroup, normal or not.

- ⇒ a cardinality layer ○: `Nat.card` (`Core/SetTheory/Cardinal/Finite`), same name, `0`
  convention and interface as Mathlib's, but defined from `Fin` instead of `Cardinal`. `card_eq_of_equiv_fin`, `card_congr`, `card_prod`, …
  - ⇒ pigeonhole `Fin.equiv_iff_eq` (`Core/Data/Fin/Embedding`) ○
  - ⇒ `Finite`, `Infinite` (`Core/Basic/Finite/Defs`) ○
- ⇒ `groupEquivQuotientProdSubgroup : G ≃ (G ⧸ H) × H` (○)
  - ⇒ `Quotient.out` ✓, `Equiv.mulLeft` (`Group/Units/Equiv`) ✓
- ⇒ `zpowers`, `mem_zpowers_iff` (`Subgroup/ZPowers`) ○: for `orderOf` and cyclic groups
- Gives: `Subgroup.card_subgroup_dvd_card`, `index_mul_card`, `orderOf_dvd_card`.
- Right after, with little more:
  - **cyclic groups**: every cyclic group is ℤ or ℤ ⧸ nℤ, subgroups of cyclic groups are cyclic, the
    subgroups of ℤ ⧸ nℤ match the divisors of `n` (⇒ `zpowers`, ℤ ⧸ nℤ)
  - **Fermat, Euler, Wilson**: Lagrange in `(ℤ ⧸ nℤ)ˣ` (⇒ Units ·, an arithmetic layer: primes, gcd)
  - a subgroup of index 2 is normal

### 3. Noether 2, 3, correspondence — hard prerequisites

- ⇒ everything in 1
- ⇒ Noether 2: `subgroupOf` (`Subgroup/Map`) ✓, `normal_subgroupOf` (`Subgroup/Basic`) ✓,
  `mem_sup_of_normal_right` (`Subgroup/Pointwise`) ○
  - ⇒ `closure_induction` (`Subgroup/Lattice`) ○
- ⇒ Noether 3: `QuotientGroup.map`, `Normal.map` for surjective homs, `map`/`comap` (`Subgroup/Map`) ◐
- ⇒ correspondence: `comap`, `≃o` (`Core/Order/Hom/Basic`), `Set.Ici` (`Core/Order/Interval/Set/Defs`) ○
- → the diamond isomorphism (`Core/Order/ModularLattice`) ○: Noether 2 read in the lattice of subgroups
- → `Subgroup.gc_map_comap` (`Subgroup/Map`) ✓

### 4. Zassenhaus, Schreier, Jordan–Hölder — hard prerequisites

Not in Mathlib for groups: `Order/JordanHolder.lean` proves it for an abstract lattice, and the
subgroup instance is a TODO.

- ⇒ 3: **Zassenhaus** (two applications of Noether 2) ⇒ **Schreier refinement** ⇒
  **Jordan–Hölder** (⇒ `IsSimpleGroup` ✓)
- ⇒ subnormal series and their equivalence (·)
- → the lattice route: `Core/Order/ModularLattice` ○, or Ω-groups (see Decisions pending)
- No cardinality layer needed.

### 5–14. Later

- 5: Burnside's lemma, Poincaré.
- 6: `List`, `Multiset`, `Finset`, `∑`/`∏`.
- 7: the N/C theorem, the class equation, Cauchy (McKay's proof: `ℤ/p` rotating tuples), **Sylow
  I–III** (also via `GLₙ(𝔽_p)` and its unitriangular Sylow), Frattini, finite nilpotent groups;
  groups of order `pq`, `pq²` (⇒ `⋊`).
- 8: cycles, `Perm.sign` (⇒ Units `Mˣ`), `A₅` simple, `Aₙ` simple for n ≥ 5; **Frobenius–Zolotarev**
  (`(a/p)` = sign of `x ↦ ax`; ⇒ `ZMod p`); `Aut(Sₙ) = Sₙ` except the outer automorphism of `S₆`;
  rotations of the cube ≅ `S₄`, of the tetrahedron ≅ `A₄`.
- 9: `Ring`, `Ideal`, `ZMod`, Euclidean domains, PID, UFD; **Wedderburn's little theorem**, Gauss,
  Eisenstein, **Hilbert's basis theorem**; sums of two squares (`ℤ[i]`); cyclotomic polynomials
  (irreducible over ℚ; weak Dirichlet); Kronecker (roots of modulus 1); Chevalley–Warning.
  - ⇒ the hom hierarchy (`Algebra/Group/Hom/Defs`) ·: `OneHom`, `MulHom` (non-unital, for
    `NonUnitalRingHom`), `MonoidHom` built from both; the classes `OneHomClass`, `MulHomClass`,
    `MonoidHomClass` over `FunLike`, so that `map_mul` is stated once for every kind of hom. After
    `to_additive` (`ZeroHom`, `AddHom` come with it).
- 10–11: **Cayley–Hamilton**, Smith normal form, Dunford decomposition, `|GLₙ(𝔽_q)|`, counting
  diagonalisable matrices over `𝔽_q`.
- 10 → 12: the degree of an extension, the **tower law**.
- 9 → 12: symmetric polynomials and their **fundamental theorem**, Vieta, Newton's identities.
- 12: the **Galois correspondence**, **finite fields**, the **primitive element theorem**,
  constructibility, the **fundamental theorem of algebra** (Artin); counting irreducible
  polynomials over `𝔽_q` (Möbius), Berlekamp; rational functions `K(X)`
  (the fraction field, one construction with ℚ from ℤ), **partial fractions**, **Lüroth**
  (optional).
- 13: representation theory: `Representation k G V := G →* (V →ₗ[k] V)`, Schur, **Maschke**
  (⇒ `|G|` invertible in `k`, division), **Burnside's `pᵃqᵇ`**. Characters: `χ(g) = tr ρ(g)`,
  class functions, **orthonormality** (`char_orthonormal`; ⇒ `k` algebraically closed, char 0),
  #irreducibles = #conjugacy classes, `Σ (dim)² = |G|` (⇒ 6); the character table of `S₄`;
  Molien's theorem; Burnside: finite exponent in `GLₙ(ℂ)` ⇒ finite. → point groups, molecule
  symmetry (`Applications`). Compact groups (`SO(3)`, `SU(2)`): `Σ` becomes the Haar integral
  (Peter–Weyl) ⇒ measure theory, the analysis library; their finite-dimensional representations
  stay reachable through `sl₂` (14). Duality of finite abelian groups: `Ĝ = G →* S¹` (or `μₙ`),
  `Ĝ ≅ G`, `G ≅ Ĝ̂` canonically. General Pontryagin duality (`PontryaginDual`) ⇒ Haar measure, the
  analysis library.
- 12 →: profinite groups, infinite Galois theory (the Krull topology, open subgroups of finite
  index) ⇒ topology (Set theory and topology, below).
- 14: **Engel**, **Lie**, Cartan's criterion. Out of scope for `Algebra`: limits,
  ε proofs, analytic differentiation (Lie groups); formal derivatives stay. ℝ lives in `Core`.
  Earlier entry, ⇒ 9 only: `LieRing` (no scalars), `LieAlgebra` over a commutative ring, every
  ring a Lie ring (`LieRing.ofAssociativeRing`). From groups: Hall–Witt ↔ Jacobi; the Lie ring of
  the lower central series (Lazard) (⇒ `Commutator`, nilpotent groups).
- Off the main line: **Nielsen–Schreier**, **Schur–Zassenhaus**.

---

## Track: Galois light

The group theory of Galois's letter to Chevalier (29 May 1832, `Galois1832lettre`), in its order,
without fields. It cuts across 0 → 1 → 2 → 4 → 8; it stops before "solvable by radicals ⇔
solvable group", which is Galois proper (12).

1. **Two decompositions** of `G` by `H`, into left and into right cosets, each a partition.
   - ⇒ `leftRel`, `rightRel`, `eq_class_eq_leftCoset` ✓ (`Coset`); right cosets `op a • H` ○
   - ⇒ classes are a partition: `Setoid.isPartition_classes` ○ (`Core/Order/Setoid/Partition`)
2. **Décomposition propre ⇔ normal**: `normal_iff_eq_cosets` ○ (`Coset`). ⇒ 1, `Normal` ✓.
3. **The group of the cosets**: `G ⧸ N` ✓ (`QuotientGroup/Defs`).
4. **Counting**: `M` cosets of `N` elements, `|G| = M · N`: Lagrange (2).
   - ⇒ the cardinality layer ○ (`Nat.card`), pigeonhole `Fin.le_of_injective` ○
5. **Successive proper decompositions**: subnormal series · (4); no Jordan–Hölder needed.
6. **Indecomposable groups**: simple groups, `IsSimpleGroup` ✓ (`Simple`). Galois: the smallest
   one of non-prime order has 5·4·3 elements: **`A₅` simple** (`alternatingGroup.isSimpleGroup_five`).
   - ⇒ `Perm` ◐ (`End`), `sign`, `alternatingGroup`, cycle types · (8)
   - → "the smallest" needs Sylow (7): stretch
7. **Solvable groups**: `IsSolvable` ○ (`Solvable`); `S₄` solvable, **`S₅` not**
   (`Equiv.Perm.not_isSolvable_fin_5`). ⇒ 6. Via subnormal series with abelian factors, so no
   `closure`; → Mathlib's `derivedSeries` (⇒ `⁅H, K⁆` ⇒ `closure`).

## Track: linear algebra fast

Straight to vector spaces and characters, skipping group theory in width (2–5, 7–8, the Rubik's
cube; actions come back as representations). Built on the partly proved 0–4 layer.
No ℝ on the path: characters over `[Field k] [IsAlgClosed k] [CharZero k]`; ℝ stays a `Core`
branch.

1. **`to_additive`** · (Infrastructure): modules are additive groups.
2. **`Finset`, `∑`** · (6).
3. **Rings, fields**: definitions and basic lemmas only (9 minus ideals, PID, UFD). ⇒ 1.
4. **Modules, vector spaces**: submodules, linear maps `→ₗ`, quotients (10). ⇒ 3, `G ⧸ N` ✓.
5. **Finite dimension**: span, linear independence, bases, invariance of dimension (Steinitz). ⇒ 2, 4.
6. **Matrices, trace**: `tr(AB) = tr(BA)`, basis independence. ⇒ 5.
7. **Polynomials, eigenvalues**: an endomorphism over an algebraically closed field has an
   eigenvalue (minimal polynomial). ⇒ 3, 5. Shared with Galois (12).
8. **Representations, characters** (13): Schur, Maschke, orthonormality. ⇒ 6, 7, division.
   → point groups, molecule symmetry (`Applications`).

Then, for QM and LCAO: **bilinear and sesquilinear forms** (`LinearMap.BilinForm`,
`QuadraticForm`, `Matrix.PosDef`, `Matrix.IsHermitian`, orthogonality), over any ordered field,
no norm. ⇒ 5, 6.

---

## Themes

### Quotients

```
Quot (core) ─┬─ Core/Data/Quot ✓ ── Setoid.ker ✓ ── leftRel ✓ ── G ⧸ N ✓ ── Noether 1 ✓
             │                                                      ├── Abelianization ○
             │                                                      ├── PresentedGroup ○
             │                                                      └── Solvable (quotients) ○
             └─ Core/Logic/Relation ○ (EqvGen) ── FreeGroup ○ ── PresentedGroup ○
Setoid.ker ── DoubleCoset.setoid ○
Setoid ── classes ⇄ partitions (Core/Order/Setoid/Partition) ○ ⇐ ∃! (Core/Basic/ExistsUnique) ✓
```

- `Core/Data/Quot` ⇒ `Core/Logic/Relation` (`Quot.eq` is stated with `EqvGen`).
- `FreeGroup/Basic`: ⇒ `Relation` (`ReflTransGen`, `Join`). `of_injective` ⇒ `church_rosser`.
  → `FreeGroup/Reduce` (unique reduced words).
- `PresentedGroup`: ⇒ `FreeGroup`, `normalClosure` (`Subgroup/Basic`), `QuotientGroup.lift`.
- `Setoid/Partition`: ⇒ `∃!` ✓, `Set.Nonempty` ✓. → the textbook Lagrange ("the cosets partition
  `G`"); the repo's route is the bijection `G ≃ (G ⧸ H) × H`.
- `DoubleCoset`: ⇒ `Setoid.ker` ✓, `s * t` (`Group/Pointwise/Set`) ○, `Disjoint` (`Core/Order/Disjoint`) ○.

### Order

```
PartialOrder ─ Monotone ─ GaloisConnection ─┬─ GaloisInsertion ─ Subgroup.gi ○
     │                                       └─ ClosureOperator ○
     ├─ OrderTop, OrderBot ✓ ─ Disjoint, Codisjoint ○ (⇒ BooleanAlgebra)
     ├─ Lattice ─┬─ DistribLattice ─ BooleanAlgebra ─ Set α
     │           ├─ IsModularLattice ○ (diamond isomorphism)
     │           └─ CompleteLattice ─ Knaster–Tarski ○ (lfp, gfp)
     ├─ OrderHom (→o) ○, OrderIso (≃o), Icc, Ici
     └─ bounds, IsMax, Maximal ○ ─┬─ IsChain ─ Zorn ○
                                  └─ IsAntichain ○
```

- Done ✓: `PartialOrder`, `Lattice`, `BoundedOrder` (`OrderTop`, `OrderBot`), `Setoid/Basic`. The rest is ○.
- `ClosureOperator` ⇒ `OrderHom`, `GaloisConnection`.
- `FixedPoints` ⇒ `CompleteLattice` (instance stubs), `OrderHom`, bounds.
  → `Core/Logic/SchroederBernstein` (Mathlib proves Schröder–Bernstein with `lfp`).
- `Zorn` ⇒ bounds, `IsMax`, `Set.Pairwise`, `Classical.choice`. Needed later (hard) by: every vector
  space has a basis, Krull (maximal ideals exist), existence of algebraic closures.
- `ModularLattice` ⇒ `Lattice`, `Icc`, `≃o`.
- Boolean algebras, beyond `BooleanAlgebra/Defs` ○ (complements, De Morgan):
  - Heyting algebras (`⇨`) ○, `GeneralizedBooleanAlgebra` (`\` without `⊤`) ○
  - symmetric difference `∆`: `(Set α, ∆)` is an abelian group ·
  - Boolean rings ⇄ Boolean algebras · (⇒ 9)
  - atoms; finite Boolean algebras are power sets of their atoms · (⇒ cardinality layer)
  - Stone's representation theorem · (⇒ ultrafilters, Zorn)
- `LinearOrder` ○; `Nat` and `Int` as `My.LinearOrder`s ○: ⇒ `Monotone`/`Antitone` over `ℕ` (`derivedSeries_antitone`).
- Unbundled monotonicity (`MulLeftMono`, `MulLeftReflectLE`, …; additive copies; ℕ, ℤ) ○, its
  lemmas (`Algebra/Order/Monoid/Unbundled/Basic`: strict and mixed forms, `min`/`max`,
  `MulLECancellable`) ○. `IsOrderedMonoid`, `IsOrderedCancelMonoid` (`Algebra/Order/Monoid/Defs`) ○. ℕ and ℤ are ordered *additive* monoids ⇒ `IsOrderedAddMonoid`, `AddCommMonoid` (⇒ `to_additive`).
- With zero, ⇒ `Zero` (with addition): `MulZeroClass` → `SemigroupWithZero`, `MulZeroOneClass` → `MonoidWithZero` → `GroupWithZero` (`Algebra/GroupWithZero/Defs`) ·; sign-guarded monotonicity `PosMulMono` and siblings (`Algebra/Order/GroupWithZero`) ·. `AddMonoidWithOne` (`natCast`) ⇒ `AddMonoid` ·.
- `<` ○ (a `Preorder` field, `lt_iff_le_not_ge`) ⇒ the covering relation `⋖` (`Order/Cover`, Hasse
  edges) ○, atoms and simple orders (`Order/Atoms`; minimal and maximal subgroups) ○,
  well-foundedness, strict orders.
- Further order theory, leaves:
  - `Antisymmetrization` (preorder → partial order) ○, Szpilrajn (`Order/Extension/Linear`) ○
    (⇒ Zorn, unbundled `IsPartialOrder` ○; the bundled `LinearExtension` ⇒ `LinearOrder`),
    Dedekind–MacNeille (`Order/Completion`, `Order/Concept`) ○ (universal property ⇒ `↪o`);
    Birkhoff representation ○ (lower sets, `SupIrred` ○; powerset embedding ⇒ `↪o`, `Finset`),
    Bourbaki–Witt ○, Teichmüller–Tukey ○, `SuccPred` ○, graded orders ○
  - `OmegaCompletePartialOrder` ○, Kleene's fixed-point theorem ○
    (`fixedPoints.lfp_eq_sSup_iterate`). The Scott topology (`Topology/Order/ScottTopology`) ⇒
    topology ·
  - Kleene algebras (`Algebra/Order/Kleene`: `IdemSemiring`, `KStar`, `KleeneAlgebra`) ⇒
    `Semiring` (9), `SemilatticeSup`, `OrderBot` ·. Leads to regular languages and automata.
  - Cantor's back-and-forth (⇒ ℚ, countability), Kőnig's lemma, well-quasi-orders (Higman,
    Kruskal), height and Krull dimension, order ideals and filters (Rasiowa–Sikorski), circular
    orders ·
  - not in Mathlib: interval orders, semiorders (no `2 + 2`, no `3 + 1`), Fishburn ○; Dilworth, Mirsky ·

### Constructions of groups

| Construction | File | Status | Hard prerequisites |
|---|---|---|---|
| `G × H` | `Group/Prod` | ○ | — |
| `∀ i, f i` | `Group/Pi` | ○ | — |
| `Gᵐᵒᵖ` | `Group/Opposite` | ○ | `Algebra/Opposites` (the type) |
| `Multiplicative α` | `Group/TypeTags/Basic` | ○ | — |
| `Perm α`, `MulAut G` | `Group/End` | ◐ | `Equiv`, `MulEquiv` |
| `Mˣ` | `Group/Units/Defs` | ○ | — (needed by `Perm.sign`, `(ℤ ⧸ nℤ)ˣ`, Euler) |
| `N ⋊[φ] G` | `GroupTheory/SemidirectProduct` | ○ | `MulAut` (`End`), `MulAut.conj` |
| `G ⧸ N` | `QuotientGroup/` | ◐ | see milestone 1 |
| `Gᵃᵇ` | `GroupTheory/Abelianization` | ○ | `commutator G`, `QuotientGroup.lift` |
| `FreeGroup α` | `GroupTheory/FreeGroup/` | ○ | `Relation` |
| `⟨α \| rels⟩` | `GroupTheory/PresentedGroup` | ○ | `FreeGroup`, `normalClosure` |
| dihedral, `ℤ ⧸ nℤ` | · | · | ⇒ `ℤ ⧸ nℤ` (as a quotient, or `Fin n` by cases like `ZMod`); → `⋊` or a presentation |

### Inside a group

| Topic | File | Status | Hard prerequisites |
|---|---|---|---|
| one-step subgroup test `ofDiv` | `Subgroup/Defs` | ✓ | `Set.Nonempty`; → shortens `⊥`, `⊤`, `⊓` (`Subgroup/Lattice`) |
| `sInf`, `closure`, `⊔`, complete lattice | `Subgroup/Lattice` | ○ | `sInf` ⇒ `closure` ⇒ `⊔`; soft for the Galois track (→ derived series, "generated by") |
| `Subgroup.gi` | `Subgroup/Lattice` | ○ | `GaloisInsertion`, `closure_le`, `closure_eq` |
| `Normal` | `Subgroup/Defs`, `Subgroup/Basic` | ◐ | `normal_iff_map_conj_eq` ⇒ `normal_iff_map_conj_le` ○, `mem_map_equiv` ○ (`Subgroup/Map`), `MulAut.conj_symm_apply` ✓ |
| `normalClosure` | `Subgroup/Basic` | ○ | `closure`, `Normal` |
| `H * N`, `H ⊔ N` with `N` normal | `Subgroup/Pointwise` | ○ | `s * t`, `closure_induction`, `Normal` |
| center | `GroupTheory/Subgroup/Center` | ✓ | `Commute`, `MulAut.conj` |
| centralizer | `GroupTheory/Subgroup/Centralizer` | ○ | — |
| conjugacy classes | `Group/Conj` | ◐ | `MulAut.conj` |
| `⁅g, h⁆`, `⁅H, K⁆`, `G'` | `GroupTheory/Commutator` | ○ | `closure`, `Normal`, `map`, `centralizer`, `center` |
| simple groups | `GroupTheory/Subgroup/Simple` | ✓ | `Normal`, `Nontrivial` |
| solvable groups | `GroupTheory/Solvable` | ○ | `⁅H, K⁆`, `map`, `G ⧸ N` (quotient instance), `Simple` |
| right cosets `op a • H`; normal iff left and right cosets agree (Galois's *décomposition propre*) | `GroupTheory/Coset` | ○ | `MulOpposite` (`Group/Opposite`), `Normal` |
| double cosets | `GroupTheory/DoubleCoset` | ○ | see Quotients |
| exactness ○, short exact sequences, split ⇔ `⋊` · | `Exact/Basic` | ○ | Noether 1, `⋊` |
| `Inn G`, `Out G` | `GroupTheory/Out` | ○ | `MulAut.conj`, `center`, Noether 1 |

### Actions

- `Group/Action` (○): `MulAction`, `toPerm`, `toPermHom`. `GroupTheory/GroupAction` (○): orbits,
  stabilizers, `orbitRel`. `Subgroup/Actions` (○), `Perm/Subgroup` (○): Cayley.
  - ⇒ `Perm α` group (`End`), `Setoid` ✓. Orbit–stabilizer as a bijection ⇒ `G ⧸ stabilizer` (milestone 1).
  - Counting versions ⇒ the cardinality layer (milestone 2), and the class equation ⇒ `∑` (milestone 6).
- `ConjAct` (○): conjugation as an action. ⇒ `GroupAction`, `centralizer`.

---

## Side quests

Applications (puzzles, chemistry, physics, the Rubik's cube, point groups) have their own
roadmap: [`Applications/README.md`](Applications/README.md).

### ℤ → ℚ → ℝ (hefty)

Construct each number system as a quotient, then make it an algebraic structure. Core's `Int`
and `Rat` stay the library's ℤ and ℚ; each construction ends in `≃` with core's type.

- **Stage 1, construction** (⇒ `Quot`, `Setoid` ✓): ℤ from `ℕ × ℕ`, ℚ from fractions, ℝ from
  Cauchy sequences of ℚ (Mathlib's choice; Dedekind cuts are the alternative).
- **Stage 2a, groups** (can start anytime): the subgroups of `(ℤ, +)` are the `nℤ`; `ℚ ⧸ ℤ`;
  `(ℚ>0, ·)` is free abelian on the primes; a subgroup of `(ℝ, +)` is cyclic or dense.
- **Stage 2b, rings and fields** (⇒ 9): ℝ is a **complete** ordered field, and **any two complete
  ordered fields are isomorphic**; then ℂ, and the fundamental theorem of algebra (12).

The Tao repo builds its own ℝ; a link between the two is optional.

### Down to magmas

Mirroring Bourbaki (Algèbre I, ch. 1) as much as Mathlib. Done ✓: `Regular/Defs`,
`Group/Semigroup` (`Semigroup`, `CommMagma`, cancellation mixins), `Group/Monoid` (`MulOneClass`,
`Monoid` on top, cancel monoids), `Group.toCancelMonoid`, `Group/Quasigroup`
(`Quasigroup`, `Loop`, `Group.toLoop`, `Group.ofLoop`; not in Mathlib). Stubbed ○:
`RightCancelMonoid.groupOfFinite` (⇒ `Finite.surjective_of_injective` ○ ⇒ pigeonhole
`Fin.le_of_injective` ○). Low priority, in `ShadowRealm/`: extensionality of every class up to
`CommGroup`, loops included (`Group/Ext` ○), and the division classes `InvolutiveInv`,
`DivInvMonoid`, `DivisionMonoid`, `DivisionCommMonoid` (`Group/Division` ○; ⇒ the
"`npow`, `zpow`, `div` as fields" decision). Then: lower existing theorems to their minimal class
(the group cancellation lemmas in `Group/Basic` first). Not yet: **general associativity**,
`FreeMagma`, the **Grothendieck group** (→ ℤ → ℚ → ℝ), `GroupWithZero`.

### Anticommutation (low priority)

Groups: `ab = z·ba` for a central `z` of order 2; `QuaternionGroup` ·, Pauli group ·,
extraspecial 2-groups · (commutation as a symplectic form on `G ⧸ Z(G)` over `𝔽₂`).
- ⇒ `center` ✓, `Commutator`, `ℤ ⧸ nℤ`.

Rings: anticommutator `ab + ba`, `CliffordAlgebra` ·, exterior algebra ·, Jordan algebras
(`IsCommJordan`) ·. No `Anticommute` in Mathlib.
- ⇒ rings, quotients by ideals; → linear algebra.

### Set theory

**Schröder–Bernstein** ○ (`Core/Logic/SchroederBernstein`); **Cantor's theorem** (→ Lawvere's
fixed-point theorem); countability (`ℕ × ℕ ≃ ℕ`, ℚ countable, **ℝ uncountable**); **Zermelo's
well-ordering theorem** (⇒ Zorn).

**Topology** (in `Core`; set theory and order, no ε): `TopologicalSpace` as open sets ○
(`Core/Topology/Defs/Basic` ⇒ `⋃₀` in `Core/Order/SetNotation`), interior and closure ○
(`Core/Topology/Closure`), continuity ○ (`Core/Topology/Continuous`), the
lattice of topologies and the discrete topology ○ (`Core/Topology/Order`), compactness (finite subcovers), topological groups. A cap of
`Core`: beyond it is the analysis library. Filters and limits: see Decisions pending. "Discrete subgroups of ℝⁿ are lattices" ⇒ ℝ's metric; crystallography
avoids it with algebraic lattices (`Applications`).

**Metric tower** (in `Core`, ⇒ ℝ): Mathlib builds it bottom-up, `TopologicalSpace` →
`UniformSpace` → `MetricSpace` → `NormedAddCommGroup` → `NormedSpace` → `InnerProductSpace`
(over `RCLike`). The norm forces ℝ (`√⟨x, x⟩`); the algebraic forms of the fast track do not.

---

## Infrastructure (meta-Lean)

### `to_additive`, `to_dual`, `to_set_notation`

- **`to_additive`** (·): halves every additive copy. Needed in practice before rings. `/` and
  `div` lemmas wait for it. Lives in `Base`. Scope, in order: translate a theorem's `Expr`s through a
  constant dictionary and `addDecl` it; generate names (`mul_one` → `add_zero`, plus overrides);
  the attribute and a persistent environment extension; argument reorders (`x ^ n` ↔ `n • x`);
  classes and structures (`AddMonoid` from `Monoid`); constants left untranslated.
  - ⇒ `DivInvMonoid` ·, then `Group/Pow` is split into Mathlib's files (`Group/Monoid`,
    `…/DivInvMonoid`, `…/Basic`, `…/Commute/Defs`, `…/Commute/Basic`), as its comments record.
- **`to_dual`** (·): Mathlib's order-duality twin of `to_additive` (same machinery): `sup` ↔ `inf`,
  `⊤` ↔ `⊥`, `≤` flipped (a reorder on `LE.le`). Names mostly given explicitly
  (`le_sup_left` ↔ `inf_le_left`), plus self-dual and existing pairs. Alternative without
  metaprogramming: `OrderDual`. The `inf`/`bot` halves are proved by hand.
- **`to_set_notation`** (·): Mathlib's `Tactic/SetNotationForOrder.lean`. On a type tagged
  `@[use_set_notation_for_order]` (`Set`), `⊆` elaborates to `≤` and `≤` prints as `⊆`; the
  attribute then names the `⊆` version of an order lemma (`le_of_eq` → `subset_of_eq`, `Eq.le` →
  `Eq.subset`, `le_trans` → `subset_trans`). Here `⊆` is its own relation, equal to `≤` by
  definition, so the order lemmas apply to sets as they are.

### Normalisation tactics

Each in the library of the classes it handles, at Mathlib's `Tactic/` path (`Algebra/Tactic/Group.lean`);
`Base` only for what imports nothing but Lean. Mathlib's names:
- `group`: equalities in groups, exponents included (⇒ `zpow` ✓; Mathlib normalises the
  exponents with `ring`). Next: a `macro` over a `register_simp_attr` set
- `abel`: commutative additive monoids and groups (⇒ `to_additive`, `nsmul`/`zsmul`)
- `ring` (⇒ milestone 9), `noncomm_ring`; later `field_simp`
- `push_neg`: negations through quantifiers (→ Order, the Tao repo)
- `gcongr`: monotonicity side goals, `a + c ≤ b + d` from `a ≤ b`, `c ≤ d` (→ the Tao repo)

Core already has `ac_rfl` (used for `⊔`, `⊓`, `*`), `omega` and `grind` (commutative rings and
linear arithmetic, through `Lean.Grind.CommRing` instances).

Not implementing: `ext`, `linarith` (core's `grind_linarith` and `lia` cover it: `grind` restricted to one solver, no e-matching). Bare `grind` is avoided, like unconstrained `simp`.

### Linters

- **`multiGoal`** (·): Mathlib's `Tactic/Linter/Multigoal.lean` (`linter.style.multiGoal`), flags
  a tactic run while several goals are open. Imports only Lean, so `Base` for now; meant to be
  extracted whole into a repository of its own.

### The dependency graph

Module level: Detective, `lake exe detective` ◐ (`Tools/Detective`, its own traversal of the
`.olean` headers), the import graph of `Core` and `Algebra` as DOT (`scripts/deps.sh`). Next:
transitive reduction. Later: hard error on a missing build, warning on a stale one.

Constant level: walk the elaborated proof terms for the DAG of which declarations each proof uses.
Edges from statements vs from proofs; the cone of a theorem coloured by `check.py` status; dead
ends (lemmas with no dependents); subgraph queries and an interactive viewer.

Reference: the toolchain's Lean source (`Environment.lean`: `readModuleData`, `importModules`;
`Util/FoldConsts`, `Util/CollectAxioms`).

### Documentation

doc-gen4 (·, a dependency). Until then, `scripts/api.py` feeds an ad hoc viewer
in `api/`.

---

## Deferred stubs: missing infrastructure

Mathlib statements skipped until what they are about exists here.

- `to_additive` (Infrastructure): additive copies, `/` and `div` lemmas.
- `Finset`, `Fintype`, `ENat` ⇒ `Data/Fintype/*`, `SetTheory/Cardinal/Finite` (`Nat.card`),
  `Set.Finite.isOpen_sInter`.
- `Option` ⇒ `Equiv.optionCongr` and friends.
- `Nat.iterate` (`f^[n]`) ⇒ `Function.Commute.iterate_*`, `Perm` powers as iterates.
- `insert`, `{a, b}` on sets ⇒ the `Set.insert` and pair lemmas.
- Indexed `⋃ i`, `⋂ i` ⇒ `Set.iUnion` lemmas, `isOpen_iUnion` and the like.
- `Pi` and `Prod` orders ⇒ `r ≤ p` on relations (`Relation`, `Setoid` stubs state it as
  `∀ x y`), monotone families.
- `Pi` instances (`1`, `*` on functions) ⇒ `MulExact.comp_eq_one` as `g.comp f = 1` (stated
  pointwise).
- `OneHom`, `MulHom`, `MonoidHomClass` ⇒ hom lemmas over `[FunLike F G H]` (stated for `→*`).
- Filters, `nhds` (see Decisions pending) ⇒ neighbourhood forms of `Topology/*`.
- `TopologicalSpace.induced`, `coinduced` ⇒ subspace and quotient topologies, `IsInducing`.
- Modules (linear algebra track) ⇒ the `LinearMap` half of `Algebra/Exact/Basic`.
- `IsTrans` (`Order/Defs/Unbundled`, in `ShadowRealm/`) ⇒ the `[IsTrans N r]` lemmas of
  `Monoid/Unbundled/Defs`.
- `IsBotOneClass` (`Algebra/Order/IsBotOne`) ⇒ `one_lt_mul_of_left` and its siblings.
- `cmp` on `My.LinearOrder` ⇒ `cmp_mul_left`, `cmp_mul_right`.
- `DivInvMonoid` ⇒ `MulOpposite.op_zpow`, `unop_zpow` over `[DivInvMonoid α]` (stated for
  `[Group α]`).

## Layout: deferred translocations

Files mirror Mathlib paths. Flattening (`…/X/*.lean` into `…/X.lean`) is allowed; content at a
path Mathlib does not give it is not. These wait until the target module is in scope:

- `Algebra/Group/Pow` → `Group/Monoid`, `…/DivInvMonoid`, `…/Basic`, `…/Commute/*` ⇒
  `DivInvMonoid` (see `to_additive`).
- `Order/BooleanAlgebra/Defs`: `disjoint_compl_left`/`_right` and the other Heyting lemmas →
  `Order/Heyting/Basic` ⇒ Heyting algebras.
- `Basic/Finite/Defs`: `Finite.surjective_of_injective` → `Data/Fintype/Card` ⇒ `Fintype`.
- `Algebra/Group/Defs`: `RightCancelMonoid.groupOfFinite` → `GroupTheory/OrderOfElement` ⇒
  `orderOf` (milestone 2).
- `Data/Set`: `PartialOrder (Set α)`; Mathlib derives it from `Set.instBooleanAlgebra`
  (`Order/BooleanAlgebra/Set`), which sets need long before their Boolean algebra.
- `Algebra/Group/Basic`: `conj_mul`, `conj_inv`, `conj_injective` → `Group/Conj`. Import cycle:
  `Group/End` (`MulAut.conj`) uses them and `Group/Conj` imports `Group/End`.
- `Order/Max`: `Maximal`, `Minimal`, `Minimal.prop`, `Minimal.le_of_le` and duals →
  `Order/Defs/Unbundled` (the other lemmas are in `Order/Minimal`)
  ⇒ bringing `Order/Defs/Unbundled` back from `ShadowRealm/`.
- `Data/Set/Lattice`: the layered order instances on sets (`Lattice`, `OrderTop`, `OrderBot`,
  `CompleteLattice`, `DistribLattice`) and `sup_eq_union`, …; Mathlib has one `BooleanAlgebra`
  (`Order/BooleanAlgebra/Set`), one `CompleteAtomicBooleanAlgebra` (`Data/Set/BooleanAlgebra`),
  and the `_eq_` lemmas in `Data/Set/Basic`, which here comes first.
- `Subgroup/Basic`: `MonoidHom.normal_ker` → `Subgroup/Ker`. Its proof goes through
  `normal_comap` (`Subgroup/Basic`); Mathlib's is direct.
- `Order/Lattice`: its contents are Mathlib's `Order/Defs/Lattice` (every declaration with a
  Mathlib counterpart); the file belongs at `Core/Order/Defs/Lattice.lean`.
- `GroupTheory/Coset`: the translating-sets lemmas (`Set.image_mul_left`, `image_mul_right` and
  primes, `preimage_mul_left_singleton`, `preimage_mul_right_singleton`) →
  `Algebra/Group/Pointwise/Set`. Nothing blocks it; the proofs use `Equiv.mulLeft`/`mulRight`
  (`Group/Units/Equiv`), which the target would import.
- `Subgroup/Ker`: `Subgroup.map_top_of_surjective` → `Subgroup/Map`. Its proof goes through
  `MonoidHom.range_eq_map` (`Subgroup/Ker`); Mathlib's does not.

## Open threads

- `Pointwise/Set`: `s * t`, `s⁻¹`, `1 : Set α` and `a • t` are global instances here, scoped to
  `Pointwise` in Mathlib.

## Decisions pending

- **Library boundaries**: `Algebra` is anything algebra (Mathlib's `Algebra`, `GroupTheory`,
  later `RepresentationTheory`), `Core` is the rest: a definition by complement, and a
  translocation of whole Mathlib directories. Revisit when another root library (`Analysis`)
  exists.

- **Filters and limits in `Core`**: limits as filters are order theory, not ε; `Algebra`'s scope
  line excludes limits. Decide with topology.
- **Jordan–Hölder, once for groups and modules** (decide at milestone 4): Bourbaki's groups
  with operators (Ω-groups; normal = stable under conjugation) or Mathlib's `JordanHolderLattice`
  (the lattice of subobjects). Both cover groups and modules; Mathlib has no Ω-group hierarchy.
- **`npow`, `zpow`, `div` as fields** (Mathlib's forgetful inheritance), so that core's
  operations (`Nat.pow`, `Int.sub`, `Rat.div`) plug into `My` instances. Trigger: ℤ → ℚ → ℝ
  stage 2a. `div` goes last, after `to_additive`.
- **Where ℚ and ℝ live**: in Core, with Algebra adding the instances (as core does for `Rat`), or
  after the algebra (Mathlib). Settle before ℤ → ℚ → ℝ builds ℝ.
- **Power laws from the universal property of ℕ and ℤ**: prove `pow_add` and `zpow_add` (powers
  form a hom), plus uniqueness (`MonoidHom.ext_mnat`, `ext_mint`); most other laws are then "two
  homs agree at 1". Mathlib: `powersHom`, `zpowersHom`. ⇒ `Multiplicative ℤ` (`Group/TypeTags` ○).
- **This repo as a monorepo**: one Lake build with parallel libraries (`Core`, `Algebra`,
  `CategoryTheory`, `Topology`, `Analysis`, `Lambda` for λ-calculus and combinatory logic) and
  bridges between siblings. The Tao repo stays separate either way.
