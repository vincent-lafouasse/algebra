# Roadmap

An index of what is in the library, what each piece needs, and where it leads.
Per-file proof counts live in `uv run scripts/check.py`; this file is about dependencies.

**Status:** ✓ proved · ◐ partly proved · ○ stubbed · · not in the repo yet

**Prerequisites:** ⇒ *hard*: the statement or the proof cannot be written without it.
→ *soft*: motivation, an analogy, or a shortcut; you can go without.

---

## The main line

| # | Milestone | Status | Where |
|---|---|---|---|
| 0 | Foundations: sets, functions, `Quot`, monoids and groups, homs, subgroups, cosets | ◐ | see below |
| 1 | **Noether 1**: `G ⧸ ker f ≃* range f` | ◐ | `QuotientGroup/Basic` |
| 2 | **Lagrange**: the order of a subgroup divides the order of the group | · | needs a cardinality layer |
| 3 | **Noether 2, 3**, correspondence theorem | ○ | `QuotientGroup/Basic` |
| 4 | **Zassenhaus → Schreier → Jordan–Hölder**: composition series are unique up to order and isomorphism | · | not in Mathlib for groups |
| 5 | Actions: orbit–stabilizer, Cayley | ○ | `GroupAction`, `ConjAct` |
| 6 | `Finset` and `∑` | · | `Base/Data/` |
| 7 | Class equation, Cauchy, p-groups, **Sylow** | · | |
| 8 | Permutations: cycles, **sign**, `Aₙ` simple for `n ≥ 5` | · | |
| 9 | Rings, ideals, quotient rings, CRT, PID/UFD | · | |
| 10 | Modules, bases, dimension, rank–nullity | · | |
| 11 | **Structure theorem over a PID**: finite abelian groups, Jordan form | · | |
| 12 | Polynomials, symmetric polynomials, field extensions and their degree, **Galois**, Abel–Ruffini | · | |
| 13 | Representations (optional): Schur's lemma, Maschke, Burnside's `pᵃqᵇ` | · | after 10 |
| 14 | Lie algebras (optional): solvable, nilpotent, **Engel**, **Lie's theorem**, Killing form, Cartan's criterion | · | after 10 |

Three branches after 1, independent of each other: **finite groups** 2 → 5 → 6 → 7 → 8 (next,
once 1 is done), **series** 3 → 4, and **rings** 9 → 10 → 11 → 12. The rings branch needs only 1
(quotient rings are quotient groups) and `to_additive`; what it takes from the others is
per theorem: the correspondence for ideals (3), `∑` for the binomial theorem and polynomials (6),
Lagrange for Euler and the units of `ℤ ⧸ nℤ` (2), the class equation for Wedderburn (7), cyclic
groups for the cyclic group of units of a finite field (2), solvable groups (`Solvable` ○) and
`A₅` simple (8) for Abel–Ruffini.

The rings branch starts from **abelian groups** (`CommGroup`, additively `AddCommGroup`): a ring
is an abelian group `(R, +)` with a multiplication, and a module (10) is an abelian group `(M, +)`
with a scalar action of a ring. So abelian groups lead to both, and ℤ-modules are exactly abelian
groups: the structure of finite abelian groups (11) is the structure theorem over the PID ℤ.
`GroupWithZero` is a bridge between groups, semigroups, and fields.

Inside the rings branch, one theory serves two families: **Euclidean domains** (division with
remainder, gcd, Bézout) ⇒ PID ⇒ UFD, and both ℤ and `K[X]` are Euclidean. So the same lemmas give
arithmetic in ℤ (primes, `ℤ ⧸ pℤ` a field) and in polynomial rings (irreducible polynomials,
`K[X] ⧸ (P)` a field when `P` is irreducible). (Mathlib's `EuclideanDomain` writes the quotient
and remainder as `/` and `%`: see `to_additive` and division under Decisions pending.)

All of this is the road to **Galois** (12), where the branches meet: `K[X]`, irreducibility and
symmetric polynomials (rings, with `Perm` acting on variables), the degree of an extension and
the tower law (⇒ dimension, modules 10), automorphism groups and their fixed fields (groups, with
Lagrange-style counting ⇒ 2), and Abel–Ruffini (solvable groups, `A₅`).

### 0. Foundations — what clears it

Done (🎉 in `check.py`): `Set`, `Logic/Function`, `Logic/Equiv`, `Group/Defs`,
`Group/Basic`, `Group/Commute`, `Group/Hom`, `Group/Equiv`, `MinimalAxioms`, `Subgroup/Defs`,
`Subgroup/Ker`, `Coset`. Left, about 55 stubs:

- `Set/Image`: the image/preimage algebra (`image_union`, `preimage_inter`, `image_comp`, …),
  and the corestriction `rangeFactorization`
- `Group/Pow`: `pow_sub`, the `zpow` laws (`mul_zpow`, `zpow_mul'`, `Commute.zpow_*`, …)
- `Subgroup/Lattice`: `bot_le`, `le_top`, `inf_le_left`, `inf_le_right`, `le_inf`
- `Subgroup/Map`: `comap_comap`, `map_le_iff_le_comap`, `gc_map_comap`, `le_comap_map`,
  `range_eq_map` (not `subgroupOf`: milestone 3)
- `Data/Quot`: `Quot.map`, the equivalences of quotients `Quot.congr` (the general one),
  `congr_mk`, `congrRight`, `congrLeft`, and their `Quotient` versions
- `Setoid/Basic`: Noether 1 for sets, in the order `quotientKerEquivOfRightInverse` →
  `quotientKerEquivOfSurjective` → `quotientKerEquivRange` (the surjective case applied to
  `rangeFactorization`, via `ker_rangeFactorization` and `Quotient.congrRight`)

Files in the same areas that belong elsewhere, so they don't hold 0 open:
- milestone 2: `Subgroup/ZPowers`
- milestone 3: `subgroupOf`, `normal_subgroupOf`, `Subgroup/Pointwise`, `Subgroup/Closure` (`⊔`)
- presentations (`FreeGroup`, `PresentedGroup`): `Subgroup/Basic` (`normalClosure`),
  `Logic/Relation` (`EqvGen`)
- the Order theme: `Set/Lattice` (`Set α` as a complete Boolean algebra)
- no consumer yet: `Set/Function` (`MapsTo`, `InjOn`, `BijOn`), `Logic/Function/Conjugate`,
  `Setoid/Partition`, `SchroederBernstein`

### 1. Noether 1 — hard prerequisites

- ⇒ `Subgroup.Normal`: `Normal.conj_mem'`, `MonoidHom.normal_ker` (`Subgroup/Normal`) ✓
- ⇒ `G ⧸ N` as a group: the instance, `mk'`, `ker_mk'` (`QuotientGroup/Defs`) ✓
  - ⇒ `G ⧸ H` as a set: `QuotientGroup.mk`, `eq`, `induction_on` (`Coset`) ✓
  - ⇒ `leftRel`, `leftRel_apply` (`Coset`) ✓
  - ⇒ `Quotient.map₂`, `Quotient.out` (`Base/Data/Quot`) ✓
  - ⇒ `Group.ofLeftAxioms` (`MinimalAxioms`) ✓
- ⇒ `rangeRestrict`, `ker`, `range` (`Subgroup/Ker`) ✓
- ⇒ `MulEquiv.ofBijective` (`Group/Equiv`) ✓
- → `Setoid.quotientKerEquivRange`, the same theorem for sets (`Base/Order/Setoid/Basic`) ○

### 2. Lagrange — hard prerequisites

Independent of Noether: only the coset relation `leftRel` and `G ⧸ H` *as a set*, both in
`Coset` (✓), for any subgroup, normal or not.

- ⇒ a cardinality layer ○: `Nat.card` (`Base/SetTheory/Cardinal/Finite`), same name, `0`
  convention and interface as Mathlib's, but defined from `Fin` instead of `Cardinal` (too heavy:
  ordinals, Zorn, universe lifts). `card_eq_of_equiv_fin`, `card_congr`, `card_prod`, …
  - ⇒ pigeonhole `Fin.equiv_iff_eq` (`Base/Data/Fin/Embedding`) ○
  - ⇒ `Finite`, `Infinite` (`Base/Basic/Finite/Defs`) ○
- ⇒ `groupEquivQuotientProdSubgroup : G ≃ (G ⧸ H) × H` (·)
  - ⇒ `Quotient.out` ✓, `Equiv.mulLeft` (`Group/Units/Equiv`) ○
- ⇒ `zpowers`, `mem_zpowers_iff` (`Subgroup/ZPowers`) ○: for `orderOf` and cyclic groups
- Gives: `Subgroup.card_subgroup_dvd_card`, `index_mul_card`, `orderOf_dvd_card`.
- Right after, with little more:
  - **cyclic groups**: every cyclic group is ℤ or ℤ ⧸ nℤ, subgroups of cyclic groups are cyclic, the
    subgroups of ℤ ⧸ nℤ match the divisors of `n` (⇒ `zpowers`, ℤ ⧸ nℤ)
  - **Fermat, Euler, Wilson**: Lagrange in `(ℤ ⧸ nℤ)ˣ` (⇒ Units ·, an arithmetic layer: primes, gcd)
  - a subgroup of index 2 is normal

### 3. Noether 2, 3, correspondence — hard prerequisites

- ⇒ everything in 1
- ⇒ Noether 2: `subgroupOf` (`Subgroup/Map`) ○, `normal_subgroupOf` (`Subgroup/Normal`) ○,
  `mem_sup_of_normal_right` (`Subgroup/Pointwise`) ○
  - ⇒ `closure_induction` (`Subgroup/Closure`) ○
- ⇒ Noether 3: `QuotientGroup.map`, `Normal.map` for surjective homs, `map`/`comap` (`Subgroup/Map`) ◐
- ⇒ correspondence: `comap`, `≃o`, `Set.Ici` (`Base/Order/Hom/Basic`) ○
- → the diamond isomorphism (`Base/Order/ModularLattice`) ○: Noether 2 read in the lattice of subgroups
- → `Subgroup.gc_map_comap` (`Subgroup/Map`) ○

### 4. Zassenhaus, Schreier, Jordan–Hölder — hard prerequisites

Not in Mathlib for groups: `Mathlib/Order/JordanHolder.lean` proves Jordan–Hölder for an abstract
`JordanHolderLattice`, and its TODO is the instance for subgroups. (Mathlib's `Schreier.lean` is
Schreier's *lemma* on generators, and `SchurZassenhaus.lean` the complement theorem: different
theorems.)

- ⇒ everything in 3: **Zassenhaus** (the butterfly lemma) is two applications of Noether 2
- ⇒ subnormal series (·): a finite chain `⊥ = H₀ ≤ H₁ ≤ … ≤ Hₙ = ⊤`, each normal in the next.
  Mathlib: `RelSeries`; a `Fin (n + 1) → Subgroup G` will do.
- ⇒ equivalent series (·): a bijection of the factors `Hᵢ₊₁ ⧸ Hᵢ` with isomorphic factors
- ⇒ **Schreier refinement**: two subnormal series have equivalent refinements, ⇒ Zassenhaus
- ⇒ **Jordan–Hölder**: two composition series are equivalent, ⇒ Schreier and `IsSimpleGroup`
  (`GroupTheory/Simple`) ○
- → the lattice route: `Base/Order/ModularLattice` ○, as in Mathlib's `JordanHolderLattice`
- No cardinality layer needed (finite *length*, not finite groups).

---

## Themes

### Quotients

```
Quot (core) ─┬─ Base/Data/Quot ✓ ── Setoid.ker ◐ ── leftRel ✓ ── G ⧸ N ○ ── Noether 1 ○
             │                                                      ├── Abelianization ○
             │                                                      ├── PresentedGroup ○
             │                                                      └── Solvable (quotients) ○
             └─ Base/Logic/Relation ○ (EqvGen, Quot.eq) ── FreeGroup ○ ── PresentedGroup ○
Setoid.ker ── DoubleCoset.setoid ○
Setoid ── classes ⇄ partitions (Base/Order/Setoid/Partition) ○ ⇐ ∃! (Base/Basic/ExistsUnique) ○
```

- `Base/Logic/Relation`: ⇒ `Quot.lean` ✓. The proof of `Quot.eqvGen_exact` lifts into a second
  quotient. A good next step after `Quot.lean`.
- `FreeGroup/Basic`: ⇒ `Relation` (`ReflTransGen`, `Join`). `of_injective` ⇒ `church_rosser`, the
  hardest lemma in the file. `FreeGroup/Reduce` is the other route (unique reduced words).
- `PresentedGroup`: ⇒ `FreeGroup`, `normalClosure` (`Subgroup/Basic`), `QuotientGroup.lift`.
- `Setoid/Partition`: ⇒ `∃!` (`Base/Basic/ExistsUnique`) ○, `Set.Nonempty` ✓. → the textbook
  Lagrange ("the cosets partition `G`"); the repo's route is the bijection `G ≃ (G ⧸ H) × H`.
- `DoubleCoset`: ⇒ `Setoid.ker` ✓, `s * t` (`Group/Pointwise/Set`), `Disjoint` (`Base/Order/Disjoint`).

### Order

```
PartialOrder ─ Monotone ─ GaloisConnection ─┬─ GaloisInsertion ─ Subgroup.gi ○
     │                                       └─ ClosureOperator ○
     ├─ Lattice ─┬─ DistribLattice ─ BooleanAlgebra ─ Set α
     │           ├─ IsModularLattice ○ (diamond isomorphism)
     │           └─ CompleteLattice ─ Knaster–Tarski ○ (lfp, gfp)
     ├─ OrderHom (→o) ○, OrderIso (≃o), Icc, Ici
     └─ bounds, IsMax, Maximal ○ ─ IsChain ─ Zorn ○
```

- Everything here is ○: the Order layer is a stub skeleton, except `Monotone` (2/4).
- `ClosureOperator` ⇒ `OrderHom`, `GaloisConnection`.
- `FixedPoints` ⇒ `CompleteLattice` (instance stubs), `OrderHom`, bounds.
  → `Base/Logic/SchroederBernstein` (Mathlib proves Schröder–Bernstein with `lfp`).
- `Zorn` ⇒ bounds, `IsMax`, `Set.Pairwise`, `Classical.choice`. Needed later (hard) by: every vector
  space has a basis, Krull (maximal ideals exist), existence of algebraic closures.
- `ModularLattice` ⇒ `Lattice`, `Icc`, `≃o`.

### Constructions of groups

| Construction | File | Status | Hard prerequisites |
|---|---|---|---|
| `G × H` | `Group/Prod` | ○ | — |
| `∀ i, f i` | `Group/Pi` | ○ | — |
| `Gᵐᵒᵖ` | `Group/Opposite` | ○ | — |
| `Multiplicative α` | `Group/TypeTags/Basic` | ○ | — |
| `Perm α`, `MulAut G` | `Group/End` | ◐ | `Equiv`, `MulEquiv` |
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
| `closure`, `⊔`, complete lattice | `Subgroup/Closure` | ○ | — |
| `Subgroup.gi` | `Subgroup/Closure` | ○ | `GaloisInsertion`, `closure_le`, `closure_eq` |
| `Normal` | `Subgroup/Normal` | ◐ | `normal_iff_map_conj_eq` ⇒ `normal_iff_map_conj_le` ○, `mem_map_equiv` ○ (`Subgroup/Map`), `MulAut.conj_symm_apply` ✓ |
| `normalClosure` | `Subgroup/Basic` | ○ | `closure`, `Normal` |
| `H * N`, `H ⊔ N` with `N` normal | `Subgroup/Pointwise` | ○ | `s * t`, `closure_induction`, `Normal` |
| center, centralizer | `GroupTheory/Center`, `Centralizer` | ○ | — |
| conjugacy classes | `Group/Conj` | ◐ | `MulAut.conj` |
| `⁅g, h⁆`, `⁅H, K⁆`, `G'` | `GroupTheory/Commutator` | ○ | `closure`, `Normal`, `map`, `centralizer`, `center` |
| simple groups | `GroupTheory/Simple` | ○ | `Normal`, `Nontrivial` |
| solvable groups | `GroupTheory/Solvable` | ○ | `⁅H, K⁆`, `map`, `G ⧸ N` (quotient instance), `Simple` |
| double cosets | `GroupTheory/DoubleCoset` | ○ | see Quotients |
| `Inn G`, `Out G` | `GroupTheory/Out` | ○ | `MulAut.conj`, `center`, Noether 1 |

### Actions

- `GroupAction` (○): `MulAction`, orbits, stabilizers, `orbitRel`, `toPerm`, Cayley.
  - ⇒ `Perm α` group (`End`), `Setoid` ✓. Orbit–stabilizer as a bijection ⇒ `G ⧸ stabilizer` (milestone 1).
  - Counting versions ⇒ the cardinality layer (milestone 2), and the class equation ⇒ `∑` (milestone 6).
- `ConjAct` (○): conjugation as an action. ⇒ `GroupAction`, `centralizer`.

---

## Side quest: ℤ → ℚ → ℝ (hefty)

Off the main line, in two stages: first **construct** each number system as a quotient, then make
it an **algebraic structure**. The first stage needs only what's already here; the second starts
with groups, which are already here, and continues with rings (milestone 9). Core already has
`Int` and `Rat` (normalized `num`/`den`, computable), and Mathlib uses both; the constructions
below are the textbook ones, done for their own sake, and each ends in an equivalence with core's
type where there is one.

**Stage 1: construction** (⇒ `Quot`, `Setoid` ✓)

| Step | Construction | Status | Hard prerequisites |
|---|---|---|---|
| ℤ | `ℕ × ℕ ⧸ ((a, b) ~ (c, d) ↔ a + d = c + b)`, then `≃ Int` (core) | · | `Setoid` ✓, `Quotient.map₂` ✓ |
| ℚ | `ℤ × {d : ℤ // d ≠ 0} ⧸ ((a, b) ~ (c, d) ↔ a * d = c * b)`, then `≃ Rat` (core) | · | ℤ has no zero divisors (transitivity cancels a `d`) |
| ℝ | Cauchy sequences of ℚ ⧸ null sequences | · | `abs` and `<` on ℚ, ε-arguments, sequences `ℕ → ℚ` |

- ℝ by Cauchy sequences is Mathlib's choice (`Mathlib/Basic/Real/Basic.lean`:
  `structure Real where ofCauchy :: cauchy : CauSeq.Completion.Cauchy (abs : ℚ → ℚ)`, with
  `CauSeq` in `Algebra/Order/CauSeq/`). Dedekind cuts are the alternative: order and
  completeness come easy, multiplication is painful (sign cases).
- ℚ's construction is the **fraction field** of an integral domain; ℝ's is the **completion** of
  an absolute value. Both generalize later (→ `Localization`, milestone 9).

**Stage 2a: groups** (⇒ `Group`, `Subgroup`, `QuotientGroup` ✓/◐; can start anytime)

The additive groups need `+` as a group: `Multiplicative ℤ` (`Group/TypeTags` ○) until
`to_additive`, or an `AddGroup` written by hand. The multiplicative ones are the nonzero elements,
`{x // x ≠ 0}` (or `Mˣ`, see Units under Decisions pending), and the positive ones.

- `(ℤ, +)`: cyclic, generated by `1`; its subgroups are exactly the `nℤ` (⇒ Euclidean division);
  a hom `ℤ →+ G` is determined by the image of `1`; `ℤ ⧸ nℤ` as a group, before any ring.
  `ℤˣ = {±1}`.
- `(ℚ, +)`: every finitely generated subgroup is cyclic, yet `ℚ` itself is not finitely
  generated; divisible; `ℚ ⧸ ℤ` is a torsion group (every element has finite order) with exactly
  one subgroup of each order `n`, cyclic. `(ℚ, +) ≄ (ℚ>0, ·)` (`2` has no square root).
- `(ℚ ∖ 0, ·) ≃* {±1} × (ℚ>0, ·)`, and `(ℚ>0, ·)` is free abelian on the primes (⇒ unique
  factorization).
- `(ℝ, +)`: a subgroup is either `aℤ` or dense (⇒ Archimedean, `sInf`: the classic exam lemma);
  `(ℝ, +) ≃ (ℝ>0, ·)` via `exp`/`log` (⇒ analysis: out of scope unless ℝ grows one);
  `(ℝ ∖ 0, ·) ≃* {±1} × (ℝ>0, ·)`. The finite subgroups of `(ℝ ∖ 0, ·)` are `1` and `{±1}`.
- Torsion: `(ℝ, +)` and `(ℚ, +)` are torsion-free; `(ℚ ⧸ ℤ)` is all torsion; `ℝ ⧸ ℤ` has
  `ℚ ⧸ ℤ` as its torsion subgroup.

**Stage 2b: rings and fields** (⇒ milestone 9: `Ring`, `Field`)

- ℤ: commutative ring, ordered, `ℤ ⧸ nℤ` as a ring. ℚ: ordered field, Archimedean.
- ℝ: a field (⇒ a non-null Cauchy sequence is eventually bounded away from 0: the hard step),
  linear order, Archimedean, **complete**: every nonempty bounded-above set has a least upper
  bound (Mathlib: `Real.exists_isLUB`, `Algebra/Order/Archimedean/Real/Basic.lean`).
- Capstone: any two complete ordered fields are isomorphic (Mathlib:
  `LinearOrderedField.inducedOrderRingIso`, `Algebra/Order/CompleteField.lean`).
- Then ℂ as `ℝ × ℝ`, and the fundamental theorem of algebra via Artin (milestone 12).

Overlap: the Tao repo builds its own ℕ, ℤ, ℚ, ℝ as a closed study; a link between the two ℝ's
(an isomorphism, by the capstone) is optional and comes at the end.

## Side quest: the dependency graph of proofs (meta-Lean)

A metaprogram that reads the elaborated terms from the environment (no parsing) and draws which
declarations each proof actually uses: the graph of *this* proof, not of the theorem. Then watch
results converge, e.g. the cone of everything below `QuotientGroup.quotientKerEquivRange`.

- **Data**: each `ConstantInfo` has a `type` (the statement) and a `value` (proof or body), both
  `Expr`; theorem proofs are kept in the `.olean`s. `Expr.getUsedConstants` / `Expr.foldConsts`
  give the edges. `check.py`'s `collectAxioms` is this traversal, collapsed to the axioms.
- **Proof irrelevance doesn't erase anything**: it is a rule of the kernel's defeq check, not of
  storage. Two proofs of one theorem give two graphs.
- **Acyclic**: the kernel only admits declarations referring to earlier ones; recursion is
  compiled to recursors (`brecOn`, `WellFounded.fix`) first.
- **Filtering, the real work**: inline auxiliary declarations (`_proof_n`, `match_n`, `eq_n`,
  `_auxLemma`: `Name.isInternal`); keep nodes to `My.*`, outside constants (`Eq.mpr`,
  `congrArg`, what `simp`/`omega` pull in) as counts; instances as a separate edge style.
- **Two kinds of edge**: from the `type` ("needed to state it") and from the `value` ("needed to
  prove it"): an automatic version of this file's ⇒ hard prerequisites.
- **Views**: the ancestor cone of a theorem, layered by longest path, coloured by `check.py`
  status (proved, stub, tainted) and grouped by file; dependent counts (load-bearing lemmas); a
  diff between commits (the funnel filling in). The tool only emits markup; pixels are someone
  else's problem, and the viewer is TBD (graphical, or at least interactive). Candidates: DOT
  (Graphviz's `dot` lays out DAGs in layers natively), JSON nodes and edges (any web viewer:
  d3, Cytoscape, a page), Mermaid (renders in GitHub Markdown, but not at hundreds of nodes).
- **Dead ends**: lemmas with no dependents, a plain query on the graph. Most are fine (final
  results, API for later); the rest are lemmas that were useful but never invoked: read the list
  and judge by eye. (Not planned: detecting *where* a proof re-derived one inline.)
- **Bonus, the opaque-API rule**: edges show proofs that name a definition's internals instead of
  its interface lemma. Partial: unfolding by `rfl`/`show` leaves no constant in the term.
- **Where**: Lean files in a `Tools/` `lean_lib` (`#eval` or `lake exe`), not a Lean string inside
  Python like `check.py`. Teaches `Environment`, `ConstantInfo`, `Expr` traversal,
  `CoreM`/`MetaM`, `findDeclarationRanges?`. Shares that skill set with the documentation
  generator (Decisions pending).
- Prior art, for ideas only: Mathlib's `importGraph` (`lake exe graph`, per module, not per
  theorem); LeanBlueprint (PFR, FLT) draws theorem graphs from hand-written `\uses`, not from terms.

---

## Decisions pending

- **`npow`, `zpow`, `div` as fields** (Mathlib's design, "forgetful inheritance"): `Monoid` gets
  `npow`, `npow_zero`, `npow_succ`; `Group` (Mathlib: via `DivInvMonoid`) gets `div`,
  `div_eq_mul_inv`, `zpow`, `zpow_zero'`, `zpow_succ'`, `zpow_neg'`. Today `^` is the free
  `npowRec`/`zpowRec` for every monoid or group, and their defining equations are `rfl`.
  Needed (hard) once a type with its own operation becomes a `My` monoid or group: core's
  `Pow Nat Nat`, `Pow Int Nat`, `Int.sub`, `Rat.div`. A second `^` or `-` on the same type would
  not be the same term, so `rw` with the general lemmas would miss; with the fields, the instance
  plugs in core's operation and proves the laws once. The trigger is the number-systems side
  quest, stage 2a (`(ℤ, +)` meets `Int.sub`), so possibly before rings.
  Cost: Mathlib gives each field a default (`npow := npowRec`, laws `by intros; rfl`), so
  existing instances compile unchanged; `Pow.lean`'s defining equations stop being `rfl` and
  become the field laws, and `MinimalAxioms`/`ofLeftAxioms` set the defaults. `div` comes last:
  it waits for `to_additive` (see below), but its slot belongs in the class.
- **Where ℚ and ℝ live** (open). Two layouts:
  - *Base holds the types and their concrete lemmas, Algebra the instances*, as core does for
    ℚ: `Rat` and its ~270 lemmas are in core's `Init` with no `Field`; Mathlib declares `Field ℚ`
    later (`Algebra/Order/Ring/Rat`). ℝ would then be a concrete Cauchy construction over core's
    `Rat`, with its laws (`Real.add_comm`, …, `Real.exists_isLUB`) proved in Base and forwarded by
    the Algebra instances. A topology repo could import Base alone and get ℝ for metric spaces.
  - *Mathlib's layout*: ℝ is the generic completion of an absolute value
    (`Basic/Real/Basic.lean` imports `Algebra.Order.CauSeq.Completion`), so ℝ sits after the
    algebra.
  Either way core's `Int`/`Rat` stay the library's ℤ/ℚ (literals, `omega`); the side quest's own
  ℤ and ℚ are exercises ending in `≃`. Must be settled before the side quest builds ℝ; stage 1
  for ℤ and ℚ is the same in both.
- **`Subgroup` as a `SetLike`**: decided, switched (`Subgroup/Defs` ○). `∈`, `↑` and `↥` now come
  from `SetLike` (`Base/Basic/SetLike/Basic` ◐); `≤` is still `Subgroup`'s own until
  `PartialOrder.ofSetLike`. → `map_map`-style proofs by equality of carriers (`ext'`).
- **Units `Mˣ`** (Mathlib: `Algebra/Group/Units/Defs`): unblocked by `Monoid`, not stubbed yet.
  Needed (hard) by the sign `Perm α →* ℤˣ` (or use `Multiplicative`/`Bool`), `(ℤ ⧸ nℤ)ˣ`, Euler.
- **`Nat` and `Int` as `My.Preorder`s.** Without them there's no `Monotone`/`Antitone` over `ℕ`
  (`derivedSeries_antitone` is stated by hand for now).
- **`to_additive`** (·): halves every additive copy: additive groups, ℤ-modules, ideals, `∑`.
  Needed in practice before rings. `/` and `div` lemmas wait for it.
- **Documentation generator** (·): a Lean metaprogram (`CoreM`, `ppExpr`, `findDocString?`,
  `collectAxioms`) or doc-gen4 in a side folder. `scripts/api.py` is the stopgap.
- **This repo as a monorepo** (open, undecided). Rename it and grow it into one Lake build with
  parallel libraries, as Mathlib does: `Base` (imports core only); `Algebra`, `CategoryTheory`,
  `Topology`, `Analysis` (each imports `Base`); bridges importing two siblings (`Algebra/Category/`
  for `Grp` and free ⊣ forgetful, topological groups, ℝ as a metric space). Gains: changes across
  libraries in one commit, bridges for free, one toolchain and one copy of the scripts; Lake
  rebuilds per module, so siblings don't rebuild each other. To do if decided:
  - enforce the layering (Lake doesn't): a `lint.sh` check of the allowed import edges
  - `check.py` and `api.py` take the list of libraries from `lakefile.toml` instead of hardcoding
    `Base` and `Algebra`
  - rename (`name = "algebra"` in `lakefile.toml`, the GitHub repo); `namespace My` and module
    names are unchanged
  - Claude's memory is keyed on the local folder path: copy it if the folder moves
  The Tao repo stays separate either way (a closed book study, not a library).
  Another candidate sibling: `Lambda`, for untyped λ-calculus and combinatory logic (Smullyan's
  birds). It imports `Base` only (inductive syntax, relations and their closures), and no algebra
  theorem uses it. It is a deep embedding: terms are an inductive type, reduction an inductive
  relation (not a function, since evaluation need not terminate). Flagships: Church–Rosser (via
  Tait–Martin-Löf parallel reduction), the SKI translation and its correctness, fixed-point
  combinators; later, strong normalization of the simply typed calculus. Bridges: a combinatory
  algebra is a magma with K and S (`Algebra`); typed λ-calculus ↔ cartesian closed categories
  (`CategoryTheory`). Without the monorepo, it is a small standalone repo.

## Not yet in the repo, by milestone

- 2: `Fin n` cardinality, `Nat.card`-like counting, `Subgroup.index`, `orderOf`; cyclic groups and
  their subgroups; Fermat, Euler, Wilson; index-2 subgroups are normal.
- 4: subnormal and composition series, their equivalence (see the milestone).
- 5: Burnside's lemma (counting orbits); Poincaré (a finite-index subgroup contains a finite-index
  normal one, via the action on cosets).
- 6: `List` lemmas, `Multiset` (a `Quot` of `List` by permutation), `Finset`, `∑`/`∏`.
- 7: `normalizer`, `centralizer`, the N/C theorem (⇒ before Sylow: the number of Sylow subgroups is
  an index of a normalizer); `IsPGroup`, the class equation, Cauchy, Sylow I–III; after Sylow: the
  Frattini argument, `p`-groups are nilpotent, a finite nilpotent group is the product of its
  Sylow subgroups (`Nilpotent`, next to `Solvable` ○).
- 8: cycles, `Equiv.swap`, `Perm.sign`, `alternatingGroup`, `A₅` simple.
- 9: `Monoid` → `Ring`, `Ideal`, `ZMod`; Euclidean domains, PID, UFD (ℤ and `K[X]` both);
  **Wedderburn's little theorem** (a finite division ring is a field: the class equation and
  cyclotomic polynomials), Gauss's lemma, Eisenstein's criterion, **Hilbert's basis theorem**,
  maximal ideals by Zorn (`Base/Order/Zorn` ○).
- 10–11: `Module`; **Cayley–Hamilton**; **Smith normal form** (the computational route to the
  structure theorem).
- 10 → 12: **the degree of an extension**: `L` over `K` is a `K`-vector space, its degree
  `[L : K]` is its dimension (Mathlib: `Module.finrank K L`, `LinearAlgebra/Dimension/Finrank`),
  and the **tower law** `[M : K] = [M : L] [L : K]` (`Module.finrank_mul_finrank`,
  `LinearAlgebra/Dimension/Free`). Needs only bases and dimension from 10, none of determinants
  or eigenvalues. Gives `[K(α) : K] = deg` of the minimal polynomial, constructibility, and
  `|Gal(L/K)| = [L : K]` for Galois extensions.
- 9 → 12: **symmetric polynomials**: `MvPolynomial` (several variables), `IsSymmetric`, the
  elementary symmetric polynomials `esymm`, the **fundamental theorem** (every symmetric
  polynomial is a polynomial in the `esymm`: `esymmAlgEquiv`), Vieta (the coefficients of
  `∏ (X - rᵢ)` are `± esymm` of the roots), Newton's identities. Mathlib:
  `RingTheory/MvPolynomial/Symmetric/` (`Defs`, `FundamentalTheorem`, `NewtonIdentities`,
  `Eval`). ⇒ `Perm σ` acting on variables (8), `∑`/`∏` (6). The classical road into Galois: how
  a polynomial's coefficients relate to its roots.
- 12: `Polynomial`, `Field`, `IntermediateField`, the Galois correspondence; **finite fields**
  (existence and uniqueness, cyclic group of units), the **primitive element theorem**,
  ruler-and-compass constructibility; the fundamental theorem of algebra via Artin (needs ℝ: an
  ordered field where odd-degree polynomials have roots and positive elements have square roots).
- 13: Schur's lemma, Maschke's theorem, Burnside's `pᵃqᵇ` theorem.
- 14: `LieRing`, `LieAlgebra` (a module with a bracket `⁅x, y⁆`: the class `Bracket`
  (`Notation/Bracket`) already serves the group commutator, `GroupTheory/Commutator`), ideals and
  quotients, `𝔤𝔩ₙ` and `𝔰𝔩ₙ` (⇒ matrices, trace), the derived and lower central series (the same
  shape as `derivedSeries`, `Solvable` ○), Engel's and Lie's theorems, the Killing form, Cartan's
  criterion, `𝔰𝔩₂` representations. Mathlib: `Algebra/Lie/`. Lie *groups* are out of scope: they
  need manifolds (smooth structure on a group), i.e. analysis and topology this library doesn't
  carry.
- Off the main line, hard: Nielsen–Schreier (subgroups of free groups are free; `FreeGroup` ○),
  Schur–Zassenhaus.

---

*Maintenance:* every new stub file gets a row here (and in `README.md`'s layout table), with its
hard prerequisites. Statuses are coarse; `check.py` has the numbers.
