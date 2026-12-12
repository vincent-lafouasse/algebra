# File index

Working index of every built file: what it holds and which Mathlib files it mirrors.
Update a row whenever a file is added, moved or gains notable declarations.
The README only describes the libraries at directory level.

| File | Contents | Mathlib |
|---|---|---|
| `Core/Logic/Function.lean` | injective/surjective/bijective, `surjInv`, `invFun`, `swap` | `Logic/Function/{Defs,Basic}` |
| `Core/Logic/Function/Conjugate.lean` | `Function.Semiconj`, `Function.Commute` | `Logic/Function/Conjugate` |
| `Core/Logic/Equiv.lean` | bijections `α ≃ β`, permutations `Equiv.Perm α` | `Logic/Equiv/Defs` |
| `Core/Logic/Relation.lean` | `ReflTransGen`, `EqvGen`, `Join`; `Quot.eq` for any relation | `Logic/Relation`, `Data/Quot` |
| `Core/Basic/Nontrivial/Defs.lean` | `Nontrivial α`: two distinct elements | `Basic/Nontrivial/Defs` |
| `Core/Basic/Finite/Defs.lean` | `Finite α` (in bijection with some `Fin n`), `Infinite α`, `Set.Finite` | `Basic/Finite/Defs` |
| `Core/Data/Fin/Embedding.lean` | pigeonhole: `Fin m ≃ Fin n` forces `m = n` | `Data/Fin/Embedding` |
| `Core/Data/Set.lean` | `Set α`, `{x \| p x}`, `⊆` (= `≤`, a partial order), `{a}`, `univ`, `∅`, `∩ ∪ \`, `↥s`, `Set.Nonempty`, `Set.Pairwise` | `Data/Set/{Defs,Basic}` |
| `Core/Basic/SetLike/Basic.lean` | `SetLike A B`: structures with an injective coercion to `Set B`; `ext'`, `mem_coe`; `≤` as inclusion (`IsMemLE`, `PartialOrder.ofSetLike`) | `Basic/SetLike/Basic` |
| `Core/Basic/ExistsUnique.lean` | `∃! x, p x` and `∃! x ∈ s, p x` (core has no `∃!`) | `Basic/ExistsUnique` |
| `Core/Data/Set/Image.lean` | images `f '' s`, preimages `f ⁻¹' t`, `range f`, `Set.image_preimage` | `Data/Set/{Defs,Operations,Image,Lattice/Image}` |
| `Core/Data/Set/Lattice.lean` | `Set α` as a complete lattice (`⊔ = ∪`, `sSup` = union of a family) and a Boolean algebra (`sᶜ`) | `Order/BooleanAlgebra/Set`, `Data/Set/Lattice` |
| `Core/Data/Set/Function.lean` | `MapsTo`, `InjOn`, `SurjOn`, `BijOn`, `EqOn`, `InvOn`, `BijOn.equiv` | `Data/Set/Function` |
| `Core/Data/Int.lean` | `Int.induction_on`, `negSucc` stepping facts | `Data/Int/Init` |
| `Core/Data/Quot.lean` | `⟦a⟧`, `Quotient.eq`, `Quotient.map₂`, `Quotient.out` | `Data/Quot` |
| `Core/Order/Notation.lean` | `⊥`, `⊤`, `⊓`, `⊔`, `ᶜ` | `Order/Notation` |
| `Core/Order/Defs/PartialOrder.lean` | `Preorder`, `PartialOrder`, `<` (`lt_iff_le_not_ge`) | `Order/Defs/PartialOrder` |
| `Core/Order/Defs/LinearOrder.lean` | `LinearOrder`: total, decidable `≤`, `min`/`max`/`compare` | `Order/Defs/LinearOrder` |
| `Core/Order/Basic.lean` | `Preorder.lift`, `PartialOrder.lift`: an order pulled back along a function | `Order/Basic` |
| `Core/Order/Monotone/Defs.lean` | `Monotone`, `Antitone`, `StrictMono` | `Order/Monotone/Defs` |
| `Core/Order/GaloisConnection/Defs.lean` | `GaloisConnection l u`, `GaloisInsertion` | `Order/GaloisConnection/Defs` |
| `Core/Order/Hom/Basic.lean` | order isomorphisms `α ≃o β`, order homs `α →o β`, the order on subtypes, `Set.Ici`, `Set.Icc` | `Order/Hom/Basic`, `Order/Basic`, `Order/Interval/Set/Defs` |
| `Core/Order/BoundedOrder.lean` | `OrderTop`, `OrderBot`, `BoundedOrder`, `le_top`, `bot_le`, `inf_top_eq`, … | `Order/BoundedOrder/Basic`, `Order/BoundedOrder/Lattice` |
| `Core/Order/Lattice.lean` | `SemilatticeSup`, `SemilatticeInf`, `Lattice`, `DistribLattice` | `Order/Defs/Lattice` |
| `Core/Order/BooleanAlgebra/Defs.lean` | `GeneralizedBooleanAlgebra`, `BooleanAlgebra`: complements `xᶜ`, De Morgan | `Order/BooleanAlgebra/{Defs,Basic}`, `Order/Heyting/Basic` |
| `Core/Order/CompleteLattice/Defs.lean` | `sSup`, `sInf`, `CompleteLattice` | `Order/SetNotation`, `Order/CompleteLattice/Defs` |
| `Core/Order/Max.lean` | `IsMax`, `IsTop`, `Maximal` | `Order/Max`, `Order/Minimal` |
| `Core/Order/Antichain.lean` | `IsAntichain r s`: pairwise unrelated; maximal elements form an antichain | `Order/Antichain` |
| `Core/Order/Cover.lean` | the covering relation `a ⋖ b` (Hasse edges), weak covering `a ⩿ b` | `Order/Defs/PartialOrder`, `Order/Cover` |
| `Core/Order/Atoms.lean` | `IsAtom`, `IsCoatom`, `IsSimpleOrder` | `Order/Atoms` |
| `Core/Order/Nat.lean` | `Nat` as a `LinearOrder` | `Data/Nat/Basic` |
| `Core/Order/Int.lean` | `Int` as a `LinearOrder` | `Data/Int/Order/Basic` |
| `Core/Order/Bounds/Defs.lean` | `upperBounds`, `BddAbove`, `IsLeast`, `IsLUB` and duals | `Order/Bounds/{Defs,Basic}` |
| `Core/Order/Disjoint.lean` | `Disjoint a b`, `Set.disjoint_left` | `Order/Disjoint`, `Data/Set/Disjoint` |
| `Core/Order/Setoid/Basic.lean` | `Setoid.ker f`, the first isomorphism theorem for sets | `Order/Setoid/Basic` |
| `Core/Order/Setoid/Partition.lean` | equivalence relations are partitions: `classes`, `mkClasses`, `IsPartition` | `Order/Setoid/Partition` |
| `Core/SetTheory/Cardinal/Finite.lean` | `Nat.card α`: the number of elements, `0` if infinite; without `Cardinal` | `SetTheory/Cardinal/Finite` |
| `Algebra/Regular/Defs.lean` | `IsLeftRegular`, `IsRightRegular` | `Algebra/Regular/Defs` |
| `Algebra/Group/Semigroup.lean` | `Semigroup`, `CommMagma`, `CommSemigroup`, cancellation mixins | `Algebra/Group/Semigroup` |
| `Algebra/Group/Monoid.lean` | `MulOneClass`, `Monoid`, `CommMonoid`, cancellative monoids | `Algebra/Group/Monoid` |
| `Algebra/Order/Monoid/Unbundled/Defs.lean` | `CovariantClass`, `MulLeftMono`, `MulLeftReflectLE` and siblings, additive copies; ℕ and ℤ instances | `Algebra/Order/Monoid/Unbundled/{Defs,Basic}` |
| `Algebra/Order/Monoid/Defs.lean` | `IsOrderedMonoid`, `IsOrderedCancelMonoid` | `Algebra/Order/Monoid/Defs` |
| `Algebra/Group/Defs.lean` | `Group`, `CommGroup`, `Group.toCancelMonoid`, finite cancellative monoids are groups | `Algebra/Group/Defs` |
| `Algebra/Group/Quasigroup.lean` | `Quasigroup`, `Loop`; groups are the associative loops | not in Mathlib |
| `Algebra/Group/MinimalAxioms.lean` | `Group.ofLeftAxioms`, `Group.ofRightAxioms` | `Algebra/Group/MinimalAxioms` |
| `Algebra/Group/Basic.lean` | monoid rearrangements, then cancellation, inverses | `Algebra/Group/{Defs,Basic}` |
| `Algebra/Group/Commute.lean` | `Commute a b` | `Algebra/Group/Commute/{Defs,Basic}` |
| `Algebra/Group/Pow.lean` | `g ^ n` (Nat and Int) | `Algebra/Group/Defs`, `…/Basic` |
| `Algebra/Group/Hom.lean` | monoid homomorphisms `M →* N` (`map_inv`, `mk'` for groups) | `Algebra/Group/Hom/Defs` |
| `Algebra/Group/Equiv.lean` | isomorphisms `G ≃* H` | `Algebra/Group/Equiv/Defs` |
| `Algebra/Group/Opposite.lean` | the opposite group `Gᵐᵒᵖ` | `Algebra/Opposites`, `Algebra/Group/Opposite` |
| `Algebra/Notation/Bracket.lean` | the notation `⁅x, y⁆` | `Algebra/Notation/Bracket` |
| `Algebra/Group/Units/Defs.lean` | units `Mˣ`, a group; `IsUnit` | `Algebra/Group/Units/Defs` |
| `Algebra/Group/Units/Equiv.lean` | translations `Equiv.mulLeft`/`mulRight`, `Group.mulLeft_bijective` | `Algebra/Group/Units/Equiv` |
| `Algebra/Group/End.lean` | the group `Perm α`, how translations compose, `MulAut G`, `MulAut.conj` | `Algebra/Group/End` |
| `Algebra/Group/Conj.lean` | `IsConj`, `ConjClasses`, `conjugatesOf` | `Algebra/Group/Conj` |
| `Algebra/Group/Pointwise/Set.lean` | products of sets `s * t` | `Algebra/Group/Pointwise/Set/Basic` |
| `Algebra/Group/Subgroup/` | `Subgroup`, `≤`, `⊥ ⊤ ⊓ ⊔`, `ker`, `range`, `map`, `comap`, `subgroupOf`, `zpowers`, `closure`, `Subgroup.gi`, `Normal`, `normalClosure`, `H * N` | `Algebra/Group/Subgroup/` |
| `Algebra/GroupTheory/Center.lean` | `center G` | `GroupTheory/Subgroup/Center` |
| `Algebra/GroupTheory/Centralizer.lean` | `centralizer s` | `GroupTheory/Subgroup/Centralizer` |
| `Algebra/GroupTheory/Coset.lean` | `a • s` and `op a • s`, translating sets, left and right cosets, normal iff they agree, `leftRel`, `G ⧸ H` as the set of left cosets (`QuotientGroup.mk`, `eq`, `induction_on`), `G ≃ (G ⧸ H) × H` | `GroupTheory/Coset/{Defs,Basic}`, `Algebra/Group/Pointwise/Set/Basic` |
| `Algebra/Exact/Basic.lean` | exact pairs `Function.MulExact`; `ker g = range f` | `Algebra/Exact/Basic` |
| `Algebra/Quotient.lean` | the notation `A ⧸ b` (`HasQuotient`) | `Algebra/Quotient` |
| `Algebra/GroupTheory/QuotientGroup/` | `G ⧸ N` as a group, `lift`, `map`, the three isomorphism theorems, the correspondence theorem | `GroupTheory/QuotientGroup/{Defs,Basic}` |
| `Algebra/GroupTheory/Out.lean` | `Inn G`, `Out G`, `G ⧸ center G ≃* Inn G` | (not in Mathlib; uses `MulAut.conj.range`) |
| `Algebra/GroupTheory/GroupAction.lean` | `MulAction`, `orbit`, `stabilizer`, `orbitRel`, orbit–stabilizer, `toPerm`, Cayley | `Algebra/Group/Action/{Defs,Basic,End,Faithful}`, `GroupTheory/GroupAction/{Defs,Quotient}`, `GroupTheory/Perm/Subgroup` |
| `Algebra/GroupTheory/Simple.lean` | `IsSimpleGroup` | `GroupTheory/Subgroup/Simple` |
| `Exercises/` | exercise sheets, stated with the library above | |
| `Applications/README.md` | leaf applications (Rubik's cube, chemistry, finite-dimensional QM, …), outside `Algebra`'s Mathlib scope; roadmap only, no Lean yet | `Archive/` (the role, not the content) |

| File | Contents |
|---|---|
| `Tools/Detective.lean` | Detective: the import graph: `lake exe detective` |
