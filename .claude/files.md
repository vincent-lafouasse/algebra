# File index

Working index of every built file: what it holds and which Mathlib files it mirrors.
Update a row whenever a file is added, moved or gains notable declarations.
The README only describes the libraries at directory level.

| File | Contents | Mathlib |
|---|---|---|
| `Core/Logic/Function.lean` | injective/surjective/bijective, `surjInv`, `invFun`, `swap`; left/right inverses, composition (`Injective.of_comp_iff`, …) | `Logic/Function/{Defs,Basic}` |
| `Core/Logic/Function/Conjugate.lean` | `Function.Semiconj`, `Function.Commute`, `Function.Semiconj₂` | `Logic/Function/Conjugate` |
| `Core/Logic/Equiv.lean` | bijections `α ≃ β`, permutations `Equiv.Perm α`; `Quot.congr`, `Quotient.congr`; `symm`/`trans` lemmas, `arrowCongr`, `conj`, `equivCongr`, `permCongr` | `Logic/Equiv/Defs` |
| `Core/Logic/Equiv/Set.lean` | `Equiv.image_eq_preimage_symm`: image under `e` = preimage under `e.symm`; `Equiv.image`, `setCongr`, `ofInjective` | `Logic/Equiv/Set` |
| `Core/Logic/Relation.lean` | `ReflTransGen` (cases, `head_induction_on`), `EqvGen`, `Join` (`Std.Symm`, `Std.Refl` instances), `church_rosser` | `Logic/Relation` |
| `Core/Logic/Pairwise.lean` | `Pairwise r`, `Set.Pairwise` | `Logic/Pairwise` |
| `Core/Basic/Nontrivial/Defs.lean` | `Nontrivial α`: two distinct elements | `Basic/Nontrivial/Defs` |
| `Core/Basic/IsEmpty/Defs.lean` | `IsEmpty α`: no elements; instances for `False`, `Fin 0`, products, sums, subtypes, quotients; `isEmptyElim` | `Basic/IsEmpty/Defs` |
| `Core/Basic/Unique.lean` | `Unique α`: exactly one term, `default`; `Unique.mk'`, `∃!` and subsingleton forms, `Pi`, `Option`, `Subtype`, `Fin 1` instances | `Basic/Unique` |
| `Core/Basic/Finite/Defs.lean` | `Finite α` (in bijection with some `Fin n`), `Infinite α`, `Set.Finite`, `Set.Infinite` | `Basic/Finite/Defs` |
| `Core/Data/Fin/Pigeonhole.lean` | pigeonhole: `le_of_injective`, `le_of_surjective` | `Data/Fin/Pigeonhole` |
| `Core/Data/Fin/Embedding.lean` | `Fin m ≃ Fin n` forces `m = n` | `Data/Fin/Embedding` |
| `Core/Data/Set.lean` | `Set α`, `{x \| p x}`, `⊆` (= `≤`, a partial order), `{a}`, `univ`, `∅`, `∩ ∪ \`, `↥s`, `Set.Nonempty`, `f '' s`, `f ⁻¹' t`, `range f` (domain a `Sort`), `rangeFactorization`, `sᶜ`; emptiness, `univ`, `∪`/`∩` algebra and distributivity | `Data/Set/{Defs,Basic,Operations,Insert}` |
| `Core/Basic/SetLike/Basic.lean` | `SetLike A B`: structures with an injective coercion to `Set B`; `ext'`, `mem_coe`; `≤` as inclusion (`IsMemLE`, `PartialOrder.ofSetLike`) | `Basic/SetLike/Basic` |
| `Core/Basic/ExistsUnique.lean` | `∃! x, p x` and `∃! x ∈ s, p x` (core has no `∃!`) | `Basic/ExistsUnique` |
| `Core/Data/Set/Image.lean` | lemmas on images, preimages and ranges, `image_subset_iff`, `Set.image_preimage` | `Data/Set/Image`, `Data/Set/Lattice/Image` |
| `Core/Data/Set/Lattice.lean` | `Set α` as a complete lattice (`⊔ = ∪`, `⊤ = univ`, …) | `Data/Set/Basic`, `Data/Set/BooleanAlgebra` (layered here) |
| `Core/Data/Set/Lattice/Indexed.lean` | `⋃ i`, `⋂ i`: membership, inclusion, monotonicity, De Morgan, distributivity | `Data/Set/Lattice/Indexed` |
| `Core/Order/SetNotation.lean` | `iSup`/`iInf` (`⨆`, `⨅`); `sSup`, `sInf` on sets; `⋃₀`, `⋂₀`; `iUnion`/`iInter` (`⋃ i`, `⋂ i`) | `Order/SetNotation` |
| `Core/Order/BooleanAlgebra/Set.lean` | `Set α` as a Boolean algebra; complement lemmas, De Morgan for sets | `Order/BooleanAlgebra/Set` |
| `Core/Data/Set/Disjoint.lean` | `Set.disjoint_left`: disjoint sets share no element; `∪`/`∩` and `Disjoint` | `Data/Set/Disjoint` |
| `Core/Data/Set/Function.lean` | `MapsTo`, `InjOn`, `SurjOn`, `BijOn`, `EqOn`, `InvOn`, `BijOn.equiv`; monotonicity, `∅`, `id` | `Data/Set/Function` |
| `Core/Data/Nat/Notation.lean` | the notation `ℕ` for `Nat` | `Data/Nat/Notation` |
| `Core/Data/Int/Notation.lean` | the notation `ℤ` for `Int` | `Data/Int/Notation` |
| `Core/Data/Int.lean` | `Int.induction_on`, `negSucc` stepping facts | `Data/Int/Init` |
| `Core/Data/Quot.lean` | `⟦a⟧`, `Setoid.ext`, `Quotient.eq`, `Quotient.map₂`, `Quotient.out`, `Quot.map`, `Quot.eq` for any relation; root aliases so that `q.out` works on core's `Quot`, `Quotient` | `Data/Quot` |
| `Core/Order/Notation.lean` | `⊥`, `⊤`, `⊓`, `⊔`, `ᶜ` | `Order/Notation` |
| `Core/Order/Defs/PartialOrder.lean` | `Preorder`, `PartialOrder`, `<` (`lt_iff_le_not_ge`), `≤` as `<` or `=`, `WCovBy` `⩿`, `CovBy` `⋖` | `Order/Defs/PartialOrder` |
| `Core/Order/Defs/LinearOrder.lean` | `LinearOrder`: total, decidable `≤`, `min`/`max`/`compare`; the `min`/`max` lemmas | `Order/Defs/LinearOrder` |
| `Core/Order/Basic.lean` | `Preorder.lift`, `PartialOrder.lift`; the order on subtypes; `≤`/`<`/`=` between two elements; `DenselyOrdered` | `Order/Basic` |
| `Core/Order/Interval/Set/Defs.lean` | intervals `Set.Ioo`, `Ico`, `Ioc`, `Icc`, `Ioi`, `Ici`, `Iio`, `Iic`; `Set.OrdConnected` | `Order/Interval/Set/Defs` |
| `Core/Order/Monotone/Defs.lean` | `Monotone`, `Antitone`, `StrictMono`, `StrictAnti` and their `…On s` versions | `Order/Monotone/Defs` |
| `Core/Order/GaloisConnection/Defs.lean` | `GaloisConnection l u`, `GaloisInsertion`, `GaloisCoinsertion`; uniqueness of adjoints, `⊤`/`⊥` | `Order/GaloisConnection/Defs` |
| `Core/Order/Hom/Basic.lean` | order isomorphisms `α ≃o β` (`refl`, `symm`, `trans`), order homs `α →o β` (`id`, `comp`, pointwise order) | `Order/Hom/Basic` |
| `Core/Order/BoundedOrder.lean` | `OrderTop`, `OrderBot`, `BoundedOrder`, `le_top`, `bot_le`, `inf_top_eq`, `sup_bot_eq`, …; `⊤` vs `IsTop`/`IsMax`/`<` | `Order/BoundedOrder/Basic`, `Order/BoundedOrder/Lattice` |
| `Core/Order/Defs/Lattice.lean` | `SemilatticeSup`, `SemilatticeInf`, `Lattice`, `DistribLattice` | `Order/Defs/Lattice` |
| `Core/Order/BooleanAlgebra/Defs.lean` | `GeneralizedBooleanAlgebra`, `BooleanAlgebra`: complements `xᶜ`, `isCompl_compl`, De Morgan | `Order/BooleanAlgebra/{Defs,Basic}`, `Order/Heyting/Basic` |
| `Core/Order/BooleanAlgebra/Basic.lean` | `GeneralizedBooleanAlgebra.toOrderBot`; `\` against `⊓`, `⊔`, `Disjoint`; complement lemmas (`compl_eq_iff_isCompl`, `compl_le_self`, …) | `Order/BooleanAlgebra/Basic` |
| `Core/Order/CompleteLattice/Defs.lean` | `CompleteSemilatticeSup`/`Inf` (`isLUB_sSup`, `isGLB_sInf` as fields), `CompleteLattice`; `sSup_le_sSup`, `le_iSup_iff` and duals | `Order/CompleteLattice/Defs` |
| `Core/Order/CompleteLattice/Basic.lean` | indexed `⨆`/`⨅` in complete lattices: `le_iSup`, `iSup_le`, `iSup_mono`, `iSup_comm`, `iSup_sup_eq` and duals | `Order/CompleteLattice/Basic` |
| `Core/Order/Max.lean` | `IsMax`, `IsTop`, `NoMaxOrder`, `NoTopOrder` and duals; `Maximal`, `Minimal` (over `LE`) | `Order/Max`, `Order/Defs/Unbundled` (`Maximal`, deferred) |
| `Core/Order/Minimal.lean` | lemmas on `Minimal`/`Maximal`: through `<`, uniqueness, `IsLeast`, `Icc`, sets by inclusion | `Order/Minimal` |
| `Core/Order/Antichain.lean` | `IsAntichain r s`: pairwise unrelated; maximal elements form an antichain; `IsStrongAntichain` | `Order/Antichain` |
| `Core/Order/Cover.lean` | lemmas on the covering relation `a ⋖ b` (Hasse edges), weak covering `a ⩿ b` | `Order/Cover` |
| `Core/Order/Atoms.lean` | `IsAtom`, `IsCoatom`, `IsAtomic`, `IsCoatomic`, `IsSimpleOrder` | `Order/Atoms` |
| `Core/Data/Nat/Basic.lean` | `Nat` as a `LinearOrder` | `Data/Nat/Basic` |
| `Core/Data/Int/Order/Basic.lean` | `Int` as a `LinearOrder` | `Data/Int/Order/Basic` |
| `Core/Order/Bounds/Defs.lean` | `SupSet`, `InfSet`; `upperBounds`, `BddAbove`, `IsLeast`, `IsLUB`, `IsCofinal`, `IsCofinalFor` and duals | `Order/Bounds/{Defs,Basic}` |
| `Core/Order/Bounds/Basic.lean` | bounds under inclusion, unions, intersections; on intervals, singletons, `∅`, `univ`; uniqueness of `IsLUB`; `IsLUB.exists_between` | `Order/Bounds/Basic` |
| `Core/Order/Disjoint.lean` | `Disjoint a b`, `Codisjoint a b`, `disjoint_iff`, `codisjoint_iff`, `Disjoint.mono`, `disjoint_sup_left` and duals, `Disjoint.le_of_codisjoint`, `IsCompl` (uniqueness, `IsCompl.le_left_iff`, …), `ComplementedLattice` | `Order/Disjoint` |
| `Core/Order/Setoid/Basic.lean` | `Setoid.ker f`, the first isomorphism theorem for sets; the order on setoids, `Setoid.completeLattice`, `Setoid.comap` | `Order/Setoid/Basic` |
| `Core/Order/Setoid/Partition.lean` | equivalence relations are partitions: `classes`, `mkClasses`, `IsPartition` | `Order/Setoid/Partition` |
| `Core/SetTheory/Cardinal/Finite.lean` | `Nat.card α`: the number of elements, `0` if infinite; without `Cardinal` | `SetTheory/Cardinal/Finite` |
| `Algebra/Regular/Defs.lean` | `IsLeftRegular`, `IsRightRegular`, `IsRegular` | `Algebra/Regular/Defs` |
| `Algebra/Group/Semigroup.lean` | `Semigroup`, `CommMagma`, `CommSemigroup`, cancellation mixins, `IsMulCommutative` (`is_comm` an instance), `SemiconjBy` | `Algebra/Group/Semigroup` |
| `Algebra/Group/Monoid.lean` | `MulOneClass`, `Monoid`, `CommMonoid`, cancellative monoids | `Algebra/Group/Monoid` |
| `Algebra/Order/Monoid/Unbundled/Defs.lean` | `CovariantClass`, `MulLeftMono`, `MulLeftReflectLE` and siblings, additive copies; covariance plumbing (`rel_iff_cov`, `Group.covconv`, `covariant_flip_iff`, …) | `Algebra/Order/Monoid/Unbundled/Defs` |
| `Algebra/Order/Monoid/Unbundled/Basic.lean` | `mul_le_mul_right`, `mul_le_mul_iff_left` (with additive copies), `mul_le_mul'`, strict and mixed forms, products against `1`, `min`/`max`, `Monotone.mul'` and siblings, `MulLECancellable`; ℕ and ℤ instances | `Algebra/Order/Monoid/Unbundled/Basic` |
| `Algebra/Order/Monoid/Defs.lean` | `IsOrderedMonoid`, `IsOrderedCancelMonoid`; `a * a` against `1` in a linear order | `Algebra/Order/Monoid/Defs` |
| `Algebra/Group/Defs.lean` | `Group`, `CommGroup`, `Group.toCancelMonoid`, finite cancellative monoids are groups | `Algebra/Group/Defs` |
| `Algebra/Group/Quasigroup.lean` | `Quasigroup`, `Loop`; groups are the associative loops | not in Mathlib |
| `Algebra/Group/MinimalAxioms.lean` | `Group.ofLeftAxioms`, `Group.ofRightAxioms` | `Algebra/Group/MinimalAxioms` |
| `Algebra/Group/Basic.lean` | `Semigroup.to_isAssociative`, commutative-semigroup rearrangements, monoid lemmas, `inv_unique`, then cancellation, inverses | `Algebra/Group/{Defs,Basic}` |
| `Algebra/Group/Commute.lean` | `Commute a b` (`SemiconjBy a b b`) | `Algebra/Group/Commute/{Defs,Basic}` |
| `Algebra/Group/Pow.lean` | `g ^ n` (Nat and Int); split pending | none; spread over `Group/Monoid`, `…/DivInvMonoid`, `…/Basic`, `…/Commute/Defs`, `…/Commute/Basic` |
| `Algebra/Group/Hom.lean` | monoid homomorphisms `M →* N` over `MulOneClass` (`map_pow` for monoids; `map_inv`, `mk'` for groups), `copy`, `inverse`, the trivial hom `1`, cancelling surjections and injections | `Algebra/Group/Hom/Defs` |
| `Algebra/Group/Equiv.lean` | isomorphisms `G ≃* H`; moving `e`, `e.symm` across equations; `MonoidHom.toMulEquiv` from two inverse homs | `Algebra/Group/Equiv/Defs` |
| `Algebra/Opposites.lean` | the type `αᵐᵒᵖ`, `op`, `unop`; `Nontrivial`, `Inhabited`, `Subsingleton`, `Unique`, `IsEmpty`, `DecidableEq`; `1`, `*` (reversed), `⁻¹`, `op_mul`, `op_one`, `op_inv` | `Algebra/Opposites` |
| `Algebra/Group/Opposite.lean` | `αᵐᵒᵖ` as a semigroup, monoid (cancellative, commutative), group; powers, `SemiconjBy.op`, `Commute.op` | `Algebra/Group/Opposite` |
| `Algebra/Notation/Bracket.lean` | the notation `⁅x, y⁆` | `Algebra/Notation/Bracket` |
| `Algebra/Group/Units/Defs.lean` | units `Mˣ`, a group; `IsUnit`, `IsUnit.unit` | `Algebra/Group/Units/Defs` |
| `Algebra/Group/Units/Equiv.lean` | translations `Equiv.mulLeft`/`mulRight`, `Group.mulLeft_bijective`; `toUnits`, `Units.mulLeft`/`mulRight` | `Algebra/Group/Units/Equiv` |
| `Algebra/Group/End.lean` | the group `Perm α`, how translations compose, `MulAut G`, `MulAut.conj`; powers fixing points, `subtypePerm`, `MulAut.toPerm` | `Algebra/Group/End` |
| `Algebra/Group/Conj.lean` | `IsConj`, `ConjClasses`, `conjugatesOf` (monoids); `isConj_iff`, `conj` (groups) | `Algebra/Group/Conj` |
| `Algebra/Group/Pointwise/Set.lean` | products of sets `s * t`, `s⁻¹`, `1 = {1}`; emptiness, singletons, `∪`/`∩`; translating sets (`image_mul_left`, …); `a • t` for any `SMul α β` | `Algebra/Group/Pointwise/Set/{Basic,Scalar}` |
| `Algebra/Group/Action.lean` | `•` from `*` (`smul_eq_mul`, `Mul.toSMulMulOpposite`), `MulAction` over a monoid, `FaithfulSMul`, `toPerm`, `toPermHom`; a monoid on itself, `Gᵐᵒᵖ` on `G`, `MulAut G` on `G`; `SMulCommClass`, `IsScalarTower` | `Algebra/Group/Action/{Defs,Basic,End,Faithful,Opposite}` |
| `Algebra/Group/Subgroup/` | `Subgroup`, `≤`, `⊥ ⊤ ⊓ ⊔`, `closure`, `Subgroup.gi`, the complete lattice, `iSup_eq_closure`, `ker`, `range`, `map`, `comap`, `subgroupOf`, `inclusion`, `eqLocus`, `ofInjective`, `zpowers`, `Normal`, `normalizer`, `normalClosure`, `H ⊔ N` with `N` normal, actions of subgroups | `Algebra/Group/Subgroup/` |
| `Algebra/GroupTheory/Subgroup/Center.lean` | `center G`; image and preimage under homs | `GroupTheory/Subgroup/Center` |
| `Algebra/GroupTheory/Subgroup/Centralizer.lean` | `centralizer s`; antitone, `≤ normalizer` | `GroupTheory/Subgroup/Centralizer` |
| `Algebra/GroupTheory/Coset.lean` | `a • s` and `op a • s` read through `*`, left and right cosets, normal iff they agree, `leftRel`, `G ⧸ H` as the set of left cosets (`QuotientGroup.mk`, `eq`, `induction_on`), `G ≃ (G ⧸ H) × H` | `GroupTheory/Coset/{Defs,Basic}` |
| `Algebra/Exact/Basic.lean` | exact pairs `Function.MulExact`; `ker g = range f`; composites are `1` | `Algebra/Exact/Basic` |
| `Algebra/Quotient.lean` | the notation `A ⧸ b` (`HasQuotient`) | `Algebra/Quotient` |
| `Algebra/GroupTheory/QuotientGroup/` | `G ⧸ N` as a group (commutative for `G` commutative), `lift`, `map`, `congr`, `G ⧸ ⊥ ≃* G`, the three isomorphism theorems, the correspondence theorem | `GroupTheory/QuotientGroup/{Defs,Basic}` |
| `Algebra/GroupTheory/Out.lean` | `Inn G`, `Out G`, `G ⧸ center G ≃* Inn G` | (not in Mathlib; uses `MulAut.conj.range`) |
| `Algebra/GroupTheory/GroupAction.lean` | `orbit`, `stabilizer`, `fixedPoints`, `orbitRel`, orbit–stabilizer; `fixedBy` | `GroupTheory/GroupAction/{Defs,Quotient}` |
| `Algebra/GroupTheory/Perm/Subgroup.lean` | Cayley's theorem, `Equiv.Perm.subgroupOfMulAction` | `GroupTheory/Perm/Subgroup` |
| `Algebra/GroupTheory/Subgroup/Simple.lean` | `IsSimpleGroup` | `GroupTheory/Subgroup/Simple` |
| `Core/Topology/Defs/Basic.lean` | `TopologicalSpace` by open sets; `IsClosed`, `interior`, `closure`, `frontier`, `Dense`, `IsLocallyClosed`, `coborder`, `Continuous`, open and closed maps; `IsOpen[t]`-style notation | `Topology/Defs/Basic` |
| `Core/Topology/Basic.lean` | open sets under unions (`⋃₀`, `⋃ i`) and finite intersections, closed sets dually; `isOpen_compl_iff`; `TopologicalSpace.ext`; sets `{x \| p x}`, `IsLocallyClosed` | `Topology/Basic` |
| `Core/Topology/Closure.lean` | `interior`, `closure`: interface, monotonicity, idempotence, complements, `mem_closure_iff`; `Dense` | `Topology/Closure` |
| `Core/Topology/Continuous.lean` | `continuous_def`, `id`, composition, constants, closed-set form; against interior/closure, `DenseRange` | `Topology/Continuous` |
| `Core/Topology/Order.lean` | complete lattice of topologies (finer is smaller), `generateFrom`, `DiscreteTopology` (`⊥`), `IndiscreteTopology` (`⊤`), `dense_discrete` | `Topology/Order` |
| `Exercises/` | exercise sheets, stated with the library above | |
| `Applications/README.md` | leaf applications (Rubik's cube, chemistry, finite-dimensional QM, …), outside `Algebra`'s Mathlib scope; roadmap only, no Lean yet | `Archive/` (the role, not the content) |

| File | Contents |
|---|---|
| `Base/Tactic/Lemma.lean` | the `lemma` command (Mathlib: `Tactic/Lemma`); empty so far |
| `Tools/Detective.lean` | Detective: the import graph: `lake exe detective` |

## ShadowRealm

Unbuilt all-stub files, at the path they will take when brought back.

| File | Contents | Mathlib |
|---|---|---|
| `Core/Logic/SchroederBernstein.lean` | injections both ways give a bijection | `SetTheory/Cardinal/SchroederBernstein` |
| `Core/Order/Closure.lean` | `ClosureOperator`, `GaloisConnection.closureOperator` | `Order/Closure` |
| `Core/Order/FixedPoints.lean` | Knaster–Tarski: `OrderHom.lfp`, `gfp` | `Order/FixedPoints`, `Logic/Function/Defs`, `Dynamics/FixedPoints/Defs` |
| `Core/Order/Zorn.lean` | `IsChain`, `zorn_le`, `zorn_subset` | `Order/Preorder/Chain`, `Order/Zorn` |
| `Core/Order/ModularLattice.lean` | `IsModularLattice`, the diamond isomorphism | `Order/ModularLattice` |
| `Core/Order/Defs/Unbundled.lean` | `IsTrans`, `IsPreorder`, `IsPartialOrder`, `IsLinearOrder` for a relation `r`; `IsLowerSet`, `LowerSet`, upper duals | `Order/Defs/Unbundled` |
| `Core/Order/Antisymmetrization.lean` | `AntisymmRel`, the quotient of a preorder by `a ≤ b ∧ b ≤ a`, a partial order | `Order/Antisymmetrization` |
| `Core/Order/Extension/Linear.lean` | Szpilrajn: every partial order extends to a linear order | `Order/Extension/Linear` |
| `Core/Order/Concept.lean` | polars of a relation, formal concepts, their complete lattice | `Order/Concept` |
| `Core/Order/Completion.lean` | Dedekind–MacNeille: `DedekindCut α`, `principal`, a complete lattice is its own completion | `Order/Completion` |
| `Core/Order/BourbakiWitt.lean` | `NonemptyChain` (a `SetLike`), chain-complete partial orders; an inflationary map has a fixed point | `Order/BourbakiWitt` |
| `Core/Order/OmegaCompletePartialOrder.lean` | chains `Nat →o α`, `OmegaCompletePartialOrder`, `ωScottContinuous` | `Order/OmegaCompletePartialOrder` |
| `Core/Order/Kleene.lean` | Kleene's fixed-point theorem | `Order/FixedPoints` |
| `Core/Order/IntervalOrder.lean` | interval orders, semiorders, Fishburn's theorem | not in Mathlib |
| `Core/Order/TeichmullerTukey.lean` | families of finite character have maximal elements | `Order/TeichmullerTukey` |
| `Core/Order/Heyting/Basic.lean` | `⇨`, Heyting algebras, Boolean algebras are Heyting | `Order/Notation`, `Order/Heyting/Basic` |
| `Core/Order/SuccPred/Basic.lean` | `SuccOrder`, `PredOrder`: `succ a` covers `a` | `Order/SuccPred/Basic` |
| `Core/Order/Grade.lean` | `GradeOrder`: a grade raised by one along each covering | `Order/Grade` |
| `Core/Order/UpperLower/Basic.lean` | the complete lattice of lower sets, `LowerSet.Iic` | `Order/UpperLower/{CompleteLattice,Principal}` |
| `Core/Order/Irreducible.lean` | `SupIrred` | `Order/Irreducible` |
| `Core/Order/Birkhoff.lean` | Birkhoff: finite posets ↔ finite distributive lattices | `Order/Birkhoff` |
| `Algebra/Group/Prod.lean` | `G × H`, `fst`, `snd`, `inl`, `inr`, `MonoidHom.prod` | `Algebra/Notation/Prod`, `Algebra/Group/Prod` |
| `Algebra/Group/TypeTags/Basic.lean` | `Multiplicative α`, the group `Multiplicative ℤ` | `Algebra/Group/TypeTags/Basic` |
| `Algebra/Group/Ext.lean` | `X.ext` for every class from `Semigroup` to `CommGroup`, `Quasigroup`, `Loop` | `Algebra/Group/Ext`, `Algebra/Group/Monoid` |
| `Algebra/Group/Division.lean` | `InvolutiveInv`, `DivInvMonoid`, `DivisionMonoid`, `DivisionCommMonoid`, `DivInvMonoid.ext` | `Algebra/Group/DivInvMonoid`, `Algebra/Group/Ext` |
| `Algebra/Group/Pi.lean` | products of families `∀ i, f i`, `Pi.evalMonoidHom`, `MonoidHom.pi` | `Algebra/Notation/Pi/Defs`, `Algebra/Group/Pi/{Basic,Hom}` |
| `Algebra/GroupTheory/ConjAct.lean` | conjugation as an action: orbits = classes, stabilizers = centralizers | `GroupTheory/GroupAction/ConjAct` |
| `Algebra/GroupTheory/Commutator.lean` | `⁅g, h⁆`, `⁅H, K⁆`, the commutator subgroup `commutator G` | `Algebra/Group/Commutator`, `GroupTheory/Commutator/Basic` |
| `Algebra/GroupTheory/Abelianization.lean` | `Gᵃᵇ = G ⧸ G'` and its universal property | `GroupTheory/Abelianization/Defs` |
| `Algebra/GroupTheory/Solvable.lean` | `derivedSeries`, `IsSolvable`, closure under subgroups, quotients, extensions | `GroupTheory/Solvable` |
| `Algebra/GroupTheory/SemidirectProduct.lean` | `N ⋊[φ] G`, `inl`, `inr`, `rightHom`, `lift` | `GroupTheory/SemidirectProduct` |
| `Algebra/GroupTheory/DoubleCoset.lean` | `H a K`, `H \ G / K` | `GroupTheory/DoubleCoset` |
| `Algebra/GroupTheory/FreeGroup/` | `FreeGroup α`, reduction, `lift`, reduced words | `GroupTheory/FreeGroup/{Basic,Reduce}` |
| `Algebra/GroupTheory/PresentedGroup.lean` | `⟨α \| rels⟩`, `toGroup` | `GroupTheory/PresentedGroup` |
| `Algebra/GroupTheory/Examples.lean` | `PUnit`, `Bool` under xor, `ℤ ⧸ 2ℤ ≃* Bool` | (not in Mathlib) |
| `Algebra/Group/Subgroup/Pointwise.lean` | `H * N`, `H ⊔ N` with `N` normal | `Algebra/Group/Subgroup/Pointwise` |
