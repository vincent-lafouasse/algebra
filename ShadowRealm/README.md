# ShadowRealm

Files that are all stubs and that nothing in `Base`, `Algebra` or `Exercises` imports, set aside
so the libraries show only what is being worked on. The tree mirrors the root:
`ShadowRealm/Base/A/B.lean` belongs at `Base/A/B.lean`. Nothing here is built.

To bring a file back: move it to the same path at the root, add its `import` to `Base.lean` or
`Algebra.lean`, and move its row below back to the layout table in the root `README.md`. Its
imports may include other files still here: bring those first. Their entries in `ROADMAP.md`
(○, stubbed) still apply.

Not here: all-stub files that a live file imports (`Pow`, `Opposite`, `Subgroup/Closure`,
`Subgroup/ZPowers`, `Units/Equiv`, `Center`, `Finite/Defs`, `Nontrivial/Defs`, `Fin/Embedding`,
`CompleteLattice/Defs`, `Order/Hom/Basic`).

| File | Contents | Mathlib |
|---|---|---|
| `Base/Basic/ExistsUnique.lean` | `∃! x, p x` and `∃! x ∈ s, p x` (core has no `∃!`) | `Basic/ExistsUnique` |
| `Base/SetTheory/Cardinal/Finite.lean` | `Nat.card α`: the number of elements, `0` if infinite; without `Cardinal` | `SetTheory/Cardinal/Finite` |
| `Base/Logic/Relation.lean` | `ReflTransGen`, `EqvGen`, `Join`; `Quot.eq` for any relation | `Logic/Relation`, `Data/Quot` |
| `Base/Logic/SchroederBernstein.lean` | injections both ways give a bijection | `SetTheory/Cardinal/SchroederBernstein` |
| `Base/Data/Set/Lattice.lean` | `Set α` as a complete lattice (`⊔ = ∪`, `sSup` = union of a family) and a Boolean algebra (`sᶜ`) | `Order/BooleanAlgebra/Set`, `Data/Set/Lattice` |
| `Base/Order/Max.lean` | `IsMax`, `IsTop`, `Maximal` | `Order/Max`, `Order/Minimal` |
| `Base/Order/Bounds/Defs.lean` | `upperBounds`, `BddAbove`, `IsLeast`, `IsLUB` and duals | `Order/Bounds/{Defs,Basic}` |
| `Base/Order/Disjoint.lean` | `Disjoint a b`, `Set.disjoint_left` | `Order/Disjoint`, `Data/Set/Disjoint` |
| `Base/Order/Closure.lean` | `ClosureOperator`, `GaloisConnection.closureOperator` | `Order/Closure` |
| `Base/Order/FixedPoints.lean` | Knaster–Tarski: `OrderHom.lfp`, `gfp` | `Order/FixedPoints`, `Logic/Function/Defs`, `Dynamics/FixedPoints/Defs` |
| `Base/Order/Zorn.lean` | `IsChain`, `zorn_le`, `zorn_subset` | `Order/Preorder/Chain`, `Order/Zorn` |
| `Base/Order/ModularLattice.lean` | `IsModularLattice`, the diamond isomorphism | `Order/ModularLattice` |
| `Base/Order/BooleanAlgebra/Defs.lean` | `BooleanAlgebra`: complements `xᶜ`, De Morgan | `Order/BooleanAlgebra/{Defs,Basic}`, `Order/Heyting/Basic` |
| `Base/Order/Setoid/Partition.lean` | equivalence relations are partitions: `classes`, `mkClasses`, `IsPartition` | `Order/Setoid/Partition` |
| `Algebra/Group/Prod.lean` | `G × H`, `fst`, `snd`, `inl`, `inr`, `MonoidHom.prod` | `Algebra/Notation/Prod`, `Algebra/Group/Prod` |
| `Algebra/Group/TypeTags/Basic.lean` | `Multiplicative α`, the group `Multiplicative ℤ` | `Algebra/Group/TypeTags/Basic` |
| `Algebra/Group/Pi.lean` | products of families `∀ i, f i`, `Pi.evalMonoidHom`, `MonoidHom.pi` | `Algebra/Notation/Pi/Defs`, `Algebra/Group/Pi/{Basic,Hom}` |
| `Algebra/Group/Pointwise/Set.lean` | products of sets `s * t` | `Algebra/Group/Pointwise/Set/Basic` |
| `Algebra/GroupTheory/Centralizer.lean` | `centralizer s` | `GroupTheory/Subgroup/Centralizer` |
| `Algebra/GroupTheory/ConjAct.lean` | conjugation as an action: orbits = classes, stabilizers = centralizers | `GroupTheory/GroupAction/ConjAct` |
| `Algebra/GroupTheory/Commutator.lean` | `⁅g, h⁆`, `⁅H, K⁆`, the commutator subgroup `commutator G` | `Algebra/Group/Commutator`, `GroupTheory/Commutator/Basic` |
| `Algebra/GroupTheory/Abelianization.lean` | `Gᵃᵇ = G ⧸ G'` and its universal property | `GroupTheory/Abelianization/Defs` |
| `Algebra/GroupTheory/Solvable.lean` | `derivedSeries`, `IsSolvable`, closure under subgroups, quotients, extensions | `GroupTheory/Solvable` |
| `Algebra/GroupTheory/SemidirectProduct.lean` | `N ⋊[φ] G`, `inl`, `inr`, `rightHom`, `lift` | `GroupTheory/SemidirectProduct` |
| `Algebra/GroupTheory/DoubleCoset.lean` | `H a K`, `H \ G / K` | `GroupTheory/DoubleCoset` |
| `Algebra/GroupTheory/FreeGroup/` | `FreeGroup α`, reduction, `lift`, reduced words | `GroupTheory/FreeGroup/{Basic,Reduce}` |
| `Algebra/GroupTheory/PresentedGroup.lean` | `⟨α \| rels⟩`, `toGroup` | `GroupTheory/PresentedGroup` |
| `Algebra/GroupTheory/Examples.lean` | `PUnit`, `Bool` under xor, `ℤ ⧸ 2ℤ ≃* Bool` | (not in Mathlib) |
| `Algebra/Group/Subgroup/Basic.lean` | `normalClosure` | `Algebra/Group/Subgroup/Basic` |
| `Algebra/Group/Subgroup/Pointwise.lean` | `H * N`, `H ⊔ N` with `N` normal | `Algebra/Group/Subgroup/Pointwise` |
