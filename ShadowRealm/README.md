# ShadowRealm

Files that are all stubs and that nothing in `Core`, `Algebra` or `Exercises` imports, set aside
so the libraries show only what is being worked on. The tree mirrors the root:
`ShadowRealm/Core/A/B.lean` belongs at `Core/A/B.lean`. Nothing here is built.

To bring a file back: move it to the same path at the root, add its `import` to `Core.lean` or
`Algebra.lean`, and move its row below back to the layout table in the root `README.md`. Its
imports may include other files still here: bring those first. Their entries in `ROADMAP.md`
(○, stubbed) still apply.

Not here: all-stub files that a live file imports.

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
| `Core/Order/BourbakiWitt.lean` | chain-complete partial orders; an inflationary map has a fixed point | `Order/BourbakiWitt` |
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
