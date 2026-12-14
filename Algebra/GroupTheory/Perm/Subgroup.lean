import Algebra.Group.Action
import Algebra.Group.Subgroup.Map

/-! # Cayley's theorem

Mathlib: `Mathlib/GroupTheory/Perm/Subgroup.lean`.

A faithful action makes `G` isomorphic to a group of permutations (`MulAction.toPermHom` is
injective). Not here: the rest of Mathlib's file, about the ranges of `sumCongrHom`,
`sigmaCongrRightHom` and `subtypeCongrHom` (⇒ `Fintype`). -/

universe u v

namespace My

/-- **Cayley's theorem**, for any faithful action: `G` is isomorphic to a group of
permutations of `H`. With `H = G` acting on itself, the textbook statement. -/
noncomputable def Equiv.Perm.subgroupOfMulAction (G : Type u) (H : Type v) [Group G] [MulAction G H]
    [FaithfulSMul G H] : G ≃* (MulAction.toPermHom G H).range :=
  sorry

end My
