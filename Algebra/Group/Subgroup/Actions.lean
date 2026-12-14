import Algebra.Group.Action
import Algebra.Group.Subgroup.Defs

/-! # Actions of subgroups

Mathlib: `Mathlib/Algebra/Group/Subgroup/Actions.lean`.

A subgroup acts wherever `G` does, by restriction. Not here: the `SMulCommClass`,
`IsScalarTower` and `DistribMulAction` instances. -/

universe u v

namespace My

section

variable {G : Type u} [Group G]

-- a subgroup acts wherever `G` does, by restriction. With `G` acting on itself, the orbit of
-- `x` under `H` is the right coset `H x`.
instance Subgroup.mulAction {α : Type v} [MulAction G α] (H : Subgroup G) : MulAction H α :=
  sorry

theorem Subgroup.smul_def {α : Type v} [MulAction G α] {H : Subgroup G} (h : H) (a : α) :
    h • a = h.val • a :=
  sorry

theorem Subgroup.mk_smul {α : Type v} [MulAction G α] {H : Subgroup G} (g : G) (hg : g ∈ H)
    (a : α) : (⟨g, hg⟩ : H) • a = g • a :=
  sorry

-- a restriction of a faithful action is faithful
instance {α : Type v} [MulAction G α] [FaithfulSMul G α] (H : Subgroup G) : FaithfulSMul H α :=
  sorry

end

end My
