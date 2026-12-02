import Algebra.Group.Subgroup.Normal
import Algebra.Group.Commute

/-! # The center

Mathlib: `Mathlib/GroupTheory/Subgroup/Center.lean`.

`center G` is the set of elements that commute with everything. -/

universe u

namespace My

namespace Subgroup

variable (G : Type u) [Group G]

def center : Subgroup G where
  carrier := {x | ∀ g : G, Commute x g}
  mul_mem' := by
    intro a b ha hb x
    exact Commute.mul_left (ha x) (hb x)
  one_mem' := Commute.one_left
  inv_mem' := by
    intro a ha x
    exact Commute.inv_left (ha x)

variable {G}

theorem mem_center_iff {x : G} : x ∈ center G ↔ ∀ g : G, Commute x g :=
  Iff.rfl

instance : (center G).Normal :=
  sorry

end Subgroup

theorem CommGroup.center_eq_top {G : Type u} [CommGroup G] : Subgroup.center G = ⊤ :=
  sorry

-- (not in Mathlib) conjugation by g is the identity exactly when g is central
theorem MulAut.ker_conj {G : Type u} [Group G] :
    (MulAut.conj : G →* MulAut G).ker = Subgroup.center G :=
  sorry

end My
