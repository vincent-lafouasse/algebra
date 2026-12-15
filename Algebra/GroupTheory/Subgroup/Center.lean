import Algebra.Group.Subgroup.Basic

/-! # The center

Mathlib: `Mathlib/GroupTheory/Subgroup/Center.lean`.

`center G` is the set of elements that commute with everything. -/

universe u v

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

-- (not in Mathlib: there `mem_center_iff` below, with the products written out)
theorem mem_center_iff_commute {x : G} : x ∈ center G ↔ ∀ g : G, Commute x g :=
  Iff.rfl

theorem mem_center_iff {z : G} : z ∈ center G ↔ ∀ g, g * z = z * g :=
  have hab : z ∈ center G ↔ ∀ g : G, Commute z g := mem_center_iff_commute
  have hbc : (∀ g : G, Commute z g) ↔ (∀ g : G, g * z = z * g) :=
    forall_congr' λ g => Iff.trans Commute.symm_iff (commute_iff_eq g z)
  Iff.trans hab hbc

instance : (center G).Normal :=
  have h : ∀ n, n ∈ (center G) → ∀ g : G, g * n * g⁻¹ ∈ (center G) := by
    intro n hn g
    have hcomm : Commute n g := hn g
    rw [Commute.eq hcomm.symm]
    rw [mul_inv_cancel_right]
    exact hn
  Normal.mk h

theorem normal_of_le_center {H : Subgroup G} (hH : H ≤ Subgroup.center G) : H.Normal :=
  sorry

theorem center_le_normalizer (s : Set G) : center G ≤ normalizer s :=
  sorry

section Hom

variable {H : Type v} [Group H]

-- Mathlib: `{F} [FunLike F G H] [MonoidHomClass F G H] {f : F}`
theorem map_center_le_center {f : G →* H} (hf : Function.Surjective f) :
    map f (center G) ≤ center H :=
  sorry

-- Mathlib: `{F} [FunLike F G H] [MonoidHomClass F G H] {f : F}`
theorem comap_center_le_center {f : G →* H} (hf : Function.Injective f) :
    comap f (center H) ≤ center G :=
  sorry

end Hom

end Subgroup

theorem CommGroup.center_eq_top {G : Type u} [CommGroup G] : Subgroup.center G = ⊤ := by
  refine le_antisymm le_top ?_
  intro x _
  rw [Subgroup.mem_center_iff_commute]
  intro g
  exact Commute.all x g

-- (not in Mathlib) conjugation by g is the identity exactly when g is central
theorem MulAut.ker_conj {G : Type u} [Group G] : MulAut.conj.ker = Subgroup.center G := by
  apply Subgroup.ext
  intro z
  rw [MonoidHom.mem_ker]
  rw [MulEquiv.ext_iff]
  rw [Subgroup.mem_center_iff]
  apply forall_congr'
  intro g
  rw [@conj_apply]
  rw [@one_apply]
  rw [@mul_inv_eq_iff_eq_mul]
  exact eq_comm

end My
