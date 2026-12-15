import Algebra.Quotient
import Core.Data.Quot
import Algebra.Group.Opposite
import Algebra.Group.Subgroup.Basic
import Core.Logic.Equiv.Set

/-! # Cosets

Mathlib: `Mathlib/GroupTheory/Coset/Defs.lean`, `Mathlib/GroupTheory/Coset/Basic.lean`,
`Mathlib/Algebra/Group/Pointwise/Set/Basic.lean` (for `a • s`).

The left coset `aH` is written `a • (H : Set G)`: the set `a • s = {a * y | y ∈ s}`. The right
coset `Ha` is written `op a • (H : Set G)`, an action of `Gᵐᵒᵖ`: the set `{y * a | y ∈ s}`.
(Mathlib only turns on `a • s` for sets after `open Pointwise`.)

The two decompositions of `G` agree exactly when `H` is normal (`normal_iff_eq_cosets`): Galois's
*décomposition propre*, the first notion in his letter to Chevalier.

`leftRel H` is the relation "same left coset", `x ~ y ↔ x⁻¹ * y ∈ H`, packaged as a
`Setoid`.
Its quotient is `G ⧸ H`, the set of left cosets (below); for `N` normal, it is a group
(`Algebra/GroupTheory/QuotientGroup/Defs.lean`). -/

universe u

namespace My

/-! ### `a • s` -/

instance Set.smulSet {α : Type u} [Mul α] : SMul α (Set α) :=
  SMul.mk λ a s => {x | ∃ y, y ∈ s ∧ a * y = x}

theorem Set.mem_smul_set {α : Type u} [Mul α] {a : α} {s : Set α} {x : α} :
    x ∈ a • s ↔ ∃ y ∈ s, a * y = x :=
  Iff.rfl

-- `a • s` is the image of `s` under left translation by `a` (Mathlib: `Set.image_smul`,
-- `(a • ·) '' t = a • t`, for any action; here `•` on sets is defined through `*`)
theorem Set.image_mul_left_eq_smul_set {α : Type u} [Mul α] {a : α} {s : Set α} :
    (a * ·) '' s = a • s :=
  rfl

/-! ### `op a • s` -/

-- (Mathlib: the pointwise action on sets, for the action of `αᵐᵒᵖ` on `α`)
instance Set.opSmulSet {α : Type u} [Mul α] : SMul αᵐᵒᵖ (Set α) :=
  sorry

-- (not in Mathlib: there `Set.mem_smul_set` and `op_smul_eq_mul`)
theorem Set.mem_op_smul_set {α : Type u} [Mul α] {a : α} {s : Set α} {x : α} :
    x ∈ MulOpposite.op a • s ↔ ∃ y ∈ s, y * a = x :=
  sorry

variable {G : Type u} [Group G]

/-! ### Translating sets

Mathlib: `Mathlib/Algebra/Group/Pointwise/Set/Basic.lean`. Translating by `a` is a bijection with
inverse translation by `a⁻¹`, so an image under one is a preimage under the other. -/

namespace Set

variable {t : Set G} {a b : G}

theorem image_mul_left : (a * ·) '' t = (a⁻¹ * ·) ⁻¹' t :=
  Equiv.image_eq_preimage_symm (Equiv.mulLeft a) t

theorem image_mul_left' : (a⁻¹ * ·) '' t = (a * ·) ⁻¹' t := by
  rw [image_mul_left]
  rw [inv_inv]

theorem image_mul_right : (· * b) '' t = (· * b⁻¹) ⁻¹' t :=
  Equiv.image_eq_preimage_symm (Equiv.mulRight b) t

theorem image_mul_right' : (· * b⁻¹) '' t = (· * b) ⁻¹' t := by
  rw [image_mul_right]
  rw [inv_inv]

-- the one `x` with `a * x = b`
theorem preimage_mul_left_singleton : (a * ·) ⁻¹' {b} = {a⁻¹ * b} := by
  apply Set.ext
  intro x
  rw [mem_preimage]
  rw [mem_singleton_iff]
  rw [mem_singleton_iff]
  rw [eq_inv_mul_iff_mul_eq]

theorem preimage_mul_right_singleton : (· * a) ⁻¹' {b} = {b * a⁻¹} := by
  apply Set.ext
  intro x
  rw [mem_preimage]
  rw [mem_singleton_iff]
  rw [mem_singleton_iff]
  rw [eq_mul_inv_iff_mul_eq]

end Set

theorem leftCoset_eq_image_mul_left {s : Set G} : a • s = (a * ·) '' s := by
  apply Set.ext
  intro x
  rw [Set.mem_smul_set]
  rw [Set.mem_image]

theorem mem_leftCoset_iff {s : Set G} {x : G} (a : G) : x ∈ a • s ↔ a⁻¹ * x ∈ s := by
  rw [leftCoset_eq_image_mul_left]
  rw [Set.image_mul_left]
  rw [Set.mem_preimage]

theorem mem_own_leftCoset (H : Subgroup G) (a : G) : a ∈ a • (H : Set G) := by
  rw [mem_leftCoset_iff]
  rw [inv_mul_cancel]
  exact H.one_mem

theorem leftCoset_eq_iff (H : Subgroup G) {a b : G} :
    a • (H : Set G) = b • (H : Set G) ↔ a⁻¹ * b ∈ H := by
  rw [Set.ext_iff]
  simp only [mem_leftCoset_iff a]
  simp only [mem_leftCoset_iff b]
  simp only [SetLike.mem_coe]
  apply Iff.intro
  · intro h
    apply (h b).mpr
    rw [inv_mul_cancel]
    exact H.one_mem
  · intro h x
    rw [← mul_mul_inv_mul_cancel a⁻¹ b x]
    rw [Subgroup.mul_mem_cancel_left H h]

/-! ### Right cosets -/

open MulOpposite (op)

theorem mem_rightCoset_iff {s : Set G} {x : G} (a : G) : x ∈ op a • s ↔ x * a⁻¹ ∈ s :=
  sorry

theorem mem_own_rightCoset (H : Subgroup G) (a : G) : a ∈ op a • (H : Set G) :=
  sorry

theorem rightCoset_eq_iff (H : Subgroup G) {a b : G} :
    op a • (H : Set G) = op b • (H : Set G) ↔ b * a⁻¹ ∈ H :=
  sorry

/-! ### Left and right cosets agree: normal subgroups -/

theorem eq_cosets_of_normal (H : Subgroup G) (N : H.Normal) (g : G) :
    g • (H : Set G) = op g • (H : Set G) :=
  sorry

theorem normal_of_eq_cosets (H : Subgroup G) (h : ∀ g : G, g • (H : Set G) = op g • (H : Set G)) :
    H.Normal :=
  sorry

theorem normal_iff_eq_cosets (H : Subgroup G) :
    H.Normal ↔ ∀ g : G, g • (H : Set G) = op g • (H : Set G) :=
  sorry

/-! ### Translating cosets

Mathlib: `Mathlib/GroupTheory/Coset/Basic.lean` (for a `Mul`, `Semigroup` or `Monoid`). -/

theorem mem_leftCoset {s : Set G} {x : G} (a : G) (hxS : x ∈ s) : a * x ∈ a • s :=
  sorry

theorem mem_rightCoset {s : Set G} {x : G} (a : G) (hxS : x ∈ s) : x * a ∈ op a • s :=
  sorry

theorem leftCoset_assoc (s : Set G) (a b : G) : a • (b • s) = (a * b) • s :=
  sorry

theorem rightCoset_assoc (s : Set G) (a b : G) : op b • op a • s = op (a * b) • s :=
  sorry

theorem leftCoset_rightCoset (s : Set G) (a b : G) : op b • a • s = a • (op b • s) :=
  sorry

theorem one_leftCoset (s : Set G) : (1 : G) • s = s :=
  sorry

theorem rightCoset_one (s : Set G) : op (1 : G) • s = s :=
  sorry

section Subgroup

variable {s : Subgroup G}

theorem mem_leftCoset_leftCoset {a : G} (ha : a • (s : Set G) = s) : a ∈ s :=
  sorry

theorem mem_rightCoset_rightCoset {a : G} (ha : op a • (s : Set G) = s) : a ∈ s :=
  sorry

theorem leftCoset_mem_leftCoset {a : G} (ha : a ∈ s) : a • (s : Set G) = s :=
  sorry

theorem rightCoset_mem_rightCoset {a : G} (ha : a ∈ s) : op a • (s : Set G) = s :=
  sorry

end Subgroup

/-! ### The relation "same left coset" -/

namespace QuotientGroup

def leftRel (H : Subgroup G) : Setoid G where
  r x y := x⁻¹ * y ∈ H
  iseqv :=
    { refl (a : G) := by
        rw [inv_mul_cancel]
        exact H.one_mem
      symm {a b : G} hab := by
        have h := H.inv_mem hab
        rw [mul_inv_rev] at h
        rw [inv_inv] at h
        exact h
      trans {x y z : G} hab hbc := by
        have h := H.mul_mem hab hbc
        rw [mul_mul_inv_mul_cancel] at h
        exact h }

theorem leftRel_apply {H : Subgroup G} {x y : G} : (leftRel H).r x y ↔ x⁻¹ * y ∈ H :=
  Iff.rfl

def rightRel (H : Subgroup G) : Setoid G where
  r x y := (leftRel H).r x⁻¹ y⁻¹
  iseqv :=
    { refl (a : G) := (leftRel H).refl a⁻¹
      symm {_ _ : G} hab := (leftRel H).symm hab
      trans {_ _ _ : G} hab hbc := (leftRel H).trans hab hbc }

theorem rightRel_apply {H : Subgroup G} {x y : G} : (rightRel H).r x y ↔ y * x⁻¹ ∈ H := by
  show x⁻¹⁻¹ * y⁻¹ ∈ H ↔ y * x⁻¹ ∈ H
  rw [← H.inv_mem_iff]
  rw [mul_inv_rev]
  rw [inv_inv]
  rw [inv_inv]

/-! ### `G ⧸ H`, the set of left cosets -/

section Classes

variable {G : Type u} [Group G]

instance instHasQuotientSubgroup : HasQuotient G (Subgroup G) :=
  HasQuotient.mk λ subgroup => Quotient (leftRel subgroup)

@[coe]
def mk {H : Subgroup G} (a : G) : G ⧸ H :=
  Quotient.mk (leftRel H) a

instance {H : Subgroup G} : CoeTC G (G ⧸ H) :=
  CoeTC.mk mk

variable {H : Subgroup G}

-- two cosets are equal iff the representatives differ by an element of `H`
protected theorem eq {a b : G} : (a : G ⧸ H) = b ↔ a⁻¹ * b ∈ H := by
  rw [← leftRel_apply]
  exact My.Quotient.eq

theorem mk_surjective : Function.Surjective (mk : G → G ⧸ H) :=
  Quotient.mk_surjective

-- induction on the quotient
-- (Mathlib calls the hypothesis `H`; here that is the subgroup)
theorem induction_on {C : G ⧸ H → Prop} (q : G ⧸ H) (h : ∀ a : G, C a) : C q := by
  let ⟨a, ha⟩ := Quotient.exists_rep q
  rw [← ha]
  exact h a

-- the class of `g` is the coset `g • H`
theorem eq_class_eq_leftCoset (H : Subgroup G) (g : G) :
    {x : G | (x : G ⧸ H) = g} = g • (H : Set G) := by
  apply Set.ext
  intro x
  rw [@Set.mem_ofPred_eq]
  rw [@QuotientGroup.eq]
  rw [mem_leftCoset_iff]
  rw [← H.inv_mem_iff]
  rw [mul_inv_rev]
  rw [inv_inv]
  rfl

theorem forall_mk {C : G ⧸ H → Prop} : (∀ x : G ⧸ H, C x) ↔ ∀ x : G, C x :=
  sorry

theorem exists_mk {C : G ⧸ H → Prop} : (∃ x : G ⧸ H, C x) ↔ ∃ x : G, C x :=
  sorry

theorem range_mk : Set.range (QuotientGroup.mk (H := H)) = Set.univ :=
  sorry

theorem mk_mul_of_mem {b : G} (a : G) (hb : b ∈ H) : (mk (a * b) : G ⧸ H) = mk a :=
  sorry

theorem mk_mul_eq_iff {a b c : G} : (mk (a * b) : G ⧸ H) = mk c ↔ (mk b : G ⧸ H) = mk (a⁻¹ * c) :=
  sorry

theorem mk_mul_left_cancel_iff {a b c : G} :
    (mk (a * b) : G ⧸ H) = mk (a * c) ↔ (mk b : G ⧸ H) = mk c :=
  sorry

theorem preimage_mk_one (N : Subgroup G) : mk ⁻¹' {(mk : G → G ⧸ N) 1} = (N : Set G) :=
  sorry

theorem mk_eq_one_iff {a : G} : (a : G ⧸ H) = ((1 : G) : G ⧸ H) ↔ a ∈ H :=
  sorry

-- (Mathlib: `a.out`; `G ⧸ H` unfolds to core's `Quot`, and dot notation finds no root `Quot.out`)
theorem out_eq' (a : G ⧸ H) : mk (Quotient.out a) = a :=
  sorry

theorem out_mem_iff {a : G ⧸ H} : Quotient.out a ∈ H ↔ a = ((1 : G) : G ⧸ H) :=
  sorry

theorem mk_out_eq_mul (g : G) : ∃ h : H, Quotient.out (mk g : G ⧸ H) = g * h :=
  sorry

end Classes

end QuotientGroup

/-! ### Cosets and the subgroup

Mathlib: `Mathlib/GroupTheory/Coset/Basic.lean`. -/

namespace Subgroup

variable {G : Type u} [Group G] {s : Subgroup G}

def leftCosetEquivSubgroup (g : G) : (g • (s : Set G) : Set G) ≃ s :=
  sorry

def rightCosetEquivSubgroup (g : G) : (op g • (s : Set G) : Set G) ≃ s :=
  sorry

-- a (non-canonical) bijection, through a choice of representatives
noncomputable def groupEquivQuotientProdSubgroup : G ≃ (G ⧸ s) × s :=
  sorry

-- equal subgroups have the same quotient
def quotientEquivOfEq {t : Subgroup G} (h : s = t) : G ⧸ s ≃ G ⧸ t :=
  sorry

theorem quotientEquivOfEq_mk {t : Subgroup G} (h : s = t) (a : G) :
    quotientEquivOfEq h (QuotientGroup.mk a) = QuotientGroup.mk a :=
  sorry

end Subgroup

end My
