import Core.Data.Set
import Algebra.Group.Defs
import Algebra.Group.Units.Equiv
import Core.Logic.Equiv.Set

/-! # Products of sets

Mathlib: `Mathlib/Algebra/Group/Pointwise/Set/Basic.lean` (`Set.mul`, `Set.mem_mul`, translating
sets: `Set.image_mul_left`, …),
`Mathlib/Algebra/Group/Pointwise/Set/Scalar.lean` (`Set.smulSet`).

`s * t = {x * y | x ∈ s, y ∈ t}`, and `a • t = {a • y | y ∈ t}` for any `SMul α β`: with `*` as
`•` this is the left coset `a • (H : Set G)`, with the action of `Gᵐᵒᵖ` the right coset
`op a • (H : Set G)`. Mathlib only turns these on after `open Pointwise` (they are `scoped`
instances there); here they are global. -/

universe u v

namespace My

namespace Set

variable {α : Type u} [Mul α] {s t s₁ s₂ t₁ t₂ : Set α} {a b : α}

instance mul [Mul α] : Mul (Set α) :=
  sorry

theorem mem_mul : a ∈ s * t ↔ ∃ x ∈ s, ∃ y ∈ t, x * y = a :=
  sorry

theorem mul_mem_mul (ha : a ∈ s) (hb : b ∈ t) : a * b ∈ s * t :=
  sorry

theorem mul_subset_mul (h₁ : s₁ ⊆ t₁) (h₂ : s₂ ⊆ t₂) : s₁ * s₂ ⊆ t₁ * t₂ :=
  sorry

variable {u : Set α}

theorem mul_subset_mul_left : t₁ ⊆ t₂ → s * t₁ ⊆ s * t₂ :=
  sorry

theorem mul_subset_mul_right : s₁ ⊆ s₂ → s₁ * t ⊆ s₂ * t :=
  sorry

theorem mul_subset_iff : s * t ⊆ u ↔ ∀ x ∈ s, ∀ y ∈ t, x * y ∈ u :=
  sorry

theorem empty_mul : ∅ * s = ∅ :=
  sorry

theorem mul_empty : s * ∅ = ∅ :=
  sorry

theorem mul_eq_empty : s * t = ∅ ↔ s = ∅ ∨ t = ∅ :=
  sorry

theorem mul_nonempty : (s * t).Nonempty ↔ s.Nonempty ∧ t.Nonempty :=
  sorry

theorem Nonempty.mul : s.Nonempty → t.Nonempty → (s * t).Nonempty :=
  sorry

theorem Nonempty.of_mul_left : (s * t).Nonempty → s.Nonempty :=
  sorry

theorem Nonempty.of_mul_right : (s * t).Nonempty → t.Nonempty :=
  sorry

theorem singleton_mul : {a} * t = (a * ·) '' t :=
  sorry

theorem mul_singleton : s * {b} = (· * b) '' s :=
  sorry

theorem singleton_mul_singleton : ({a} : Set α) * {b} = {a * b} :=
  sorry

theorem union_mul : (s₁ ∪ s₂) * t = s₁ * t ∪ s₂ * t :=
  sorry

theorem mul_union : s * (t₁ ∪ t₂) = s * t₁ ∪ s * t₂ :=
  sorry

theorem inter_mul_subset : s₁ ∩ s₂ * t ⊆ s₁ * t ∩ (s₂ * t) :=
  sorry

theorem mul_inter_subset : s * (t₁ ∩ t₂) ⊆ s * t₁ ∩ (s * t₂) :=
  sorry

theorem inter_mul_union_subset_union : s₁ ∩ s₂ * (t₁ ∪ t₂) ⊆ s₁ * t₁ ∪ s₂ * t₂ :=
  sorry

end Set

/-! ### `s⁻¹` and `1`

Mathlib: same file; there both instances are scoped to `Pointwise`. -/

namespace Set

section Inv

variable {α : Type u} [Inv α] {s t : Set α} {a : α}

-- the inverses of the elements of `s`
protected instance inv [Inv α] : Inv (Set α) :=
  sorry

theorem mem_inv : a ∈ s⁻¹ ↔ a⁻¹ ∈ s :=
  sorry

theorem inv_preimage : Inv.inv ⁻¹' s = s⁻¹ :=
  sorry

theorem inv_empty : (∅ : Set α)⁻¹ = ∅ :=
  sorry

theorem inv_univ : (univ : Set α)⁻¹ = univ :=
  sorry

theorem nonempty_inv {G : Type u} [Group G] {s : Set G} : s⁻¹.Nonempty ↔ s.Nonempty :=
  sorry

end Inv

section Group

variable {G : Type u} [Group G] {s t : Set G} {a b : G}

-- Mathlib: `[InvolutiveInv α]`
theorem inv_mem_inv : a⁻¹ ∈ s⁻¹ ↔ a ∈ s :=
  sorry

-- Mathlib: `[InvolutiveInv α]`
theorem inv_subset_inv : s⁻¹ ⊆ t⁻¹ ↔ s ⊆ t :=
  sorry

-- Mathlib: `[InvolutiveInv α]`
theorem inv_subset : s⁻¹ ⊆ t ↔ s ⊆ t⁻¹ :=
  sorry

-- Mathlib: `[InvolutiveInv α]`
theorem inv_singleton (a : G) : ({a} : Set G)⁻¹ = {a⁻¹} :=
  sorry

theorem mul_univ (hs : s.Nonempty) : s * (univ : Set G) = univ :=
  sorry

theorem univ_mul (ht : t.Nonempty) : (univ : Set G) * t = univ :=
  sorry

-- translating by `a` is a bijection with inverse translation by `a⁻¹`, so an image under one
-- is a preimage under the other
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

end Group

section One

variable {α : Type u} [One α] {s : Set α} {a : α}

-- the singleton `{1}`
protected instance one [One α] : One (Set α) :=
  sorry

theorem mem_one : a ∈ (1 : Set α) ↔ a = 1 :=
  sorry

theorem singleton_one : ({1} : Set α) = 1 :=
  sorry

theorem one_nonempty : (1 : Set α).Nonempty :=
  sorry

theorem one_subset : 1 ⊆ s ↔ (1 : α) ∈ s :=
  sorry

theorem image_one {β : Type u} {f : α → β} : f '' 1 = {f 1} :=
  sorry

theorem subset_one_iff_eq : s ⊆ 1 ↔ s = ∅ ∨ s = 1 :=
  sorry

end One

section SMul

variable {α : Type u} {β : Type v} [SMul α β] {t : Set β} {a : α} {b x : β}

-- (Mathlib: a `protected def`, made a `scoped instance` in `Pointwise`)
instance smulSet [SMul α β] : SMul α (Set β) :=
  sorry

theorem image_smul : (λ x => a • x) '' t = a • t :=
  sorry

theorem mem_smul_set : x ∈ a • t ↔ ∃ y, y ∈ t ∧ a • y = x :=
  sorry

theorem smul_mem_smul_set : b ∈ t → a • b ∈ a • t :=
  sorry

end SMul

end Set

end My
