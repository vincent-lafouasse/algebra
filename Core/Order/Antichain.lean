import Core.Logic.Pairwise
import Core.Data.Set.Image
import Core.Order.Max
import Core.Order.Minimal
import Core.Order.Bounds.Defs
import Core.Order.BoundedOrder

/-! # Antichains

Mathlib: `Mathlib/Order/Antichain.lean`.

`IsAntichain r s`: no two distinct elements of `s` are related by `r` (Mathlib: `s.Pairwise rᶜ`).
For `r = (· ≤ ·)`, the elements of `s` are pairwise incomparable; the dual notion is `IsChain`.

`isAntichain_def` is the interface (not in Mathlib, where the definition unfolds). -/

universe u v

namespace My

open Set
variable {α : Type u} {β : Type v} {r : α → α → Prop} {r' : β → β → Prop} {s t : Set α}

def IsAntichain (r : α → α → Prop) (s : Set α) : Prop :=
  sorry

theorem isAntichain_def : IsAntichain r s ↔ s.Pairwise λ a b => ¬r a b :=
  sorry

namespace IsAntichain

protected theorem subset (hs : IsAntichain r s) (h : t ⊆ s) : IsAntichain r t :=
  sorry

protected theorem eq (hs : IsAntichain r s) {a b : α} (ha : a ∈ s) (hb : b ∈ s) (h : r a b) :
    a = b :=
  sorry

protected theorem eq' (hs : IsAntichain r s) {a b : α} (ha : a ∈ s) (hb : b ∈ s) (h : r b a) :
    a = b :=
  sorry

protected theorem flip (hs : IsAntichain r s) : IsAntichain (flip r) s :=
  sorry

theorem image (hs : IsAntichain r s) (f : α → β) (h : ∀ ⦃a b⦄, r' (f a) (f b) → r a b) :
    IsAntichain r' (f '' s) :=
  sorry

theorem preimage (hs : IsAntichain r s) {f : β → α} (hf : Function.Injective f)
    (h : ∀ ⦃a b⦄, r' a b → r (f a) (f b)) : IsAntichain r' (f ⁻¹' s) :=
  sorry

protected theorem empty : IsAntichain r ∅ :=
  sorry

protected theorem singleton {a : α} : IsAntichain r {a} :=
  sorry

-- Mathlib: `(h : r₂ ≤ r₁)`, the order on relations
theorem mono {r₁ r₂ : α → α → Prop} (hs : IsAntichain r₁ s) (h : ∀ a b, r₂ a b → r₁ a b) :
    IsAntichain r₂ s :=
  sorry

theorem mono_on {r₁ r₂ : α → α → Prop} (hs : IsAntichain r₁ s)
    (h : s.Pairwise λ ⦃a b⦄ => r₂ a b → r₁ a b) : IsAntichain r₂ s :=
  sorry

theorem swap (hs : IsAntichain r s) : IsAntichain (Function.swap r) s :=
  sorry

protected theorem diff (h : IsAntichain r s) : IsAntichain r (s \ t) :=
  sorry

end IsAntichain

-- Mathlib: `rᶜ a b ∧ rᶜ b a`, the complement of a relation
theorem isAntichain_union :
    IsAntichain r (s ∪ t) ↔
      IsAntichain r s ∧ IsAntichain r t ∧ ∀ a ∈ s, ∀ b ∈ t, a ≠ b → ¬r a b ∧ ¬r b a :=
  sorry

/-! ### Strong antichains -/

-- no two distinct elements lie below a common element
def IsStrongAntichain (r : α → α → Prop) (s : Set α) : Prop :=
  sorry

-- (not in Mathlib, where the definition unfolds)
theorem isStrongAntichain_def :
    IsStrongAntichain r s ↔ s.Pairwise λ a b => ∀ c, ¬r a c ∨ ¬r b c :=
  sorry

namespace IsStrongAntichain

protected theorem subset (hs : IsStrongAntichain r s) (h : t ⊆ s) : IsStrongAntichain r t :=
  sorry

-- Mathlib: `(h : r₂ ≤ r₁)`
theorem mono {r₁ r₂ : α → α → Prop} (hs : IsStrongAntichain r₁ s) (h : ∀ a b, r₂ a b → r₁ a b) :
    IsStrongAntichain r₂ s :=
  sorry

theorem eq (hs : IsStrongAntichain r s) {a b c : α} (ha : a ∈ s) (hb : b ∈ s) (hac : r a c)
    (hbc : r b c) : a = b :=
  sorry

protected theorem isAntichain [Std.Refl r] (h : IsStrongAntichain r s) : IsAntichain r s :=
  sorry

end IsStrongAntichain

/-! ### Maximal elements -/

section PartialOrder

variable [PartialOrder α]

theorem setOfPred_maximal_antichain (P : α → Prop) : IsAntichain (· ≤ ·) {x | Maximal P x} :=
  sorry

theorem setOfPred_minimal_antichain (P : α → Prop) : IsAntichain (· ≤ ·) {x | Minimal P x} :=
  sorry

end PartialOrder

section Preorder

variable [Preorder α] {a : α}

theorem IsAntichain.not_lt (hs : IsAntichain (· ≤ ·) s) {b : α} (ha : a ∈ s) (hb : b ∈ s) :
    ¬a < b :=
  sorry

theorem isAntichain_and_least_iff : IsAntichain (· ≤ ·) s ∧ IsLeast s a ↔ s = {a} :=
  sorry

theorem isAntichain_and_greatest_iff : IsAntichain (· ≤ ·) s ∧ IsGreatest s a ↔ s = {a} :=
  sorry

theorem IsAntichain.least_iff (hs : IsAntichain (· ≤ ·) s) : IsLeast s a ↔ s = {a} :=
  sorry

theorem IsAntichain.greatest_iff (hs : IsAntichain (· ≤ ·) s) : IsGreatest s a ↔ s = {a} :=
  sorry

theorem IsAntichain.bot_mem_iff [OrderBot α] (hs : IsAntichain (· ≤ ·) s) : ⊥ ∈ s ↔ s = {⊥} :=
  sorry

theorem IsAntichain.top_mem_iff [OrderTop α] (hs : IsAntichain (· ≤ ·) s) : ⊤ ∈ s ↔ s = {⊤} :=
  sorry

theorem IsAntichain.minimal_mem_iff (hs : IsAntichain (· ≤ ·) s) : Minimal (· ∈ s) a ↔ a ∈ s :=
  sorry

theorem IsAntichain.maximal_mem_iff (hs : IsAntichain (· ≤ ·) s) : Maximal (· ∈ s) a ↔ a ∈ s :=
  sorry

end Preorder

theorem isAntichain_iff_forall_not_lt [PartialOrder α] :
    IsAntichain (· ≤ ·) s ↔ ∀ ⦃a⦄, a ∈ s → ∀ ⦃b⦄, b ∈ s → ¬a < b :=
  sorry

end My
