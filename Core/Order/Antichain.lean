import Core.Logic.Pairwise
import Core.Data.Set.Image
import Core.Order.Max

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

end IsAntichain

/-! ### Maximal elements -/

section PartialOrder

variable [PartialOrder α]

theorem setOfPred_maximal_antichain (P : α → Prop) : IsAntichain (· ≤ ·) {x | Maximal P x} :=
  sorry

theorem setOfPred_minimal_antichain (P : α → Prop) : IsAntichain (· ≤ ·) {x | Minimal P x} :=
  sorry

end PartialOrder

end My
