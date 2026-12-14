import Core.Data.Nat.Basic
import Core.Order.Hom.Basic
import Core.Data.Nat.Notation

/-! # ω-complete partial orders

Mathlib: `Mathlib/Order/OmegaCompletePartialOrder.lean`.

A chain is a monotone sequence `Nat →o α`; an ω-complete partial order has a least upper bound
`ωSup c` for every chain. A map is ω-Scott-continuous when it preserves these suprema.

Mathlib defines `ωScottContinuous` through `UpperScottContinuousOn`; here it is characterised by
`ωScottContinuous_iff_monotone_map_ωSup`. -/

universe u v

namespace My

namespace OmegaCompletePartialOrder

structure Chain (α : Type u) [Preorder α] extends ℕ →o α

namespace Chain

variable {α : Type u} {β : Type v} [Preorder α] [Preorder β]

instance : CoeFun (Chain α) (λ _ => ℕ → α) :=
  sorry

theorem monotone (c : Chain α) : Monotone c :=
  sorry

def map (c : Chain α) (f : α →o β) : Chain β :=
  sorry

theorem map_coe (c : Chain α) (f : α →o β) (i : ℕ) : c.map f i = f (c i) :=
  sorry

end Chain

end OmegaCompletePartialOrder

open OmegaCompletePartialOrder

class OmegaCompletePartialOrder (α : Type u) extends PartialOrder α where
  ωSup : Chain α → α
  le_ωSup : ∀ c : Chain α, ∀ i, c i ≤ ωSup c
  ωSup_le : ∀ (c : Chain α) (x : α), (∀ i, c i ≤ x) → ωSup c ≤ x

export OmegaCompletePartialOrder (ωSup le_ωSup ωSup_le)

namespace OmegaCompletePartialOrder

variable {α : Type u} {β : Type v} [OmegaCompletePartialOrder α] [OmegaCompletePartialOrder β]

theorem ωSup_le_iff (c : Chain α) (x : α) : ωSup c ≤ x ↔ ∀ i, c i ≤ x :=
  sorry

def ωScottContinuous (f : α → β) : Prop :=
  sorry

theorem ωScottContinuous_iff_monotone_map_ωSup {f : α → β} :
    ωScottContinuous f ↔ ∃ hf : Monotone f, ∀ c : Chain α, f (ωSup c) = ωSup (c.map ⟨f, hf⟩) :=
  sorry

theorem ωScottContinuous.monotone {f : α → β} (h : ωScottContinuous f) : Monotone f :=
  sorry

end OmegaCompletePartialOrder

end My
