import Core.Order.Defs.Lattice
import Core.Order.Max
import Core.Data.Set

/-! # Least and greatest elements

Mathlib: `Mathlib/Order/BoundedOrder/Basic.lean` (`OrderTop`, `OrderBot`, `le_top`, `bot_le`,
`top_le_iff`, …), `Mathlib/Order/BoundedOrder/Lattice.lean` (`inf_top_eq`, `sup_bot_eq`, …).

`OrderTop α`: `⊤` is above everything; `OrderBot α`: `⊥` is below everything.

Not here: the `OrderDual`, `Pi`, `Prod`, `Subtype`, `ULift`, `Bool` instances, and `OrderTop.lift`. -/

universe u

namespace My

class OrderTop (α : Type u) [LE α] extends Top α where
  protected le_top : ∀ a : α, a ≤ ⊤

class OrderBot (α : Type u) [LE α] extends Bot α where
  protected bot_le : ∀ a : α, ⊥ ≤ a

class BoundedOrder (α : Type u) [LE α] extends OrderTop α, OrderBot α

section OrderTop

variable {α : Type u} [PartialOrder α] [OrderTop α] {a : α}

theorem le_top : a ≤ ⊤ :=
  OrderTop.le_top a

theorem top_le_iff : ⊤ ≤ a ↔ a = ⊤ := by
  apply Iff.intro <| λ h => PartialOrder.le_antisymm ⊤ a h le_top |> Eq.symm
  exact λ eq => Eq.ge eq

theorem eq_top_iff : a = ⊤ ↔ ⊤ ≤ a :=
  Iff.symm top_le_iff

end OrderTop

section OrderBot

variable {α : Type u} [PartialOrder α] [OrderBot α] {a : α}

theorem bot_le : ⊥ ≤ a :=
  OrderBot.bot_le a

theorem le_bot_iff : a ≤ ⊥ ↔ a = ⊥ :=
  Iff.intro (λ h => le_antisymm h bot_le) (λ h => Eq.ge h.symm)

theorem eq_bot_iff : a = ⊥ ↔ a ≤ ⊥ :=
  Iff.symm le_bot_iff

end OrderBot

/-! ### With `⊓` -/

section SemilatticeInf

variable {α : Type u} [SemilatticeInf α]

theorem inf_top_eq [OrderTop α] (a : α) : a ⊓ ⊤ = a := by
  apply le_antisymm
  exact inf_le_left
  rw [@le_inf_iff]
  exact And.intro (le_refl a) le_top

theorem top_inf_eq [OrderTop α] (a : α) : ⊤ ⊓ a = a := by
  rw [@inf_comm]
  exact inf_top_eq a

theorem inf_bot_eq [OrderBot α] (a : α) : a ⊓ ⊥ = ⊥ := by
  refine le_antisymm inf_le_right ?_
  refine le_inf bot_le (le_refl ⊥)

theorem bot_inf_eq [OrderBot α] (a : α) : ⊥ ⊓ a = ⊥ := by
  rw [@inf_comm]
  exact inf_bot_eq a

end SemilatticeInf

/-! ### With `⊔` -/

section SemilatticeSup

variable {α : Type u} [SemilatticeSup α]

theorem sup_bot_eq [OrderBot α] (a : α) : a ⊔ ⊥ = a :=
  le_antisymm (sup_le (Preorder.le_refl a) (OrderBot.bot_le a)) le_sup_left

theorem bot_sup_eq [OrderBot α] (a : α) : ⊥ ⊔ a = a := by
  rw [@sup_comm]
  exact sup_bot_eq a

theorem sup_top_eq [OrderTop α] (a : α) : a ⊔ ⊤ = ⊤ :=
  le_antisymm le_top (SemilatticeSup.le_sup_right a ⊤)

theorem top_sup_eq [OrderTop α] (a : α) : ⊤ ⊔ a = ⊤ := by
  rw [@sup_comm]
  exact sup_top_eq a

end SemilatticeSup

/-! ### Through `IsTop`, `IsMax` and `<` -/

section PreorderTop

variable {α : Type u} [Preorder α] [OrderTop α] {a b : α}

theorem isTop_top : IsTop (⊤ : α) :=
  sorry

theorem isMax_top : IsMax (⊤ : α) :=
  sorry

theorem not_top_lt : ¬⊤ < a :=
  sorry

theorem ne_top_of_lt (h : a < b) : a ≠ ⊤ :=
  sorry

theorem lt_top_of_lt (h : a < b) : a < ⊤ :=
  sorry

theorem lt_top_iff_not_top_le : a < ⊤ ↔ ¬⊤ ≤ a :=
  sorry

theorem not_isMax_iff_lt_top : ¬IsMax a ↔ a < ⊤ :=
  sorry

end PreorderTop

section PreorderBot

variable {α : Type u} [Preorder α] [OrderBot α] {a b : α}

theorem isBot_bot : IsBot (⊥ : α) :=
  sorry

theorem isMin_bot : IsMin (⊥ : α) :=
  sorry

theorem not_lt_bot : ¬a < ⊥ :=
  sorry

theorem ne_bot_of_gt (h : a < b) : b ≠ ⊥ :=
  sorry

theorem bot_lt_of_lt (h : a < b) : ⊥ < b :=
  sorry

theorem bot_lt_iff_not_le_bot : ⊥ < a ↔ ¬a ≤ ⊥ :=
  sorry

theorem not_isMin_iff_bot_lt : ¬IsMin a ↔ ⊥ < a :=
  sorry

end PreorderBot

section PartialOrderTop

variable {α : Type u} [PartialOrder α] [OrderTop α] {a b : α}

theorem isMax_iff_eq_top : IsMax a ↔ a = ⊤ :=
  sorry

theorem isTop_iff_eq_top : IsTop a ↔ a = ⊤ :=
  sorry

theorem not_isMax_iff_ne_top : ¬IsMax a ↔ a ≠ ⊤ :=
  sorry

theorem not_isTop_iff_ne_top : ¬IsTop a ↔ a ≠ ⊤ :=
  sorry

theorem top_unique (h : ⊤ ≤ a) : a = ⊤ :=
  sorry

theorem eq_top_mono (h : a ≤ b) (h₂ : a = ⊤) : b = ⊤ :=
  sorry

theorem top_eq_mono (h : a ≤ b) (h₂ : ⊤ = a) : ⊤ = b :=
  sorry

theorem ne_top_mono (h : b ≤ a) (h₂ : a ≠ ⊤) : b ≠ ⊤ :=
  sorry

theorem lt_top_iff_ne_top : a < ⊤ ↔ a ≠ ⊤ :=
  sorry

theorem not_lt_top_iff : ¬a < ⊤ ↔ a = ⊤ :=
  sorry

theorem eq_top_or_lt_top (a : α) : a = ⊤ ∨ a < ⊤ :=
  sorry

theorem Ne.lt_top (h : a ≠ ⊤) : a < ⊤ :=
  sorry

theorem ne_top_of_le_ne_top (hb : b ≠ ⊤) (hab : a ≤ b) : a ≠ ⊤ :=
  sorry

theorem top_notMem_iff {s : Set α} : ⊤ ∉ s ↔ ∀ x ∈ s, x < ⊤ :=
  sorry

theorem not_isMin_top [Nontrivial α] : ¬IsMin (⊤ : α) :=
  sorry

end PartialOrderTop

section PartialOrderBot

variable {α : Type u} [PartialOrder α] [OrderBot α] {a b : α}

theorem isMin_iff_eq_bot : IsMin a ↔ a = ⊥ :=
  sorry

theorem isBot_iff_eq_bot : IsBot a ↔ a = ⊥ :=
  sorry

theorem not_isMin_iff_ne_bot : ¬IsMin a ↔ a ≠ ⊥ :=
  sorry

theorem not_isBot_iff_ne_bot : ¬IsBot a ↔ a ≠ ⊥ :=
  sorry

theorem bot_unique (h : a ≤ ⊥) : a = ⊥ :=
  sorry

theorem eq_bot_mono (h : a ≤ b) (h₂ : b = ⊥) : a = ⊥ :=
  sorry

theorem bot_eq_mono (h : a ≤ b) (h₂ : ⊥ = b) : ⊥ = a :=
  sorry

theorem ne_bot_mono (h : a ≤ b) (h₂ : a ≠ ⊥) : b ≠ ⊥ :=
  sorry

theorem bot_lt_iff_ne_bot : ⊥ < a ↔ a ≠ ⊥ :=
  sorry

theorem not_bot_lt_iff : ¬⊥ < a ↔ a = ⊥ :=
  sorry

theorem eq_bot_or_bot_lt (a : α) : a = ⊥ ∨ ⊥ < a :=
  sorry

theorem Ne.bot_lt (h : a ≠ ⊥) : ⊥ < a :=
  sorry

theorem ne_bot_of_le_ne_bot (hb : b ≠ ⊥) (hab : b ≤ a) : a ≠ ⊥ :=
  sorry

theorem bot_notMem_iff {s : Set α} : ⊥ ∉ s ↔ ∀ x ∈ s, ⊥ < x :=
  sorry

theorem not_isMax_bot [Nontrivial α] : ¬IsMax (⊥ : α) :=
  sorry

end PartialOrderBot

section Bounded

variable {α : Type u} [PartialOrder α] [BoundedOrder α]

theorem eq_bot_of_bot_eq_top (hα : (⊥ : α) = ⊤) (x : α) : x = (⊥ : α) :=
  sorry

theorem eq_top_of_bot_eq_top (hα : (⊥ : α) = ⊤) (x : α) : x = (⊤ : α) :=
  sorry

theorem subsingleton_of_top_le_bot (h : (⊤ : α) ≤ (⊥ : α)) : Subsingleton α :=
  sorry

theorem subsingleton_of_bot_eq_top (hα : (⊥ : α) = (⊤ : α)) : Subsingleton α :=
  sorry

theorem subsingleton_iff_bot_eq_top : (⊥ : α) = (⊤ : α) ↔ Subsingleton α :=
  sorry

theorem bot_ne_top [Nontrivial α] : (⊥ : α) ≠ ⊤ :=
  sorry

theorem top_ne_bot [Nontrivial α] : (⊤ : α) ≠ ⊥ :=
  sorry

theorem bot_lt_top [Nontrivial α] : (⊥ : α) < ⊤ :=
  sorry

end Bounded

section Lattice

theorem sup_eq_bot_iff {α : Type u} [SemilatticeSup α] [OrderBot α] {a b : α} :
    a ⊔ b = ⊥ ↔ a = ⊥ ∧ b = ⊥ :=
  sorry

theorem inf_eq_top_iff {α : Type u} [SemilatticeInf α] [OrderTop α] {a b : α} :
    a ⊓ b = ⊤ ↔ a = ⊤ ∧ b = ⊤ :=
  sorry

end Lattice

end My
