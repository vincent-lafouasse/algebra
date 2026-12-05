import Base.Order.Lattice
import Base.Order.Notation

/-! # Least and greatest elements

Mathlib: `Mathlib/Order/BoundedOrder/Basic.lean` (`OrderTop`, `OrderBot`, `le_top`, `bot_le`,
`top_le_iff`, …), `Mathlib/Order/BoundedOrder/Lattice.lean` (`inf_top_eq`, `inf_bot_eq`, …).

`OrderTop α`: `⊤` is above everything; `OrderBot α`: `⊥` is below everything. Stated once here,
they apply to every bounded order: sets, subgroups, and every complete lattice. -/

universe u

namespace My

class OrderTop (α : Type u) [LE α] extends Top α where
  protected le_top : ∀ a : α, a ≤ ⊤

class OrderBot (α : Type u) [LE α] extends Bot α where
  protected bot_le : ∀ a : α, ⊥ ≤ a

section OrderTop

variable {α : Type u} [PartialOrder α] [OrderTop α] {a : α}

theorem le_top : a ≤ ⊤ :=
  OrderTop.le_top a

theorem top_le_iff : ⊤ ≤ a ↔ a = ⊤ := by
  apply Iff.intro <| λ h => PartialOrder.le_antisymm ⊤ a h le_top |> Eq.symm
  exact λ eq => ge_of_eq eq

theorem eq_top_iff : a = ⊤ ↔ ⊤ ≤ a :=
  Iff.symm top_le_iff

end OrderTop

section OrderBot

variable {α : Type u} [PartialOrder α] [OrderBot α] {a : α}

theorem bot_le : ⊥ ≤ a :=
  OrderBot.bot_le a

theorem le_bot_iff : a ≤ ⊥ ↔ a = ⊥ :=
  Iff.intro (λ h => le_antisymm h bot_le) (λ h => ge_of_eq h.symm)

theorem eq_bot_iff : a = ⊥ ↔ a ≤ ⊥ :=
  Iff.symm le_bot_iff

end OrderBot

/-! ### With `⊓` -/

section SemilatticeInf

variable {α : Type u} [SemilatticeInf α]

theorem inf_top_eq [OrderTop α] (a : α) : a ⊓ ⊤ = a :=
  sorry

theorem top_inf_eq [OrderTop α] (a : α) : ⊤ ⊓ a = a :=
  sorry

theorem inf_bot_eq [OrderBot α] (a : α) : a ⊓ ⊥ = ⊥ :=
  sorry

theorem bot_inf_eq [OrderBot α] (a : α) : ⊥ ⊓ a = ⊥ :=
  sorry

end SemilatticeInf

end My
