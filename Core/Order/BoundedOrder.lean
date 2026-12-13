import Core.Order.Lattice

/-! # Least and greatest elements

Mathlib: `Mathlib/Order/BoundedOrder/Basic.lean` (`OrderTop`, `OrderBot`, `le_top`, `bot_le`,
`top_le_iff`, …), `Mathlib/Order/BoundedOrder/Lattice.lean` (`inf_top_eq`, `sup_bot_eq`, …).

`OrderTop α`: `⊤` is above everything; `OrderBot α`: `⊥` is below everything. -/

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

end My
