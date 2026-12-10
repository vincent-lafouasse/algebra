import Core.Order.Cover
import Core.Order.Max
import Core.Order.Monotone.Defs

/-! # Successor and predecessor orders

Mathlib: `Mathlib/Order/SuccPred/Basic.lean`.

`SuccOrder α`: a function `succ` sending `a` to the least element strictly above it (or to `a`
itself when `a` is maximal). `ℕ`, `ℤ` and `Fin n` are successor orders; ℚ and ℝ are not (densely
ordered). When `a` is not maximal, `a ⋖ succ a`: `succ` follows the edges of the Hasse diagram.
`PredOrder` is the dual. -/

universe u

namespace My

class SuccOrder (α : Type u) [Preorder α] where
  succ : α → α
  le_succ : ∀ a, a ≤ succ a
  max_of_succ_le {a} : succ a ≤ a → IsMax a
  succ_le_of_lt {a b} : a < b → succ a ≤ b

class PredOrder (α : Type u) [Preorder α] where
  pred : α → α
  pred_le : ∀ a, pred a ≤ a
  min_of_le_pred {a} : a ≤ pred a → IsMin a
  le_pred_of_lt {a b} : a < b → a ≤ pred b

namespace Order

variable {α : Type u}

section Preorder

variable [Preorder α] [SuccOrder α] {a b : α}

def succ : α → α :=
  sorry

theorem le_succ : ∀ a : α, a ≤ succ a :=
  sorry

theorem succ_le_of_lt : a < b → succ a ≤ b :=
  sorry

theorem covBy_succ_of_not_isMax (h : ¬IsMax a) : a ⋖ succ a :=
  sorry

theorem succ_le_iff_of_not_isMax (ha : ¬IsMax a) : succ a ≤ b ↔ a < b :=
  sorry

theorem lt_succ_iff_of_not_isMax (ha : ¬IsMax a) : b < succ a ↔ b ≤ a :=
  sorry

theorem succ_mono : Monotone (succ : α → α) :=
  sorry

end Preorder

section PartialOrder

variable [PartialOrder α] [SuccOrder α] {a b : α}

theorem succ_eq_iff_isMax : succ a = a ↔ IsMax a :=
  sorry

theorem succ_eq_of_covBy (h : a ⋖ b) : succ a = b :=
  sorry

end PartialOrder

def pred [Preorder α] [PredOrder α] : α → α :=
  sorry

theorem pred_le [Preorder α] [PredOrder α] : ∀ a : α, pred a ≤ a :=
  sorry

end Order

end My
