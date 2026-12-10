import Core.Order.Defs.PartialOrder

/-! # Linear orders

Mathlib: `Mathlib/Order/Defs/LinearOrder.lean`.

A partial order in which any two elements are comparable. As in Mathlib, `≤` is decidable, and
`min`, `max` and `compare` are fields with defaults, characterised by `min_def`, `max_def` and
`compare_eq_compareOfLessAndEq`. -/

universe u

namespace My

class LinearOrder (α : Type u) extends PartialOrder α, Min α, Max α, Ord α where
  protected le_total (a b : α) : a ≤ b ∨ b ≤ a
  toDecidableLE : DecidableLE α
  toDecidableEq : DecidableEq α := @decidableEqOfDecidableLE _ _ toDecidableLE
  toDecidableLT : DecidableLT α := @decidableLTOfDecidableLE _ _ toDecidableLE
  min := λ a b => if a ≤ b then a else b
  max := λ a b => if a ≤ b then b else a
  protected min_def : ∀ a b, min a b = if a ≤ b then a else b := by
    intros; rfl
  protected max_def : ∀ a b, max a b = if a ≤ b then b else a := by
    intros; rfl
  compare a b := compareOfLessAndEq a b
  compare_eq_compareOfLessAndEq : ∀ a b, compare a b = compareOfLessAndEq a b := sorry

attribute [instance] LinearOrder.toDecidableLE LinearOrder.toDecidableEq LinearOrder.toDecidableLT

variable {α : Type u} [LinearOrder α] {a b : α}

theorem le_total (a b : α) : a ≤ b ∨ b ≤ a :=
  sorry

theorem lt_or_ge (a b : α) : a < b ∨ b ≤ a :=
  sorry

theorem le_or_gt (a b : α) : a ≤ b ∨ b < a :=
  sorry

theorem lt_trichotomy (a b : α) : a < b ∨ a = b ∨ b < a :=
  sorry

theorem not_le : ¬a ≤ b ↔ b < a :=
  sorry

theorem not_lt : ¬a < b ↔ b ≤ a :=
  sorry

end My
