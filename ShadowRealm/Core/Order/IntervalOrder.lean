import Core.Order.Defs.LinearOrder
import Core.Basic.Finite.Defs

/-! # Interval orders and semiorders

Not in Mathlib; names and statements are this library's.

An interval order is a partial order with no induced `2 + 2` (two disjoint two-element chains,
incomparable across). A semiorder is an interval order with, in addition, no induced `3 + 1` (a
three-element chain and an element incomparable to all three).

Fishburn's theorem: a finite partial order is an interval order iff its elements can be sent to
closed intervals of a linear order, with `a < b` exactly when the interval of `a` lies wholly to
the left of that of `b`. -/

universe u

namespace My

class IsIntervalOrder (α : Type u) [PartialOrder α] : Prop where
  -- no `2 + 2`
  lt_or_lt_of_lt_of_lt : ∀ a b c d : α, a < b → c < d → a < d ∨ c < b

class IsSemiorder (α : Type u) [PartialOrder α] : Prop extends IsIntervalOrder α where
  -- no `3 + 1`
  lt_or_lt_of_lt_of_lt' : ∀ a b c d : α, a < b → b < c → a < d ∨ d < c

variable {α : Type u} [PartialOrder α]

instance LinearOrder.isSemiorder {β : Type u} [LinearOrder β] : IsSemiorder β :=
  sorry

-- an interval order: every pair of strict down-sets is nested
theorem isIntervalOrder_iff_downsets_nested :
    IsIntervalOrder α ↔ ∀ a b : α, (∀ x, x < a → x < b) ∨ (∀ x, x < b → x < a) :=
  sorry

-- Fishburn
theorem isIntervalOrder_iff_exists_intervals [Finite α] :
    IsIntervalOrder α ↔ ∃ (β : Type u) (_ : LinearOrder β) (l r : α → β),
      (∀ a, l a ≤ r a) ∧ ∀ a b, a < b ↔ r a < l b :=
  sorry

end My
