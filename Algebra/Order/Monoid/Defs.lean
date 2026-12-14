import Algebra.Order.Monoid.Unbundled.Basic
import Algebra.Group.Monoid
import Core.Order.Defs.LinearOrder

/-! # Ordered monoids

Mathlib: `Mathlib/Algebra/Order/Monoid/Defs.lean`.

Mixins over `[CommMonoid α] [Preorder α]`: multiplication is monotone (`IsOrderedMonoid`), and
moreover cancellative for `≤` (`IsOrderedCancelMonoid`). An ordered commutative group is
`[CommGroup α] [PartialOrder α] [IsOrderedMonoid α]`; there is no separate class.

The additive versions (`IsOrderedAddMonoid`, for ℕ and ℤ) wait on `AddCommMonoid`. -/

universe u

namespace My

class IsOrderedMonoid (α : Type u) [CommMonoid α] [Preorder α] : Prop where
  protected mul_le_mul_left (a b : α) : a ≤ b → ∀ c, a * c ≤ b * c
  protected mul_le_mul_right (a b : α) : a ≤ b → ∀ c, c * a ≤ c * b := sorry

class IsOrderedCancelMonoid (α : Type u) [CommMonoid α] [Preorder α] : Prop extends
    IsOrderedMonoid α where
  protected le_of_mul_le_mul_left : ∀ a b c : α, a * b ≤ a * c → b ≤ c
  protected le_of_mul_le_mul_right : ∀ a b c : α, b * a ≤ c * a → b ≤ c := sorry

variable {α : Type u} [CommMonoid α] [Preorder α]

instance IsOrderedMonoid.toMulLeftMono [IsOrderedMonoid α] : MulLeftMono α :=
  sorry

instance IsOrderedMonoid.toMulRightMono [IsOrderedMonoid α] : MulRightMono α :=
  sorry

instance IsOrderedCancelMonoid.toMulLeftReflectLE [IsOrderedCancelMonoid α] : MulLeftReflectLE α :=
  sorry

instance IsOrderedCancelMonoid.toMulRightReflectLE [IsOrderedCancelMonoid α] :
    MulRightReflectLE α :=
  sorry

theorem IsOrderedMonoid.of_mulLeftMono [MulLeftMono α] : IsOrderedMonoid α :=
  sorry

theorem IsOrderedMonoid.of_mulRightMono [MulRightMono α] : IsOrderedMonoid α :=
  sorry

section Linear

variable {β : Type u} [CommMonoid β] [LinearOrder β] [IsOrderedMonoid β] {a : β}

theorem one_le_mul_self_iff : 1 ≤ a * a ↔ 1 ≤ a :=
  sorry

theorem one_lt_mul_self_iff : 1 < a * a ↔ 1 < a :=
  sorry

theorem mul_self_le_one_iff : a * a ≤ 1 ↔ a ≤ 1 :=
  sorry

theorem mul_self_lt_one_iff : a * a < 1 ↔ a < 1 :=
  sorry

end Linear

end My
