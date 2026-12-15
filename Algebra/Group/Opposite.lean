import Algebra.Group.End
import Algebra.Opposites

/-! # Group structure on the opposite `Gᵐᵒᵖ`

Mathlib: `Mathlib/Algebra/Group/Opposite.lean`. The type, `op` and `unop`, the `Mul`, `One`,
`Inv` instances and `op_mul`, `op_one`, `op_inv` are in `Algebra/Opposites`.

`Gᵐᵒᵖ` is a copy of `G` with the multiplication reversed: `op a * op b = op (b * a)`. It
explains the reversed order in `Equiv.mulRight_mul`: right translation is a hom *out of
`Gᵐᵒᵖ`*, and a right action of `G` is a left action of `Gᵐᵒᵖ`
(`Algebra/Group/Action.lean`).
 -/

universe u

namespace My

namespace MulOpposite

variable {α : Type u}

/-! ### Multiplicative structures: multiplication reversed

`*`, `1`, `⁻¹` are those of `Algebra/Opposites`; each instance below adds only the laws. -/

instance instIsRightCancelMul [Mul α] [IsLeftCancelMul α] : IsRightCancelMul αᵐᵒᵖ :=
  sorry

instance instIsLeftCancelMul [Mul α] [IsRightCancelMul α] : IsLeftCancelMul αᵐᵒᵖ :=
  sorry

instance instIsCancelMul [Mul α] [IsCancelMul α] : IsCancelMul αᵐᵒᵖ :=
  sorry

instance instSemigroup [Semigroup α] : Semigroup αᵐᵒᵖ where
  mul_assoc := sorry

instance instLeftCancelSemigroup [RightCancelSemigroup α] : LeftCancelSemigroup αᵐᵒᵖ where

instance instRightCancelSemigroup [LeftCancelSemigroup α] : RightCancelSemigroup αᵐᵒᵖ where

instance instCommMagma [CommMagma α] : CommMagma αᵐᵒᵖ where
  mul_comm := sorry

instance instCommSemigroup [CommSemigroup α] : CommSemigroup αᵐᵒᵖ where

instance instMulOneClass [MulOneClass α] : MulOneClass αᵐᵒᵖ where
  one_mul := sorry
  mul_one := sorry

instance instMonoid [Monoid α] : Monoid αᵐᵒᵖ where

instance instLeftCancelMonoid [RightCancelMonoid α] : LeftCancelMonoid αᵐᵒᵖ where

instance instRightCancelMonoid [LeftCancelMonoid α] : RightCancelMonoid αᵐᵒᵖ where

instance instCancelMonoid [CancelMonoid α] : CancelMonoid αᵐᵒᵖ where

instance instCommMonoid [CommMonoid α] : CommMonoid αᵐᵒᵖ where

instance instCancelCommMonoid [CancelCommMonoid α] : CancelCommMonoid αᵐᵒᵖ where

instance instGroup [Group α] : Group αᵐᵒᵖ where
  inv_mul_cancel := sorry
  mul_inv_cancel := sorry

instance instCommGroup [CommGroup α] : CommGroup αᵐᵒᵖ where

section Monoid

variable [Monoid α]

theorem op_pow (x : α) (n : ℕ) : op (x ^ n) = op x ^ n :=
  sorry

theorem unop_pow (x : αᵐᵒᵖ) (n : ℕ) : unop (x ^ n) = unop x ^ n :=
  sorry

end Monoid

-- Mathlib: `[DivInvMonoid α]` (not here)
section Group

variable [Group α]

-- (Mathlib: over `[DivInvMonoid α]`, not here)
theorem op_zpow (x : α) (z : ℤ) : op (x ^ z) = op x ^ z :=
  sorry

-- (Mathlib: over `[DivInvMonoid α]`, not here)
theorem unop_zpow (x : αᵐᵒᵖ) (z : ℤ) : unop (x ^ z) = unop x ^ z :=
  sorry

end Group

variable [Mul α]

theorem semiconjBy_op {a x y : α} : SemiconjBy (op a) (op y) (op x) ↔ SemiconjBy a x y :=
  sorry

theorem semiconjBy_unop {a x y : αᵐᵒᵖ} : SemiconjBy (unop a) (unop y) (unop x) ↔ SemiconjBy a x y :=
  sorry

end MulOpposite

section

open MulOpposite
variable {α : Type u} [Mul α]

theorem SemiconjBy.op {a x y : α} (h : SemiconjBy a x y) : SemiconjBy (op a) (op y) (op x) :=
  sorry

theorem SemiconjBy.unop {a x y : αᵐᵒᵖ} (h : SemiconjBy a x y) :
    SemiconjBy (unop a) (unop y) (unop x) :=
  sorry

theorem Commute.op {x y : α} (h : Commute x y) : Commute (op x) (op y) :=
  sorry

theorem Commute.unop {x y : αᵐᵒᵖ} (h : Commute x y) : Commute (unop x) (unop y) :=
  sorry

end

namespace MulOpposite

variable {α : Type u} [Mul α]

theorem commute_op {x y : α} : Commute (op x) (op y) ↔ Commute x y :=
  sorry

theorem commute_unop {x y : αᵐᵒᵖ} : Commute (unop x) (unop y) ↔ Commute x y :=
  sorry

end MulOpposite

end My
