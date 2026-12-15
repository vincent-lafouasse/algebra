import Algebra.Group.End
import Algebra.Opposites

/-! # The opposite group `Gᵐᵒᵖ`

Mathlib: `Mathlib/Algebra/Group/Opposite.lean`. The type, `op` and `unop`, the `Mul`, `One`,
`Inv` instances and `op_mul`, `op_one`, `op_inv` are in `Algebra/Opposites`.

`Gᵐᵒᵖ` is a copy of `G` with the multiplication reversed: `op a * op b = op (b * a)`. It
explains the reversed order in `Equiv.mulRight_mul`: right translation is a hom *out of
`Gᵐᵒᵖ`*, and a right action of `G` is a left action of `Gᵐᵒᵖ`
(`Algebra/GroupTheory/GroupAction.lean`).
 -/

universe u

namespace My

namespace MulOpposite

variable {α : Type u}

/-! ### The group structure: multiplication reversed -/

instance instGroup [Group α] : Group αᵐᵒᵖ :=
  sorry

instance instCommGroup [CommGroup α] : CommGroup αᵐᵒᵖ :=
  sorry

-- Mathlib: `[Monoid α]` for `op_pow`, `unop_pow`, `[DivInvMonoid α]` for `op_zpow`, `unop_zpow`;
-- here `αᵐᵒᵖ` is a monoid only through `instGroup`
section Group

variable [Group α]

theorem op_pow (x : α) (n : ℕ) : op (x ^ n) = op x ^ n :=
  sorry

theorem unop_pow (x : αᵐᵒᵖ) (n : ℕ) : unop (x ^ n) = unop x ^ n :=
  sorry

theorem op_zpow (x : α) (z : ℤ) : op (x ^ z) = op x ^ z :=
  sorry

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
