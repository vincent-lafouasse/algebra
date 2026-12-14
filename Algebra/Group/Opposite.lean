import Algebra.Group.End
import Algebra.Opposites

/-! # The opposite group `Gᵐᵒᵖ`

Mathlib: `Mathlib/Algebra/Group/Opposite.lean`. The type, `op` and `unop` are in
`Algebra/Opposites`. Mathlib puts the `Mul`, `One`, `Inv` instances and `op_mul`, `op_one`,
`op_inv` there too, under `[Mul α]`, `[One α]`, `[Inv α]`; here they need `[Group α]`.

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

variable [Group α]

instance : Mul αᵐᵒᵖ :=
  sorry

instance : One αᵐᵒᵖ :=
  sorry

instance : Inv αᵐᵒᵖ :=
  sorry

instance instGroup : Group αᵐᵒᵖ :=
  sorry

theorem op_mul (x y : α) : op (x * y) = op y * op x :=
  sorry

theorem unop_mul (x y : αᵐᵒᵖ) : unop (x * y) = unop y * unop x :=
  sorry

theorem op_one : op (1 : α) = 1 :=
  sorry

theorem unop_one : unop (1 : αᵐᵒᵖ) = 1 :=
  sorry

theorem op_inv (x : α) : op x⁻¹ = (op x)⁻¹ :=
  sorry

theorem unop_inv (x : αᵐᵒᵖ) : unop x⁻¹ = (unop x)⁻¹ :=
  sorry

theorem op_eq_one_iff (a : α) : op a = 1 ↔ a = 1 :=
  sorry

theorem unop_eq_one_iff (a : αᵐᵒᵖ) : unop a = 1 ↔ a = 1 :=
  sorry

theorem op_pow (x : α) (n : ℕ) : op (x ^ n) = op x ^ n :=
  sorry

theorem unop_pow (x : αᵐᵒᵖ) (n : ℕ) : unop (x ^ n) = unop x ^ n :=
  sorry

theorem op_zpow (x : α) (z : ℤ) : op (x ^ z) = op x ^ z :=
  sorry

theorem unop_zpow (x : αᵐᵒᵖ) (z : ℤ) : unop (x ^ z) = unop x ^ z :=
  sorry

-- Mathlib: `[Mul α]` for these four and the four below; `*` on `αᵐᵒᵖ` exists here only for a
-- group
theorem semiconjBy_op {a x y : α} : SemiconjBy (op a) (op y) (op x) ↔ SemiconjBy a x y :=
  sorry

theorem semiconjBy_unop {a x y : αᵐᵒᵖ} :
    SemiconjBy (unop a) (unop y) (unop x) ↔ SemiconjBy a x y :=
  sorry

theorem commute_op {x y : α} : Commute (op x) (op y) ↔ Commute x y :=
  sorry

theorem commute_unop {x y : αᵐᵒᵖ} : Commute (unop x) (unop y) ↔ Commute x y :=
  sorry

end MulOpposite

instance MulOpposite.instCommGroup {α : Type u} [CommGroup α] : CommGroup αᵐᵒᵖ :=
  sorry

section

open MulOpposite

variable {α : Type u} [Group α]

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

end My
