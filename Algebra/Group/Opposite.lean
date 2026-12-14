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

end MulOpposite

end My
