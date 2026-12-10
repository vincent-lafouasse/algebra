import Core.Order.Defs.LinearOrder

/-! # The order on ℤ

Mathlib: `Mathlib/Data/Int/Order/Basic.lean` (`Int.instLinearOrder`).

Core Lean's `≤` and `<` on `Int`, with `Int.decLe`, as a `My.LinearOrder`. -/

namespace My

instance Int.instLinearOrder : LinearOrder Int :=
  { toLE := Int.instLEInt, toLT := Int.instLTInt, le_refl := sorry, le_trans := sorry,
    lt_iff_le_not_ge := sorry, le_antisymm := sorry, le_total := sorry,
    toDecidableLE := Int.decLe }

end My
