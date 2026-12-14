import Core.Order.Defs.LinearOrder
import Core.Data.Int.Notation

/-! # The order on ℤ

Mathlib: `Mathlib/Data/Int/Order/Basic.lean` (`Int.instLinearOrder`).

Core Lean's `≤` and `<` on `Int`, as a `My.LinearOrder`. -/

namespace My

instance Int.instLinearOrder : LinearOrder ℤ :=
  { toLE := sorry, toLT := sorry, le_refl := sorry, le_trans := sorry, lt_iff_le_not_ge := sorry,
    le_antisymm := sorry, le_total := sorry, min := sorry, max := sorry, compare := sorry,
    toDecidableLE := sorry, toDecidableEq := sorry, toDecidableLT := sorry, min_def := sorry,
    max_def := sorry, compare_eq_compareOfLessAndEq := sorry }

end My
