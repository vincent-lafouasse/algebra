import Core.Order.Defs.LinearOrder
import Core.Data.Nat.Notation

/-! # The order on ℕ

Mathlib: `Mathlib/Data/Nat/Basic.lean` (`Nat.instLinearOrder`).

Core Lean's `≤` and `<` on `Nat`, as a `My.LinearOrder`. -/

namespace My

instance Nat.instLinearOrder : LinearOrder ℕ :=
  { toLE := sorry, toLT := sorry, le_refl := sorry, le_trans := sorry, lt_iff_le_not_ge := sorry,
    le_antisymm := sorry, le_total := sorry, min := sorry, max := sorry, compare := sorry,
    toDecidableLE := sorry, toDecidableEq := sorry, toDecidableLT := sorry, min_def := sorry,
    max_def := sorry, compare_eq_compareOfLessAndEq := sorry }

end My
