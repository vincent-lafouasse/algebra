import Core.Order.Defs.LinearOrder

/-! # The order on ℕ

Mathlib: `Mathlib/Data/Nat/Basic.lean` (`Nat.instLinearOrder`).

Core Lean's `≤` and `<` on `Nat`, with `Nat.decLe`, as a `My.LinearOrder`. -/

namespace My

instance Nat.instLinearOrder : LinearOrder Nat :=
  { toLE := instLENat, toLT := instLTNat, le_refl := sorry, le_trans := sorry,
    lt_iff_le_not_ge := sorry, le_antisymm := sorry, le_total := sorry,
    toDecidableLE := Nat.decLe }

end My
