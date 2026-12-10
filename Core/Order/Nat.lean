import Core.Order.Defs.PartialOrder

/-! # The order on ℕ

Mathlib: `Mathlib/Data/Nat/Basic.lean` (`Nat.instLinearOrder`).

Core Lean's `≤` and `<` on `Nat`, as a `My.PartialOrder`. Mathlib makes it a `LinearOrder`;
that class is not here yet. -/

namespace My

-- (Mathlib: `Nat.instLinearOrder`)
instance Nat.instPartialOrder : PartialOrder Nat :=
  { toLE := instLENat, toLT := instLTNat, le_refl := sorry, le_trans := sorry,
    lt_iff_le_not_ge := sorry, le_antisymm := sorry }

end My
