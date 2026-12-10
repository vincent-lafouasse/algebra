import Core.Order.Defs.Unbundled

/-! # Szpilrajn's extension theorem

Mathlib: `Mathlib/Order/Extension/Linear.lean`.

Every partial order extends to a linear order.

Mathlib states the extension as `r ≤ s` in the order on relations; that order is not here yet,
so the statement spells it out. Mathlib also bundles the result (`LinearExtension α`, with a
`LinearOrder` instance) ⇒ `LinearOrder`. -/

universe u

namespace My

theorem extend_partialOrder {α : Type u} (r : α → α → Prop) [IsPartialOrder α r] :
    ∃ s : α → α → Prop, IsLinearOrder α s ∧ ∀ a b, r a b → s a b :=
  sorry

end My
