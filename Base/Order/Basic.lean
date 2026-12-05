import Base.Order.Defs.PartialOrder

/-! # Pulling an order back along a function

Mathlib: `Mathlib/Order/Basic.lean` (`Preorder.lift`, `PartialOrder.lift`).

Given `f : α → β` and an order on `β`, read `a ≤ b` in `α` as `f a ≤ f b` in `β`. That is always
a preorder; it is a partial order when `f` is injective. Not instances: a type opts in with
`instance : PartialOrder α := PartialOrder.lift f hf`. -/

universe u v

namespace My

variable {α : Type u} {β : Type v}

abbrev Preorder.lift [Preorder β] (f : α → β) : Preorder α :=
  sorry

abbrev PartialOrder.lift [PartialOrder β] (f : α → β) (inj : Function.Injective f) :
    PartialOrder α :=
  sorry

end My
