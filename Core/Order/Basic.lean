import Core.Order.Defs.PartialOrder

/-! # Pulling an order back along a function

Mathlib: `Mathlib/Order/Basic.lean` (`Preorder.lift`, `PartialOrder.lift`, `Subtype.le`).

Given `f : α → β` and an order on `β`, read `a ≤ b` in `α` as `f a ≤ f b` in `β`. That is always
a preorder; it is a partial order when `f` is injective. Not instances.

A subtype `{x // p x}` gets the order of `α`, so a set of elements `↥(Set.Ici a)` (everything
above `a`) is ordered too. -/

universe u v

namespace My

variable {α : Type u} {β : Type v}

abbrev Preorder.lift [Preorder β] (f : α → β) : Preorder α where
  le a b := f a ≤ f b
  le_refl a := le_refl (f a)
  le_trans _ _ _ := le_trans

abbrev PartialOrder.lift [PartialOrder β] (f : α → β) (inj : Function.Injective f) : PartialOrder α
    where
  toPreorder := Preorder.lift f
  le_antisymm _a _b hab hba := inj <| le_antisymm hab hba

/-! ### Subtypes inherit the order -/

instance Subtype.le {α : Type u} [LE α] {p : α → Prop} : LE (Subtype p) :=
  sorry

theorem Subtype.coe_le_coe {α : Type u} [LE α] {p : α → Prop} {x y : Subtype p} :
    x.val ≤ y.val ↔ x ≤ y :=
  sorry

instance Subtype.preorder {α : Type u} [Preorder α] (p : α → Prop) : Preorder (Subtype p) :=
  { toLE := Subtype.le, le_refl := sorry, le_trans := sorry, lt_iff_le_not_ge := sorry }

instance Subtype.partialOrder {α : Type u} [PartialOrder α] (p : α → Prop) :
    PartialOrder (Subtype p) :=
  { toPreorder := Subtype.preorder p, le_antisymm := sorry }

end My
