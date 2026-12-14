import Core.Order.Defs.PartialOrder
import Core.Order.Defs.LinearOrder

/-! # Pulling an order back along a function

Mathlib: `Mathlib/Order/Basic.lean` (`Preorder.lift`, `PartialOrder.lift`, `Subtype.le`).

Given `f : α → β` and an order on `β`, read `a ≤ b` in `α` as `f a ≤ f b` in `β`. That is always
a preorder; it is a partial order when `f` is injective. Not instances.

A subtype `{x // p x}` gets the order of `α`, so a set of elements `↥(Set.Ici a)` (everything
above `a`) is ordered too.

Then basic facts on `≤`, `<`, `=` between two elements, and `DenselyOrdered`. -/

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

theorem Subtype.mk_le_mk {α : Type u} [LE α] {p : α → Prop} {x y : α} {hx : p x} {hy : p y} :
    (⟨x, hx⟩ : Subtype p) ≤ ⟨y, hy⟩ ↔ x ≤ y :=
  sorry

-- (Mathlib: for `[LT α]`, with its own `LT (Subtype p)`; here `<` comes with the preorder)
theorem Subtype.mk_lt_mk {α : Type u} [Preorder α] {p : α → Prop} {x y : α} {hx : p x}
    {hy : p y} : (⟨x, hx⟩ : Subtype p) < ⟨y, hy⟩ ↔ x < y :=
  sorry

theorem Subtype.coe_lt_coe {α : Type u} [Preorder α] {p : α → Prop} {x y : Subtype p} :
    (x : α) < y ↔ x < y :=
  sorry

/-! ### Comparing two elements -/

section Preorder

variable [Preorder α] {a b : α}

theorem lt_self_iff_false (x : α) : x < x ↔ False :=
  sorry

theorem ne_of_not_le (h : ¬a ≤ b) : a ≠ b :=
  sorry

-- on a one-point type all elements are equal, so `≤` always holds and `<` never does
theorem le_of_subsingleton [Subsingleton α] : a ≤ b :=
  sorry

theorem not_lt_of_subsingleton [Subsingleton α] : ¬a < b :=
  sorry

-- `a ≤ b` tested against everything below `a`
theorem le_of_forall_le (H : ∀ c, c ≤ a → c ≤ b) : a ≤ b :=
  sorry

theorem forall_le_iff_le : (∀ ⦃c⦄, c ≤ a → c ≤ b) ↔ a ≤ b :=
  sorry

end Preorder

section PartialOrder

variable [PartialOrder α] {a b : α}

theorem Ne.lt_of_le : a ≠ b → a ≤ b → a < b :=
  sorry

theorem lt_iff_le_and_ne : a < b ↔ a ≤ b ∧ a ≠ b :=
  sorry

-- set_option: see `Decidable.lt_or_eq_of_le` (`Order/Defs/PartialOrder`)
set_option linter.extra.unusedDecidableInType false in
protected theorem Decidable.eq_or_lt_of_le [DecidableLE α] (h : a ≤ b) : a = b ∨ a < b :=
  sorry

theorem eq_or_lt_of_le (h : a ≤ b) : a = b ∨ a < b :=
  sorry

set_option linter.extra.unusedDecidableInType false in
protected theorem Decidable.le_iff_eq_or_lt [DecidableLE α] : a ≤ b ↔ a = b ∨ a < b :=
  sorry

theorem le_iff_eq_or_lt : a ≤ b ↔ a = b ∨ a < b :=
  sorry

theorem eq_of_le_of_not_lt (h₁ : a ≤ b) (h₂ : ¬a < b) : a = b :=
  sorry

theorem Ne.le_iff_lt (h : a ≠ b) : a ≤ b ↔ a < b :=
  sorry

end PartialOrder

section LinearOrder

variable [LinearOrder α] {a b : α}

-- `a ≤ b` tested against everything strictly below `a`
theorem le_of_forall_lt (H : ∀ c, c < a → c < b) : a ≤ b :=
  sorry

theorem forall_lt_iff_le : (∀ ⦃c⦄, c < a → c < b) ↔ a ≤ b :=
  sorry

theorem eq_of_forall_lt_iff (h : ∀ c, c < a ↔ c < b) : a = b :=
  sorry

theorem Ne.lt_or_gt (h : a ≠ b) : a < b ∨ b < a :=
  sorry

theorem lt_or_lt_iff_ne : a < b ∨ b < a ↔ a ≠ b :=
  sorry

end LinearOrder

/-! ### Dense orders

Between any two elements there is a third (ℚ and ℝ, not ℕ or ℤ). -/

class DenselyOrdered (α : Type u) [LT α] : Prop where
  dense : ∀ a₁ a₂ : α, a₁ < a₂ → ∃ a, a₁ < a ∧ a < a₂

theorem exists_between [LT α] [DenselyOrdered α] {a₁ a₂ : α} : a₁ < a₂ → ∃ a, a₁ < a ∧ a < a₂ :=
  sorry

-- in a dense linear order, `a₁ ≤ a₂` if `a₁` is below everything above `a₂`
theorem le_of_forall_gt_imp_ge_of_dense [LinearOrder α] [DenselyOrdered α] {a₁ a₂ : α}
    (h : ∀ a, a₂ < a → a₁ ≤ a) : a₁ ≤ a₂ :=
  sorry

end My
