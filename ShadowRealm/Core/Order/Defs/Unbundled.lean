import Core.Order.Defs.PartialOrder
import Core.Data.Set

/-! # Unbundled order relations

Mathlib: `Mathlib/Order/Defs/Unbundled.lean`.

Properties of a relation `r : α → α → Prop` as classes, without a `≤` instance on `α`.
`Std.Refl`, `Std.Antisymm`, `Std.Total` come from core Lean.

Also upper and lower sets: closed upward (downward) along `≤`. -/

universe u

namespace My

class IsTrans (α : Sort u) (r : α → α → Prop) : Prop where
  trans : ∀ a b c, r a b → r b c → r a c

class IsPreorder (α : Sort u) (r : α → α → Prop) : Prop extends Std.Refl r, IsTrans α r

class IsPartialOrder (α : Sort u) (r : α → α → Prop) : Prop extends IsPreorder α r, Std.Antisymm r

class IsLinearOrder (α : Sort u) (r : α → α → Prop) : Prop extends IsPartialOrder α r, Std.Total r

-- (Mathlib: from `Preorder`'s fields, in `Mathlib/Order/Defs/PartialOrder.lean`)
instance {α : Type u} [Preorder α] : IsPreorder α (· ≤ ·) :=
  sorry

instance {α : Type u} [PartialOrder α] : IsPartialOrder α (· ≤ ·) :=
  sorry

/-! ### Upper and lower sets -/

def IsUpperSet {α : Type u} [LE α] (s : Set α) : Prop :=
  sorry

def IsLowerSet {α : Type u} [LE α] (s : Set α) : Prop :=
  sorry

-- (not in Mathlib, where the definition unfolds)
theorem isUpperSet_def {α : Type u} [LE α] {s : Set α} :
    IsUpperSet s ↔ ∀ ⦃a b : α⦄, a ≤ b → a ∈ s → b ∈ s :=
  sorry

-- (not in Mathlib, where the definition unfolds)
theorem isLowerSet_def {α : Type u} [LE α] {s : Set α} :
    IsLowerSet s ↔ ∀ ⦃a b : α⦄, b ≤ a → a ∈ s → b ∈ s :=
  sorry

structure UpperSet (α : Type u) [LE α] where
  carrier : Set α
  upper' : IsUpperSet carrier

structure LowerSet (α : Type u) [LE α] where
  carrier : Set α
  lower' : IsLowerSet carrier

end My
