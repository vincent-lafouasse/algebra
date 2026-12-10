import Core.Order.BoundedOrder
import Core.Order.Cover
import Core.Order.Max
import Core.Basic.Nontrivial.Defs

/-! # Atoms, coatoms and simple orders

Mathlib: `Mathlib/Order/Atoms.lean`.

`IsAtom a`: `a ≠ ⊥` and nothing lies strictly between `⊥` and `a`; equivalently `⊥ ⋖ a`.
`IsCoatom` is the dual. `IsSimpleOrder α`: `⊥ ≠ ⊤` and nothing else, so `⊤` is an atom.
In a subgroup lattice: the atoms are the minimal nontrivial subgroups, the coatoms the maximal
subgroups, and a group is simple when its lattice of normal subgroups is a simple order.

`isAtom_def` and `isCoatom_def` are the interface (not in Mathlib, where the definitions
unfold). -/

universe u

namespace My

variable {α : Type u}

section Preorder

variable [Preorder α] {a b x : α}

def IsAtom [OrderBot α] (a : α) : Prop :=
  sorry

def IsCoatom [OrderTop α] (a : α) : Prop :=
  sorry

theorem isAtom_def [OrderBot α] : IsAtom a ↔ a ≠ ⊥ ∧ ∀ b, b < a → b = ⊥ :=
  sorry

theorem isCoatom_def [OrderTop α] : IsCoatom a ↔ a ≠ ⊤ ∧ ∀ b, a < b → b = ⊤ :=
  sorry

theorem IsAtom.ne_bot [OrderBot α] (ha : IsAtom a) : a ≠ ⊥ :=
  sorry

theorem IsCoatom.ne_top [OrderTop α] (ha : IsCoatom a) : a ≠ ⊤ :=
  sorry

theorem isAtom_iff_le_of_ge [OrderBot α] : IsAtom a ↔ a ≠ ⊥ ∧ ∀ b ≠ ⊥, b ≤ a → a ≤ b :=
  sorry

theorem minimal_ne_bot_iff [OrderBot α] : Minimal (· ≠ ⊥) a ↔ IsAtom a :=
  sorry

-- (Mathlib: generated from `minimal_ne_bot_iff` by `to_dual`)
theorem maximal_ne_top_iff [OrderTop α] : Maximal (· ≠ ⊤) a ↔ IsCoatom a :=
  sorry

end Preorder

section PartialOrder

variable [PartialOrder α] {a x : α}

theorem IsAtom.lt_iff [OrderBot α] (h : IsAtom a) : x < a ↔ x = ⊥ :=
  sorry

theorem IsAtom.le_iff [OrderBot α] (h : IsAtom a) : x ≤ a ↔ x = ⊥ ∨ x = a :=
  sorry

theorem bot_covBy_iff [OrderBot α] : ⊥ ⋖ a ↔ IsAtom a :=
  sorry

-- (Mathlib: generated from `bot_covBy_iff` by `to_dual`)
theorem covBy_top_iff [OrderTop α] : a ⋖ ⊤ ↔ IsCoatom a :=
  sorry

end PartialOrder

/-! ### Simple orders -/

class IsSimpleOrder (α : Type u) [LE α] [BoundedOrder α] : Prop extends Nontrivial α where
  eq_bot_or_eq_top : ∀ a : α, a = ⊥ ∨ a = ⊤

theorem IsSimpleOrder.bot_ne_top [LE α] [BoundedOrder α] [IsSimpleOrder α] :
    (⊥ : α) ≠ (⊤ : α) :=
  sorry

theorem isAtom_top [PartialOrder α] [BoundedOrder α] [IsSimpleOrder α] : IsAtom (⊤ : α) :=
  sorry

theorem isSimpleOrder_iff_isAtom_top [PartialOrder α] [BoundedOrder α] :
    IsSimpleOrder α ↔ IsAtom (⊤ : α) :=
  sorry

end My
