import Core.Order.BoundedOrder
import Core.Order.Cover
import Core.Order.Max
import Core.Basic.Nontrivial.Defs
import Core.Order.Disjoint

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

theorem IsCoatom.lt_iff [OrderTop α] (h : IsCoatom a) : a < x ↔ x = ⊤ :=
  sorry

theorem IsCoatom.le_iff [OrderTop α] (h : IsCoatom a) : a ≤ x ↔ x = ⊤ ∨ x = a :=
  sorry

theorem IsAtom.bot_lt [OrderBot α] (h : IsAtom a) : ⊥ < a :=
  sorry

theorem IsCoatom.lt_top [OrderTop α] (h : IsCoatom a) : a < ⊤ :=
  sorry

theorem IsAtom.le_iff_eq [OrderBot α] {b : α} (ha : IsAtom a) (hb : b ≠ ⊥) : b ≤ a ↔ b = a :=
  sorry

theorem IsCoatom.le_iff_eq [OrderTop α] {b : α} (ha : IsCoatom a) (hb : b ≠ ⊤) :
    a ≤ b ↔ b = a :=
  sorry

theorem IsAtom.ne_iff_eq_bot [OrderBot α] {b : α} (ha : IsAtom a) (hba : b ≤ a) :
    b ≠ a ↔ b = ⊥ :=
  sorry

theorem IsAtom.ne_bot_iff_eq [OrderBot α] {b : α} (ha : IsAtom a) (hba : b ≤ a) :
    b ≠ ⊥ ↔ b = a :=
  sorry

end PartialOrder

section SemilatticeInf

variable [SemilatticeInf α] [OrderBot α] {a b : α}

theorem IsAtom.not_disjoint_iff_le (ha : IsAtom a) : ¬Disjoint a b ↔ a ≤ b :=
  sorry

theorem IsAtom.not_le_iff_disjoint (ha : IsAtom a) : ¬a ≤ b ↔ Disjoint a b :=
  sorry

theorem IsAtom.disjoint_of_ne (ha : IsAtom a) (hb : IsAtom b) (hab : a ≠ b) : Disjoint a b :=
  sorry

theorem IsAtom.inf_eq_bot_of_ne (ha : IsAtom a) (hb : IsAtom b) (hab : a ≠ b) : a ⊓ b = ⊥ :=
  sorry

end SemilatticeInf

section SemilatticeSup

variable [SemilatticeSup α] [OrderTop α] {a b : α}

theorem IsCoatom.not_codisjoint_iff_le (ha : IsCoatom a) : ¬Codisjoint a b ↔ b ≤ a :=
  sorry

theorem IsCoatom.not_le_iff_codisjoint (ha : IsCoatom a) : ¬b ≤ a ↔ Codisjoint a b :=
  sorry

theorem IsCoatom.codisjoint_of_ne (ha : IsCoatom a) (hb : IsCoatom b) (hab : a ≠ b) :
    Codisjoint a b :=
  sorry

theorem IsCoatom.sup_eq_top_of_ne (ha : IsCoatom a) (hb : IsCoatom b) (hab : a ≠ b) :
    a ⊔ b = ⊤ :=
  sorry

end SemilatticeSup

/-! ### Atomic and coatomic orders -/

section Atomic

variable (α) [PartialOrder α]

class IsAtomic [OrderBot α] : Prop where
  eq_bot_or_exists_atom_le : ∀ b : α, b = ⊥ ∨ ∃ a : α, IsAtom a ∧ a ≤ b

class IsCoatomic [OrderTop α] : Prop where
  eq_top_or_exists_le_coatom : ∀ b : α, b = ⊤ ∨ ∃ a : α, IsCoatom a ∧ b ≤ a

export IsAtomic (eq_bot_or_exists_atom_le)
export IsCoatomic (eq_top_or_exists_le_coatom)

end Atomic

/-! ### Simple orders -/

class IsSimpleOrder (α : Type u) [LE α] [BoundedOrder α] : Prop extends Nontrivial α where
  eq_bot_or_eq_top : ∀ a : α, a = ⊥ ∨ a = ⊤

theorem IsSimpleOrder.bot_ne_top [LE α] [BoundedOrder α] [IsSimpleOrder α] : (⊥ : α) ≠ (⊤ : α) :=
  sorry

theorem isAtom_top [PartialOrder α] [BoundedOrder α] [IsSimpleOrder α] : IsAtom (⊤ : α) :=
  sorry

theorem isSimpleOrder_iff_isAtom_top [PartialOrder α] [BoundedOrder α] :
    IsSimpleOrder α ↔ IsAtom (⊤ : α) :=
  sorry

export IsSimpleOrder (eq_bot_or_eq_top)

section IsSimpleOrder

variable [PartialOrder α] [BoundedOrder α] [IsSimpleOrder α]

theorem isCoatom_bot : IsCoatom (⊥ : α) :=
  sorry

theorem isAtom_iff_eq_top {a : α} : IsAtom a ↔ a = ⊤ :=
  sorry

theorem isCoatom_iff_eq_bot {a : α} : IsCoatom a ↔ a = ⊥ :=
  sorry

theorem bot_covBy_top : (⊥ : α) ⋖ ⊤ :=
  sorry

theorem IsSimpleOrder.eq_bot_of_lt {a b : α} (h : a < b) : a = ⊥ :=
  sorry

theorem IsSimpleOrder.eq_top_of_lt {a b : α} (h : a < b) : b = ⊤ :=
  sorry

theorem IsSimpleOrder.bot_lt_iff_eq_top {a : α} : ⊥ < a ↔ a = ⊤ :=
  sorry

theorem IsSimpleOrder.lt_top_iff_eq_bot {a : α} : a < ⊤ ↔ a = ⊥ :=
  sorry

end IsSimpleOrder

end My
