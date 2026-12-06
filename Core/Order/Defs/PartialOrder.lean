/-! # Preorders and partial orders

Mathlib: `Mathlib/Order/Defs/PartialOrder.lean`.

A preorder is a reflexive, transitive `≤`; a partial order is also antisymmetric. These are
what `Monotone`, `GaloisConnection` and order isomorphisms are stated for; `Set α` and
`Subgroup G` are partial orders.

Unlike Mathlib's `Preorder`, there is no `<` field yet. Mathlib's has the default
`a < b := a ≤ b ∧ ¬b ≤ a` and the law `lt_iff_le_not_ge` (default proof `by intros; rfl`), so
adding it later leaves existing instances unchanged. Add it when something needs strict
inequalities (well-orders, ordered fields). -/

universe u

namespace My

class Preorder (α : Type u) extends LE α where
  protected le_refl : ∀ a : α, a ≤ a
  protected le_trans : ∀ a b c : α, a ≤ b → b ≤ c → a ≤ c

class PartialOrder (α : Type u) extends Preorder α where
  protected le_antisymm : ∀ a b : α, a ≤ b → b ≤ a → a = b

section Preorder

variable {α : Type u} [Preorder α] {a b c : α}

theorem le_refl (a : α) : a ≤ a :=
  Preorder.le_refl a

-- `le_refl` with `a` implicit, for when Lean can find it
theorem le_rfl : a ≤ a :=
  le_refl a

theorem le_trans : a ≤ b → b ≤ c → a ≤ c :=
  Preorder.le_trans a b c

theorem le_of_eq (hab : a = b) : a ≤ b := by
  subst hab
  exact le_refl a

-- (Mathlib: `Eq.le`, `Eq.ge`, so `h.le` and `h.ge` work on any `h : a = b`)
theorem Eq.le (hab : a = b) : a ≤ b :=
  le_of_eq hab

theorem Eq.ge (hab : a = b) : b ≤ a :=
  le_of_eq hab.symm

-- lets `calc` chain `≤` steps
instance : @Trans α α α LE.le LE.le LE.le :=
  Trans.mk le_trans

end Preorder

section PartialOrder

variable {α : Type u} [PartialOrder α] {a b : α}

theorem le_antisymm : a ≤ b → b ≤ a → a = b :=
  PartialOrder.le_antisymm a b

theorem le_antisymm_iff : a = b ↔ a ≤ b ∧ b ≤ a := by
  refine Iff.intro ?_ λ ⟨hab, hba⟩ => le_antisymm hab hba
  intro he
  subst he
  exact And.intro le_rfl le_rfl

-- two elements with the same lower bounds are equal
theorem eq_of_forall_le_iff (H : ∀ c, c ≤ a ↔ c ≤ b) : a = b :=
  have hab := H a |> Iff.mp <| le_refl a
  have hba := H b |> Iff.mpr <| le_refl b
  le_antisymm hab hba

-- two elements with the same upper bounds are equal
theorem eq_of_forall_ge_iff (H : ∀ c, a ≤ c ↔ b ≤ c) : a = b :=
  have hab := H b |> Iff.mpr <| le_refl b
  have hba := H a |> Iff.mp <| le_refl a
  le_antisymm hab hba

end PartialOrder

end My
