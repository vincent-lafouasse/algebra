import Base

/-! # Preorders and partial orders

Mathlib: `Mathlib/Order/Defs/PartialOrder.lean`.

A preorder is a reflexive, transitive `≤`; a partial order is also antisymmetric.

`<` is a field with a default, characterised by `lt_iff_le_not_ge`. -/

universe u

namespace My

class Preorder (α : Type u) extends LE α, LT α where
  protected le_refl : ∀ a : α, a ≤ a
  protected le_trans : ∀ a b c : α, a ≤ b → b ≤ c → a ≤ c
  lt := λ a b => a ≤ b ∧ ¬b ≤ a
  protected lt_iff_le_not_ge : ∀ a b : α, a < b ↔ a ≤ b ∧ ¬b ≤ a := by
    intros; rfl

class PartialOrder (α : Type u) extends Preorder α where
  protected le_antisymm : ∀ a b : α, a ≤ b → b ≤ a → a = b

section Preorder

variable {α : Type u} [Preorder α] {a b c : α}

theorem le_refl (a : α) : a ≤ a :=
  Preorder.le_refl a

-- `le_refl` with `a` implicit
theorem le_rfl : a ≤ a :=
  le_refl a

theorem le_trans : a ≤ b → b ≤ c → a ≤ c :=
  Preorder.le_trans a b c

theorem le_of_eq (hab : a = b) : a ≤ b := by
  subst hab
  exact le_refl a

-- (Mathlib: `Eq.le`, `Eq.ge`)
-- (Mathlib: `Order/Basic.lean`)
theorem Eq.le (hab : a = b) : a ≤ b :=
  le_of_eq hab

theorem Eq.ge (hab : a = b) : b ≤ a :=
  le_of_eq hab.symm

-- lets `calc` chain `≤` steps
instance : @Trans α α α LE.le LE.le LE.le :=
  Trans.mk le_trans

/-! ### The strict order `<` -/

theorem lt_iff_le_not_ge : a < b ↔ a ≤ b ∧ ¬b ≤ a :=
  Preorder.lt_iff_le_not_ge a b

theorem lt_of_le_not_ge (hab : a ≤ b) (hba : ¬b ≤ a) : a < b :=
  lt_iff_le_not_ge.mpr ⟨hab, hba⟩

theorem le_of_lt (hab : a < b) : a ≤ b :=
  And.left (lt_iff_le_not_ge.mp hab)

theorem not_le_of_gt (hab : a < b) : ¬b ≤ a :=
  And.right (lt_iff_le_not_ge.mp hab)

theorem not_lt_of_ge (hab : a ≤ b) : ¬b < a := λ hba => (lt_iff_le_not_ge.mp hba).right hab

theorem lt_irrefl (a : α) : ¬a < a := λ h =>
  have ⟨h, not_h⟩ := lt_iff_le_not_ge.mp h
  not_h h

theorem lt_of_lt_of_le (hab : a < b) (hbc : b ≤ c) : a < c := by
  have ⟨hab_le, not_hab_le⟩ := lt_iff_le_not_ge.mp hab
  apply lt_of_le_not_ge <| le_trans hab_le hbc
  intro hca
  exact not_hab_le <| Preorder.le_trans b c a hbc hca

theorem lt_of_le_of_lt (hab : a ≤ b) (hbc : b < c) : a < c := by
  have ⟨hbc_le, not_hbc_le⟩ := lt_iff_le_not_ge.mp hbc
  apply lt_of_le_not_ge <| le_trans hab hbc_le
  intro hca
  exact not_hbc_le <| le_trans hca hab

theorem lt_trans : a < b → b < c → a < c := λ hab hbc => lt_of_le_of_lt (le_of_lt hab) hbc

theorem ne_of_lt (h : a < b) : a ≠ b :=
  have ⟨_, hba_nle⟩ := lt_iff_le_not_ge.mp h
  λ hab => hba_nle <| le_of_eq hab.symm

theorem lt_asymm (h : a < b) : ¬b < a := λ h' => lt_irrefl a (lt_trans h h')

theorem le_of_lt_or_eq (h : a < b ∨ a = b) : a ≤ b :=
  sorry

theorem le_of_eq_or_lt (h : a = b ∨ a < b) : a ≤ b :=
  sorry

-- `<` and `≤` swap together: three ways of saying it
theorem lt_iff_gt_iff_le_iff_ge : (a < b ↔ b < a) ↔ (a ≤ b ↔ b ≤ a) :=
  sorry

theorem lt_iff_le_iff_gt_iff_ge : (a < b ↔ a ≤ b) ↔ (b < a ↔ b ≤ a) :=
  sorry

theorem lt_iff_ge_iff_gt_iff_le : (a < b ↔ b ≤ a) ↔ (b < a ↔ a ≤ b) :=
  sorry

-- `<` is decidable if `≤` is.
@[instance_reducible]
def decidableLTOfDecidableLE [DecidableLE α] : DecidableLT α :=
  sorry

end Preorder

/-! ### The covering relation

Mathlib: `WCovBy`, `CovBy` (the lemmas are in `Order/Cover`). `wcovBy_def` and `covBy_def` are
the interface (not in Mathlib, where the definitions unfold). -/

section Cover

variable {α : Type u}

def WCovBy [Preorder α] (a b : α) : Prop :=
  sorry

infixl:50 " ⩿ " => WCovBy

def CovBy [LT α] (a b : α) : Prop :=
  sorry

infixl:50 " ⋖ " => CovBy

theorem covBy_def [LT α] {a b : α} : a ⋖ b ↔ a < b ∧ ∀ ⦃c⦄, a < c → ¬c < b :=
  sorry

theorem wcovBy_def [Preorder α] {a b : α} : a ⩿ b ↔ a ≤ b ∧ ∀ ⦃c⦄, a < c → ¬c < b :=
  sorry

end Cover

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

theorem lt_of_le_of_ne : a ≤ b → a ≠ b → a < b :=
  sorry

theorem lt_of_ne_of_le : a ≠ b → a ≤ b → a < b :=
  sorry

-- splitting `≤` into `<` or `=` without choice, when `≤` is decidable
-- (the linter exempts the `Decidable` namespace, but only at the root: `My.Decidable` misses it)
set_option linter.extra.unusedDecidableInType false in
protected theorem Decidable.lt_or_eq_of_le [DecidableLE α] (hab : a ≤ b) : a < b ∨ a = b :=
  sorry

set_option linter.extra.unusedDecidableInType false in
protected theorem Decidable.le_iff_lt_or_eq [DecidableLE α] : a ≤ b ↔ a < b ∨ a = b :=
  sorry

theorem lt_or_eq_of_le : a ≤ b → a < b ∨ a = b :=
  sorry

theorem le_iff_lt_or_eq : a ≤ b ↔ a < b ∨ a = b :=
  sorry

-- Equality is decidable if `≤` is.
def decidableEqOfDecidableLE [DecidableLE α] : DecidableEq α :=
  sorry

end PartialOrder

end My
