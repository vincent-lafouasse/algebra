import Core.Order.Defs.PartialOrder

/-! # The covering relation

Mathlib: `Mathlib/Order/Cover.lean`. `WCovBy`, `CovBy` and their interface are in
`Order/Defs/PartialOrder`.

`a ⋖ b` (`b` covers `a`): `a < b` with nothing strictly between. These are the edges of a Hasse
diagram. `a ⩿ b` (weak covering): `a ≤ b` with nothing strictly between, so `a ⩿ a`. -/

universe u

namespace My

variable {α : Type u}

section Preorder

variable [Preorder α] {a b c : α}

theorem WCovBy.le (h : a ⩿ b) : a ≤ b :=
  sorry

theorem WCovBy.refl (a : α) : a ⩿ a :=
  sorry

theorem CovBy.lt (h : a ⋖ b) : a < b :=
  sorry

theorem CovBy.le (h : a ⋖ b) : a ≤ b :=
  sorry

protected theorem CovBy.ne (h : a ⋖ b) : a ≠ b :=
  sorry

protected theorem CovBy.wcovBy (h : a ⋖ b) : a ⩿ b :=
  sorry

theorem WCovBy.covBy_of_not_le (h : a ⩿ b) (h2 : ¬b ≤ a) : a ⋖ b :=
  sorry

theorem WCovBy.covBy_of_lt (h : a ⩿ b) (h2 : a < b) : a ⋖ b :=
  sorry

theorem not_covBy_iff (h : a < b) : ¬a ⋖ b ↔ ∃ c, a < c ∧ c < b :=
  sorry

theorem covBy_iff_wcovBy_and_lt : a ⋖ b ↔ a ⩿ b ∧ a < b :=
  sorry

end Preorder

section PartialOrder

variable [PartialOrder α] {a b c : α}

theorem WCovBy.eq_or_eq (h : a ⩿ b) (h2 : a ≤ c) (h3 : c ≤ b) : c = a ∨ c = b :=
  sorry

theorem WCovBy.covBy_of_ne (h : a ⩿ b) (h2 : a ≠ b) : a ⋖ b :=
  sorry

theorem wcovBy_iff_covBy_or_eq : a ⩿ b ↔ a ⋖ b ∨ a = b :=
  sorry

theorem CovBy.eq_or_eq (h : a ⋖ b) (h2 : a ≤ c) (h3 : c ≤ b) : c = a ∨ c = b :=
  sorry

theorem covBy_iff_lt_and_eq_or_eq : a ⋖ b ↔ a < b ∧ ∀ c, a ≤ c → c ≤ b → c = a ∨ c = b :=
  sorry

end PartialOrder

end My
