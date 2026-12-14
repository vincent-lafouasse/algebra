import Core.Order.Defs.PartialOrder
import Core.Order.Defs.LinearOrder
import Core.Order.Basic
import Core.Order.Interval.Set.Defs
import Core.Order.BoundedOrder

/-! # The covering relation

Mathlib: `Mathlib/Order/Cover.lean`. `WCovBy`, `CovBy` and their interface are in
`Order/Defs/PartialOrder`.

`a ⋖ b` (`b` covers `a`): `a < b` with nothing strictly between. These are the edges of a Hasse
diagram. `a ⩿ b` (weak covering): `a ≤ b` with nothing strictly between, so `a ⩿ a`. -/

universe u

namespace My

open Set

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

theorem WCovBy.rfl : a ⩿ a :=
  sorry

protected theorem Eq.wcovBy (h : a = b) : a ⩿ b :=
  sorry

theorem wcovBy_of_le_of_le (h1 : a ≤ b) (h2 : b ≤ a) : a ⩿ b :=
  sorry

theorem WCovBy.wcovBy_iff_le (hab : a ⩿ b) : b ⩿ a ↔ b ≤ a :=
  sorry

theorem wcovBy_of_eq_or_eq (hab : a ≤ b) (h : ∀ c, a ≤ c → c ≤ b → c = a ∨ c = b) : a ⩿ b :=
  sorry

theorem not_wcovBy_iff (h : a ≤ b) : ¬a ⩿ b ↔ ∃ c, a < c ∧ c < b :=
  sorry

theorem WCovBy.Ioo_eq (h : a ⩿ b) : Ioo a b = ∅ :=
  sorry

theorem wcovBy_iff_Ioo_eq : a ⩿ b ↔ a ≤ b ∧ Ioo a b = ∅ :=
  sorry

theorem WCovBy.of_le_of_le (hac : a ⩿ c) (hab : a ≤ b) (hbc : b ≤ c) : b ⩿ c :=
  sorry

theorem covBy_irrefl : ¬a ⋖ a :=
  sorry

theorem not_covBy_iff_nonempty_Ioo (h : a < b) : ¬a ⋖ b ↔ (Ioo a b).Nonempty :=
  sorry

theorem CovBy.of_le_of_lt (hac : a ⋖ c) (hab : a ≤ b) (hbc : b < c) : b ⋖ c :=
  sorry

theorem CovBy.of_lt_of_le (hac : a ⋖ c) (hab : a < b) (hbc : b ≤ c) : a ⋖ b :=
  sorry

theorem not_covBy_of_lt_of_lt (h₁ : a < b) (h₂ : b < c) : ¬a ⋖ c :=
  sorry

theorem covBy_iff_wcovBy_and_not_le : a ⋖ b ↔ a ⩿ b ∧ ¬b ≤ a :=
  sorry

theorem wcovBy_iff_covBy_or_le_and_le : a ⩿ b ↔ a ⋖ b ∨ a ≤ b ∧ b ≤ a :=
  sorry

theorem CovBy.Ioo_eq (h : a ⋖ b) : Ioo a b = ∅ :=
  sorry

theorem covBy_iff_Ioo_eq : a ⋖ b ↔ a < b ∧ Ioo a b = ∅ :=
  sorry

theorem top_wcovBy_iff [OrderTop α] : ⊤ ⩿ a ↔ ⊤ ≤ a :=
  sorry

theorem not_covBy_of_denselyOrdered [DenselyOrdered α] : ¬a ⋖ b :=
  sorry

theorem denselyOrdered_iff_forall_not_covBy : DenselyOrdered α ↔ ∀ a b : α, ¬a ⋖ b :=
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

theorem wcovBy_iff_le_and_eq_or_eq : a ⩿ b ↔ a ≤ b ∧ ∀ c, a ≤ c → c ≤ b → c = a ∨ c = b :=
  sorry

theorem WCovBy.le_and_le_iff (h : a ⩿ b) : a ≤ c ∧ c ≤ b ↔ c = a ∨ c = b :=
  sorry

theorem covBy_of_eq_or_eq (hab : a < b) (h : ∀ c, a ≤ c → c ≤ b → c = a ∨ c = b) : a ⋖ b :=
  sorry

theorem covBy_iff_wcovBy_and_ne : a ⋖ b ↔ a ⩿ b ∧ a ≠ b :=
  sorry

theorem wcovBy_iff_eq_or_covBy : a ⩿ b ↔ a = b ∨ a ⋖ b :=
  sorry

end PartialOrder

section LinearOrder

variable [LinearOrder α] {a b c : α}

theorem WCovBy.le_of_lt (hab : a ⩿ b) (hcb : c < b) : c ≤ a :=
  sorry

theorem CovBy.le_of_lt (hab : a ⋖ b) : c < b → c ≤ a :=
  sorry

theorem CovBy.Ioi_eq (h : a ⋖ b) : Ioi a = Ici b :=
  sorry

theorem CovBy.Iio_eq (h : a ⋖ b) : Iio b = Iic a :=
  sorry

theorem CovBy.unique_left (ha : a ⋖ c) (hb : b ⋖ c) : a = b :=
  sorry

theorem CovBy.unique_right (hb : a ⋖ b) (hc : a ⋖ c) : b = c :=
  sorry

theorem CovBy.eq_of_between {x : α} (hab : a ⋖ b) (hbc : b ⋖ c) (hax : a < x) (hxc : x < c) :
    x = b :=
  sorry

end LinearOrder

end My
