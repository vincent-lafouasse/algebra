import Core.Order.BooleanAlgebra.Defs
import Core.Basic.Nontrivial.Defs

/-! # Boolean algebras: difference and complement

Mathlib: `Mathlib/Order/BooleanAlgebra/Basic.lean`.

How `\` interacts with `⊓`, `⊔` and `Disjoint`, and how the complement turns order and
equations around. The `\` lemmas are for a `GeneralizedBooleanAlgebra` (no `⊤`), whose `⊥` is
the least element (`GeneralizedBooleanAlgebra.toOrderBot`); the complement lemmas need a
`BooleanAlgebra`.

Not here: `⇨`/`￢` (Heyting algebras), the `Prod`, `Pi`, `OrderDual` instances, and the
transfer along injective maps and equivalences. -/

universe u

namespace My

variable {α : Type u} {x y z : α}

/-! ### Difference -/

section GeneralizedBooleanAlgebra

variable [GeneralizedBooleanAlgebra α]

theorem sup_inf_sdiff (x y : α) : x ⊓ y ⊔ x \ y = x :=
  sorry

theorem sup_sdiff_inf (x y : α) : x \ y ⊔ x ⊓ y = x :=
  sorry

theorem inf_sdiff_inf (x y : α) : x \ y ⊓ (x ⊓ y) = ⊥ :=
  sorry

-- `⊥` is the algebra's own
instance (priority := 100) GeneralizedBooleanAlgebra.toOrderBot : OrderBot α where
  toBot := GeneralizedBooleanAlgebra.toBot
  bot_le := sorry

theorem disjoint_inf_sdiff : Disjoint (x ⊓ y) (x \ y) :=
  sorry

theorem sdiff_unique (s : x ⊓ y ⊔ z = x) (i : x ⊓ y ⊓ z = ⊥) : x \ y = z :=
  sorry

theorem disjoint_sdiff_self_left : Disjoint (y \ x) x :=
  sorry

theorem disjoint_sdiff_self_right : Disjoint x (y \ x) :=
  sorry

theorem le_sdiff : x ≤ y \ z ↔ x ≤ y ∧ Disjoint x z :=
  sorry

theorem sdiff_eq_left : x \ y = x ↔ Disjoint x y :=
  sorry

theorem sdiff_eq_self_iff_disjoint : x \ y = x ↔ Disjoint y x :=
  sorry

theorem Disjoint.sdiff_eq_of_sup_eq (hi : Disjoint x z) (hs : x ⊔ z = y) : y \ x = z :=
  sorry

theorem disjoint_sdiff_iff_le (hz : z ≤ y) (hx : x ≤ y) : Disjoint z (y \ x) ↔ z ≤ x :=
  sorry

theorem le_iff_disjoint_sdiff (hz : z ≤ y) (hx : x ≤ y) : z ≤ x ↔ Disjoint z (y \ x) :=
  sorry

theorem inf_sdiff_eq_bot_iff (hz : z ≤ y) (hx : x ≤ y) : z ⊓ y \ x = ⊥ ↔ z ≤ x :=
  sorry

theorem sdiff_lt (hx : y ≤ x) (hy : y ≠ ⊥) : x \ y < x :=
  sorry

theorem sdiff_le_sdiff_iff_le (hx : x ≤ z) (hy : y ≤ z) : z \ x ≤ z \ y ↔ y ≤ x :=
  sorry

theorem sdiff_sup : y \ (x ⊔ z) = y \ x ⊓ y \ z :=
  sorry

theorem sdiff_sdiff_right : x \ (y \ z) = x \ y ⊔ x ⊓ y ⊓ z :=
  sorry

theorem sdiff_sdiff_right_self : x \ (x \ y) = x ⊓ y :=
  sorry

theorem sdiff_sdiff_eq_self (h : y ≤ x) : x \ (x \ y) = y :=
  sorry

theorem inf_sdiff : (x ⊓ y) \ z = x \ z ⊓ y \ z :=
  sorry

theorem inf_sdiff_assoc (x y z : α) : (x ⊓ y) \ z = x ⊓ y \ z :=
  sorry

end GeneralizedBooleanAlgebra

section BooleanAlgebra

variable [BooleanAlgebra α]

/-! ### Complement -/

theorem top_sdiff : ⊤ \ x = xᶜ :=
  sorry

theorem sdiff_compl : x \ yᶜ = x ⊓ y :=
  sorry

theorem compl_sdiff_compl : xᶜ \ yᶜ = y \ x :=
  sorry

theorem sup_inf_inf_compl : x ⊓ y ⊔ x ⊓ yᶜ = x :=
  sorry

theorem eq_compl_iff_isCompl : x = yᶜ ↔ IsCompl x y :=
  sorry

theorem compl_eq_iff_isCompl : xᶜ = y ↔ IsCompl x y :=
  sorry

theorem compl_eq_comm : xᶜ = y ↔ yᶜ = x :=
  sorry

theorem eq_compl_comm : x = yᶜ ↔ y = xᶜ :=
  sorry

theorem IsCompl.compl_eq_iff (h : IsCompl x y) : zᶜ = y ↔ z = x :=
  sorry

theorem compl_bijective : Function.Bijective (compl : α → α) :=
  sorry

theorem compl_surjective : Function.Surjective (compl : α → α) :=
  sorry

theorem compl_eq_top : xᶜ = ⊤ ↔ x = ⊥ :=
  sorry

theorem compl_eq_bot : xᶜ = ⊥ ↔ x = ⊤ :=
  sorry

theorem compl_lt_compl_iff_lt : yᶜ < xᶜ ↔ x < y :=
  sorry

theorem compl_le_of_compl_le (h : yᶜ ≤ x) : xᶜ ≤ y :=
  sorry

theorem compl_le_self : xᶜ ≤ x ↔ x = ⊤ :=
  sorry

theorem compl_lt_self [Nontrivial α] : xᶜ < x ↔ x = ⊤ :=
  sorry

theorem disjoint_compl_left_iff : Disjoint xᶜ y ↔ y ≤ x :=
  sorry

theorem disjoint_compl_right_iff : Disjoint x yᶜ ↔ x ≤ y :=
  sorry

end BooleanAlgebra

end My
