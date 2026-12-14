import Core.Order.Max
import Core.Order.Bounds.Defs
import Core.Order.Interval.Set.Defs
import Core.Order.Defs.LinearOrder

/-! # Minimal and maximal elements satisfying a predicate

Mathlib: `Mathlib/Order/Minimal.lean`.

`Minimal P x`: `x` satisfies `P` and nothing strictly below it does. The definitions, with
`Minimal.prop` and `Minimal.le_of_le`, are in `Core/Order/Max.lean`.

Mathlib's `[LE α]` lemmas take `[Preorder α]` here, since `Minimal` is defined on preorders.
Mathlib states each lemma once and gets the dual from `@[to_dual]`; here both are spelled out.

Not here: `MinimalFor`, `OrderDual`, `Subtype` and `OrderEmbedding` lemmas, and the existence
lemmas (⇒ `WellFoundedLT`). -/

universe u

namespace My

open Set

section Preorder

variable {α : Type u} [Preorder α] {P Q : α → Prop} {x y : α}

theorem minimal_false : ¬Minimal (λ _ => False) x :=
  sorry

theorem maximal_false : ¬Maximal (λ _ => False) x :=
  sorry

theorem minimal_true : Minimal (λ _ => True) x ↔ IsMin x :=
  sorry

theorem maximal_true : Maximal (λ _ => True) x ↔ IsMax x :=
  sorry

theorem minimal_minimal : Minimal (Minimal P) x ↔ Minimal P x :=
  sorry

theorem maximal_maximal : Maximal (Maximal P) x ↔ Maximal P x :=
  sorry

theorem minimal_iff_isMin (hP : ∀ ⦃x y⦄, P y → x ≤ y → P x) : Minimal P x ↔ P x ∧ IsMin x :=
  sorry

theorem maximal_iff_isMax (hP : ∀ ⦃x y⦄, P y → y ≤ x → P x) : Maximal P x ↔ P x ∧ IsMax x :=
  sorry

-- Mathlib: `(hle : Q ≤ P)`, the order on predicates
theorem Minimal.mono (h : Minimal P x) (hle : ∀ ⦃y⦄, Q y → P y) (hQ : Q x) : Minimal Q x :=
  sorry

-- Mathlib: `(hle : Q ≤ P)`, the order on predicates
theorem Maximal.mono (h : Maximal P x) (hle : ∀ ⦃y⦄, Q y → P y) (hQ : Q x) : Maximal Q x :=
  sorry

theorem Minimal.and_right (h : Minimal P x) (hQ : Q x) : Minimal (λ x => P x ∧ Q x) x :=
  sorry

theorem Minimal.and_left (h : Minimal P x) (hQ : Q x) : Minimal (λ x => Q x ∧ P x) x :=
  sorry

theorem Maximal.and_right (h : Maximal P x) (hQ : Q x) : Maximal (λ x => P x ∧ Q x) x :=
  sorry

theorem Maximal.and_left (h : Maximal P x) (hQ : Q x) : Maximal (λ x => Q x ∧ P x) x :=
  sorry

theorem not_minimal_iff (hx : P x) : ¬Minimal P x ↔ ∃ y, P y ∧ y ≤ x ∧ ¬x ≤ y :=
  sorry

theorem not_maximal_iff (hx : P x) : ¬Maximal P x ↔ ∃ y, P y ∧ x ≤ y ∧ ¬y ≤ x :=
  sorry

theorem Minimal.or (h : Minimal (λ x => P x ∨ Q x) x) : Minimal P x ∨ Minimal Q x :=
  sorry

theorem Maximal.or (h : Maximal (λ x => P x ∨ Q x) x) : Maximal P x ∨ Maximal Q x :=
  sorry

theorem minimal_and_iff_right_of_imp (hPQ : ∀ ⦃x⦄, P x → Q x) :
    Minimal (λ x => P x ∧ Q x) x ↔ Minimal P x ∧ Q x :=
  sorry

theorem minimal_and_iff_left_of_imp (hPQ : ∀ ⦃x⦄, P x → Q x) :
    Minimal (λ x => Q x ∧ P x) x ↔ Q x ∧ Minimal P x :=
  sorry

theorem maximal_and_iff_right_of_imp (hPQ : ∀ ⦃x⦄, P x → Q x) :
    Maximal (λ x => P x ∧ Q x) x ↔ Maximal P x ∧ Q x :=
  sorry

theorem maximal_and_iff_left_of_imp (hPQ : ∀ ⦃x⦄, P x → Q x) :
    Maximal (λ x => Q x ∧ P x) x ↔ Q x ∧ Maximal P x :=
  sorry

/-! ### Through `<` -/

theorem minimal_iff_forall_lt : Minimal P x ↔ P x ∧ ∀ ⦃y⦄, y < x → ¬P y :=
  sorry

theorem maximal_iff_forall_gt : Maximal P x ↔ P x ∧ ∀ ⦃y⦄, x < y → ¬P y :=
  sorry

theorem Minimal.not_prop_of_lt (h : Minimal P x) (hlt : y < x) : ¬P y :=
  sorry

theorem Maximal.not_prop_of_gt (h : Maximal P x) (hlt : x < y) : ¬P y :=
  sorry

theorem Minimal.not_lt (h : Minimal P x) (hy : P y) : ¬y < x :=
  sorry

theorem Maximal.not_gt (h : Maximal P x) (hy : P y) : ¬x < y :=
  sorry

theorem minimal_le_iff : Minimal (· ≤ y) x ↔ x ≤ y ∧ IsMin x :=
  sorry

theorem maximal_ge_iff : Maximal (y ≤ ·) x ↔ y ≤ x ∧ IsMax x :=
  sorry

theorem minimal_lt_iff : Minimal (· < y) x ↔ x < y ∧ IsMin x :=
  sorry

theorem maximal_gt_iff : Maximal (y < ·) x ↔ y < x ∧ IsMax x :=
  sorry

theorem not_minimal_iff_exists_lt (hx : P x) : ¬Minimal P x ↔ ∃ y, y < x ∧ P y :=
  sorry

theorem not_maximal_iff_exists_gt (hx : P x) : ¬Maximal P x ↔ ∃ y, x < y ∧ P y :=
  sorry

/-! ### Least and greatest elements -/

theorem IsLeast.minimal {s : Set α} (h : IsLeast s x) : Minimal (· ∈ s) x :=
  sorry

theorem IsGreatest.maximal {s : Set α} (h : IsGreatest s x) : Maximal (· ∈ s) x :=
  sorry

end Preorder

section PartialOrder

variable {α : Type u} [PartialOrder α] {P Q : α → Prop} {a x y : α}

theorem Minimal.eq_of_ge (hx : Minimal P x) (hy : P y) (hge : y ≤ x) : x = y :=
  sorry

theorem Minimal.eq_of_le (hx : Minimal P x) (hy : P y) (hle : y ≤ x) : y = x :=
  sorry

theorem Maximal.eq_of_le (hx : Maximal P x) (hy : P y) (hle : x ≤ y) : x = y :=
  sorry

theorem Maximal.eq_of_ge (hx : Maximal P x) (hy : P y) (hge : x ≤ y) : y = x :=
  sorry

theorem minimal_iff : Minimal P x ↔ P x ∧ ∀ ⦃y⦄, P y → y ≤ x → x = y :=
  sorry

theorem maximal_iff : Maximal P x ↔ P x ∧ ∀ ⦃y⦄, P y → x ≤ y → x = y :=
  sorry

theorem minimal_mem_iff {s : Set α} :
    Minimal (· ∈ s) x ↔ x ∈ s ∧ ∀ ⦃y⦄, y ∈ s → y ≤ x → x = y :=
  sorry

theorem maximal_mem_iff {s : Set α} :
    Maximal (· ∈ s) x ↔ x ∈ s ∧ ∀ ⦃y⦄, y ∈ s → x ≤ y → x = y :=
  sorry

theorem minimal_iff_eq (hy : P y) (hP : ∀ ⦃x⦄, P x → y ≤ x) : Minimal P x ↔ x = y :=
  sorry

theorem maximal_iff_eq (hy : P y) (hP : ∀ ⦃x⦄, P x → x ≤ y) : Maximal P x ↔ x = y :=
  sorry

theorem minimal_ge_iff : Minimal (y ≤ ·) x ↔ x = y :=
  sorry

theorem maximal_le_iff : Maximal (· ≤ y) x ↔ x = y :=
  sorry

theorem minimal_iff_minimal_of_imp_of_forall (hPQ : ∀ ⦃x⦄, Q x → P x)
    (h : ∀ ⦃x⦄, P x → ∃ y, y ≤ x ∧ Q y) : Minimal P x ↔ Minimal Q x :=
  sorry

theorem maximal_iff_maximal_of_imp_of_forall (hPQ : ∀ ⦃x⦄, Q x → P x)
    (h : ∀ ⦃x⦄, P x → ∃ y, x ≤ y ∧ Q y) : Maximal P x ↔ Maximal Q x :=
  sorry

theorem IsLeast.minimal_iff {s : Set α} (h : IsLeast s a) : Minimal (· ∈ s) x ↔ x = a :=
  sorry

theorem IsGreatest.maximal_iff {s : Set α} (h : IsGreatest s a) : Maximal (· ∈ s) x ↔ x = a :=
  sorry

theorem minimal_mem_Icc {b : α} (hab : a ≤ b) : Minimal (· ∈ Icc a b) x ↔ x = a :=
  sorry

theorem maximal_mem_Icc {b : α} (hab : a ≤ b) : Maximal (· ∈ Icc a b) x ↔ x = b :=
  sorry

end PartialOrder

section LinearOrder

variable {α : Type u} [LinearOrder α] {P : α → Prop} {x y : α}

theorem Minimal.le (h : Minimal P x) (hy : P y) : x ≤ y :=
  sorry

theorem Maximal.le (h : Maximal P x) (hy : P y) : y ≤ x :=
  sorry

end LinearOrder

/-! ### Sets ordered by inclusion -/

section Subset

variable {α : Type u} {P : Set α → Prop} {s t : Set α}

theorem Minimal.eq_of_subset (h : Minimal P s) (ht : P t) (hts : t ⊆ s) : t = s :=
  sorry

theorem Maximal.eq_of_superset (h : Maximal P s) (ht : P t) (hst : s ⊆ t) : t = s :=
  sorry

theorem Minimal.eq_of_superset (h : Minimal P s) (ht : P t) (hts : t ⊆ s) : s = t :=
  sorry

theorem Maximal.eq_of_subset (h : Maximal P s) (ht : P t) (hst : s ⊆ t) : s = t :=
  sorry

theorem minimal_subset_iff : Minimal P s ↔ P s ∧ ∀ ⦃t⦄, P t → t ⊆ s → s = t :=
  sorry

theorem maximal_subset_iff : Maximal P s ↔ P s ∧ ∀ ⦃t⦄, P t → s ⊆ t → s = t :=
  sorry

theorem minimal_subset_iff' : Minimal P s ↔ P s ∧ ∀ ⦃t⦄, P t → t ⊆ s → s ⊆ t :=
  sorry

theorem maximal_subset_iff' : Maximal P s ↔ P s ∧ ∀ ⦃t⦄, P t → s ⊆ t → t ⊆ s :=
  sorry

end Subset

end My
