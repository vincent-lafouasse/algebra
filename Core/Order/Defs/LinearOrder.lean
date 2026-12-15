import Core.Order.Defs.PartialOrder

/-! # Linear orders

Mathlib: `Mathlib/Order/Defs/LinearOrder.lean`.

A partial order in which any two elements are comparable. As in Mathlib, `≤` is decidable, and
`min`, `max` and `compare` are fields characterised by `min_def`, `max_def` and
`compare_eq_compareOfLessAndEq`. Mathlib gives these fields defaults; here they have none.

Not here: `maxDefault`, `minDefault`, `compare_iff`, `cmp` lemmas, `LinOrd`. -/

universe u

namespace My

class LinearOrder (α : Type u) extends PartialOrder α, Min α, Max α, Ord α where
  protected le_total (a b : α) : a ≤ b ∨ b ≤ a
  toDecidableLE : DecidableLE α
  toDecidableEq : DecidableEq α
  toDecidableLT : DecidableLT α
  protected min_def : ∀ a b, min a b = if a ≤ b then a else b
  protected max_def : ∀ a b, max a b = if a ≤ b then b else a
  compare_eq_compareOfLessAndEq : ∀ a b, compare a b = compareOfLessAndEq a b

attribute [instance_reducible, instance 900] LinearOrder.toDecidableLT

attribute [instance_reducible, instance 900] LinearOrder.toDecidableLE

attribute [instance_reducible, instance 900] LinearOrder.toDecidableEq

variable {α : Type u} [LinearOrder α] {a b : α}

theorem le_total (a b : α) : a ≤ b ∨ b ≤ a :=
  sorry

theorem lt_or_ge (a b : α) : a < b ∨ b ≤ a :=
  sorry

theorem le_or_gt (a b : α) : a ≤ b ∨ b < a :=
  sorry

theorem lt_trichotomy (a b : α) : a < b ∨ a = b ∨ b < a :=
  sorry

theorem not_le : ¬a ≤ b ↔ b < a :=
  sorry

theorem not_lt : ¬a < b ↔ b ≤ a :=
  sorry

variable {c : α}

theorem le_of_not_ge : ¬a ≤ b → b ≤ a :=
  sorry

theorem lt_of_not_ge (h : ¬b ≤ a) : a < b :=
  sorry

theorem le_of_not_gt (h : ¬b < a) : a ≤ b :=
  sorry

theorem lt_or_gt_of_ne (h : a ≠ b) : a < b ∨ b < a :=
  sorry

theorem ne_iff_lt_or_gt : a ≠ b ↔ a < b ∨ b < a :=
  sorry

theorem lt_iff_not_ge : a < b ↔ ¬b ≤ a :=
  sorry

theorem eq_or_gt_of_not_lt (h : ¬a < b) : a = b ∨ b < a :=
  sorry

theorem le_imp_le_of_lt_imp_lt {β : Type u} [Preorder β] {a' b' : β} {c' d' : α}
    (H : d' < c' → b' < a') (h : a' ≤ b') : c' ≤ d' :=
  sorry

/-! ### `min` and `max` -/

theorem min_def (a b : α) : min a b = if a ≤ b then a else b :=
  sorry

theorem max_def (a b : α) : max a b = if a ≤ b then b else a :=
  sorry

theorem min_ind {motive : α → Prop} (ha : a ≤ b → motive a) (hb : b ≤ a → motive b) :
    motive (min a b) :=
  sorry

theorem max_ind {motive : α → Prop} (ha : b ≤ a → motive a) (hb : a ≤ b → motive b) :
    motive (max a b) :=
  sorry

theorem max_le_iff : max a b ≤ c ↔ a ≤ c ∧ b ≤ c :=
  sorry

theorem le_min_iff : c ≤ min a b ↔ c ≤ a ∧ c ≤ b :=
  sorry

theorem min_le_iff : min a b ≤ c ↔ a ≤ c ∨ b ≤ c :=
  sorry

theorem le_max_iff : c ≤ max a b ↔ c ≤ a ∨ c ≤ b :=
  sorry

theorem max_lt_iff : max a b < c ↔ a < c ∧ b < c :=
  sorry

theorem lt_min_iff : c < min a b ↔ c < a ∧ c < b :=
  sorry

theorem min_lt_iff : min a b < c ↔ a < c ∨ b < c :=
  sorry

theorem lt_max_iff : c < max a b ↔ c < a ∨ c < b :=
  sorry

theorem min_le_left (a b : α) : min a b ≤ a :=
  sorry

theorem le_max_left (a b : α) : a ≤ max a b :=
  sorry

theorem min_le_right (a b : α) : min a b ≤ b :=
  sorry

theorem le_max_right (a b : α) : b ≤ max a b :=
  sorry

theorem le_min (h₁ : c ≤ a) (h₂ : c ≤ b) : c ≤ min a b :=
  sorry

theorem max_le (h₁ : a ≤ c) (h₂ : b ≤ c) : max a b ≤ c :=
  sorry

theorem eq_min (h₁ : c ≤ a) (h₂ : c ≤ b) (h₃ : ∀ {d}, d ≤ a → d ≤ b → d ≤ c) : c = min a b :=
  sorry

theorem eq_max (h₁ : a ≤ c) (h₂ : b ≤ c) (h₃ : ∀ {d}, a ≤ d → b ≤ d → c ≤ d) : c = max a b :=
  sorry

theorem min_comm (a b : α) : min a b = min b a :=
  sorry

theorem max_comm (a b : α) : max a b = max b a :=
  sorry

theorem min_def' (a b : α) : min a b = if b ≤ a then b else a :=
  sorry

theorem max_def' (a b : α) : max a b = if b ≤ a then a else b :=
  sorry

theorem min_assoc (a b c : α) : min (min a b) c = min a (min b c) :=
  sorry

theorem max_assoc (a b c : α) : max (max a b) c = max a (max b c) :=
  sorry

theorem min_left_comm (a b c : α) : min a (min b c) = min b (min a c) :=
  sorry

-- (Mathlib: `Order/MinMax.lean`)
theorem max_left_comm (a b c : α) : max a (max b c) = max b (max a c) :=
  sorry

theorem min_self (a : α) : min a a = a :=
  sorry

theorem max_self (a : α) : max a a = a :=
  sorry

theorem min_eq_left (h : a ≤ b) : min a b = a :=
  sorry

theorem max_eq_left (h : b ≤ a) : max a b = a :=
  sorry

theorem min_eq_right (h : b ≤ a) : min a b = b :=
  sorry

theorem max_eq_right (h : a ≤ b) : max a b = b :=
  sorry

theorem min_eq_left_of_lt (h : a < b) : min a b = a :=
  sorry

theorem max_eq_left_of_lt (h : b < a) : max a b = a :=
  sorry

theorem min_eq_right_of_lt (h : b < a) : min a b = b :=
  sorry

theorem max_eq_right_of_lt (h : a < b) : max a b = b :=
  sorry

theorem lt_min (h₁ : a < b) (h₂ : a < c) : a < min b c :=
  sorry

theorem max_lt (h₁ : a < c) (h₂ : b < c) : max a b < c :=
  sorry

/-! ### `compare` -/

theorem compare_lt_iff_lt : compare a b = .lt ↔ a < b :=
  sorry

theorem compare_eq_iff_eq : compare a b = .eq ↔ a = b :=
  sorry

theorem compare_gt_iff_gt : compare a b = .gt ↔ b < a :=
  sorry

end My
