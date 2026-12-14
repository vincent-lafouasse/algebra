import Core.Order.Bounds.Defs
import Core.Order.Interval.Set.Defs
import Core.Order.BoundedOrder
import Core.Order.Max
import Core.Order.Basic

/-! # Upper and lower bounds: basic facts

Mathlib: `Mathlib/Order/Bounds/Basic.lean`.

How bounds, least/greatest elements and least upper/greatest lower bounds behave under
inclusion, unions and intersections, and on intervals, singletons, `∅` and `univ`.

Mathlib states each lemma once and gets the dual from `@[to_dual]`; here both are spelled out.

Not here: `IsLUB.union` and `BddAbove.union` (⇒ `IsDirectedOrder`), the `Prod` and `OrderDual`
lemmas, `{a, b}` (⇒ `Insert` on `Set`), and `sSup`/`iSup` facts (`OrderSupSet`). -/

universe u

namespace My

open Set

section Preorder

variable {α : Type u} [Preorder α] {s t u : Set α} {a b : α}

theorem mem_upperBounds_iff_subset_Iic : a ∈ upperBounds s ↔ s ⊆ Iic a :=
  sorry

theorem mem_lowerBounds_iff_subset_Ici : a ∈ lowerBounds s ↔ s ⊆ Ici a :=
  sorry

theorem not_bddAbove_iff' : ¬BddAbove s ↔ ∀ x, ∃ y ∈ s, ¬y ≤ x :=
  sorry

theorem not_bddBelow_iff' : ¬BddBelow s ↔ ∀ x, ∃ y ∈ s, ¬x ≤ y :=
  sorry

theorem isLUB_congr (h : upperBounds s = upperBounds t) : IsLUB s a ↔ IsLUB t a :=
  sorry

theorem isGLB_congr (h : lowerBounds s = lowerBounds t) : IsGLB s a ↔ IsGLB t a :=
  sorry

/-! ### Cofinal sets -/

theorem IsCofinalFor.of_subset (hst : s ⊆ t) : IsCofinalFor s t :=
  sorry

protected theorem IsCofinalFor.rfl : IsCofinalFor s s :=
  sorry

protected theorem IsCofinalFor.trans (hst : IsCofinalFor s t) (htu : IsCofinalFor t u) :
    IsCofinalFor s u :=
  sorry

protected theorem IsCofinalFor.mono_left (hst : s ⊆ t) (htu : IsCofinalFor t u) :
    IsCofinalFor s u :=
  sorry

protected theorem IsCofinalFor.mono_right (htu : t ⊆ u) (hst : IsCofinalFor s t) :
    IsCofinalFor s u :=
  sorry

theorem upperBounds_mono_of_isCofinalFor (hst : IsCofinalFor s t) :
    upperBounds t ⊆ upperBounds s :=
  sorry

/-! ### Monotonicity -/

theorem upperBounds_mono_set ⦃s t : Set α⦄ (hst : s ⊆ t) : upperBounds t ⊆ upperBounds s :=
  sorry

theorem lowerBounds_mono_set ⦃s t : Set α⦄ (hst : s ⊆ t) : lowerBounds t ⊆ lowerBounds s :=
  sorry

theorem upperBounds_mono_mem ⦃a b⦄ (hab : a ≤ b) : a ∈ upperBounds s → b ∈ upperBounds s :=
  sorry

theorem lowerBounds_mono_mem ⦃a b⦄ (hab : a ≤ b) : b ∈ lowerBounds s → a ∈ lowerBounds s :=
  sorry

theorem upperBounds_mono ⦃s t : Set α⦄ (hst : s ⊆ t) ⦃a b⦄ (hab : a ≤ b) :
    a ∈ upperBounds t → b ∈ upperBounds s :=
  sorry

theorem lowerBounds_mono ⦃s t : Set α⦄ (hst : s ⊆ t) ⦃a b⦄ (hab : a ≤ b) :
    b ∈ lowerBounds t → a ∈ lowerBounds s :=
  sorry

theorem BddAbove.mono ⦃s t : Set α⦄ (h : s ⊆ t) : BddAbove t → BddAbove s :=
  sorry

theorem BddBelow.mono ⦃s t : Set α⦄ (h : s ⊆ t) : BddBelow t → BddBelow s :=
  sorry

theorem IsLUB.of_subset_of_superset {s t p : Set α} (hs : IsLUB s a) (hp : IsLUB p a)
    (hst : s ⊆ t) (htp : t ⊆ p) : IsLUB t a :=
  sorry

theorem IsGLB.of_subset_of_superset {s t p : Set α} (hs : IsGLB s a) (hp : IsGLB p a)
    (hst : s ⊆ t) (htp : t ⊆ p) : IsGLB t a :=
  sorry

theorem IsLeast.mono (ha : IsLeast s a) (hb : IsLeast t b) (hst : s ⊆ t) : b ≤ a :=
  sorry

theorem IsGreatest.mono (ha : IsGreatest s a) (hb : IsGreatest t b) (hst : s ⊆ t) : a ≤ b :=
  sorry

theorem IsLUB.mono (ha : IsLUB s a) (hb : IsLUB t b) (hst : s ⊆ t) : a ≤ b :=
  sorry

theorem IsGLB.mono (ha : IsGLB s a) (hb : IsGLB t b) (hst : s ⊆ t) : b ≤ a :=
  sorry

/-! ### Conversions -/

theorem subset_lowerBounds_upperBounds (s : Set α) : s ⊆ lowerBounds (upperBounds s) :=
  sorry

theorem subset_upperBounds_lowerBounds (s : Set α) : s ⊆ upperBounds (lowerBounds s) :=
  sorry

theorem Set.Nonempty.bddAbove_lowerBounds (hs : s.Nonempty) : BddAbove (lowerBounds s) :=
  sorry

theorem Set.Nonempty.bddBelow_upperBounds (hs : s.Nonempty) : BddBelow (upperBounds s) :=
  sorry

theorem IsLeast.isGLB (h : IsLeast s a) : IsGLB s a :=
  sorry

theorem IsGreatest.isLUB (h : IsGreatest s a) : IsLUB s a :=
  sorry

theorem IsGLB.isLeast (h : IsGLB s a) (hmem : a ∈ s) : IsLeast s a :=
  sorry

theorem IsLUB.isGreatest (h : IsLUB s a) (hmem : a ∈ s) : IsGreatest s a :=
  sorry

theorem isLeast_iff_isGLB_and_mem : IsLeast s a ↔ IsGLB s a ∧ a ∈ s :=
  sorry

theorem isGreatest_iff_isLUB_and_mem : IsGreatest s a ↔ IsLUB s a ∧ a ∈ s :=
  sorry

theorem IsLUB.upperBounds_eq (h : IsLUB s a) : upperBounds s = Ici a :=
  sorry

theorem IsGLB.lowerBounds_eq (h : IsGLB s a) : lowerBounds s = Iic a :=
  sorry

theorem IsLeast.lowerBounds_eq (h : IsLeast s a) : lowerBounds s = Iic a :=
  sorry

theorem IsGreatest.upperBounds_eq (h : IsGreatest s a) : upperBounds s = Ici a :=
  sorry

theorem IsGreatest.lt_iff (h : IsGreatest s a) : a < b ↔ ∀ x ∈ s, x < b :=
  sorry

theorem IsLeast.lt_iff (h : IsLeast s a) : b < a ↔ ∀ x ∈ s, b < x :=
  sorry

theorem IsGreatest.le_iff (h : IsGreatest s a) : b ≤ a ↔ ∃ x ∈ s, b ≤ x :=
  sorry

theorem IsLeast.le_iff (h : IsLeast s a) : a ≤ b ↔ ∃ x ∈ s, x ≤ b :=
  sorry

theorem isLUB_le_iff (h : IsLUB s a) : a ≤ b ↔ b ∈ upperBounds s :=
  sorry

theorem le_isGLB_iff (h : IsGLB s a) : b ≤ a ↔ b ∈ lowerBounds s :=
  sorry

theorem isLUB_iff_le_iff : IsLUB s a ↔ ∀ b, a ≤ b ↔ b ∈ upperBounds s :=
  sorry

theorem isGLB_iff_le_iff : IsGLB s a ↔ ∀ b, b ≤ a ↔ b ∈ lowerBounds s :=
  sorry

theorem IsLUB.bddAbove (h : IsLUB s a) : BddAbove s :=
  sorry

theorem IsGLB.bddBelow (h : IsGLB s a) : BddBelow s :=
  sorry

theorem IsGreatest.bddAbove (h : IsGreatest s a) : BddAbove s :=
  sorry

theorem IsLeast.bddBelow (h : IsLeast s a) : BddBelow s :=
  sorry

theorem IsLeast.nonempty (h : IsLeast s a) : s.Nonempty :=
  sorry

theorem IsGreatest.nonempty (h : IsGreatest s a) : s.Nonempty :=
  sorry

/-! ### Unions and intersections -/

theorem upperBounds_union : upperBounds (s ∪ t) = upperBounds s ∩ upperBounds t :=
  sorry

theorem lowerBounds_union : lowerBounds (s ∪ t) = lowerBounds s ∩ lowerBounds t :=
  sorry

theorem union_upperBounds_subset_upperBounds_inter :
    upperBounds s ∪ upperBounds t ⊆ upperBounds (s ∩ t) :=
  sorry

theorem union_lowerBounds_subset_lowerBounds_inter :
    lowerBounds s ∪ lowerBounds t ⊆ lowerBounds (s ∩ t) :=
  sorry

theorem BddAbove.inter_of_left (h : BddAbove s) : BddAbove (s ∩ t) :=
  sorry

theorem BddAbove.inter_of_right (h : BddAbove t) : BddAbove (s ∩ t) :=
  sorry

theorem BddBelow.inter_of_left (h : BddBelow s) : BddBelow (s ∩ t) :=
  sorry

theorem BddBelow.inter_of_right (h : BddBelow t) : BddBelow (s ∩ t) :=
  sorry

/-! ### Intervals -/

theorem isLeast_Ici : IsLeast (Ici a) a :=
  sorry

theorem isGreatest_Iic : IsGreatest (Iic a) a :=
  sorry

theorem isLUB_Iic : IsLUB (Iic a) a :=
  sorry

theorem isGLB_Ici : IsGLB (Ici a) a :=
  sorry

theorem upperBounds_Iic : upperBounds (Iic a) = Ici a :=
  sorry

theorem lowerBounds_Ici : lowerBounds (Ici a) = Iic a :=
  sorry

theorem bddAbove_Iic : BddAbove (Iic a) :=
  sorry

theorem bddBelow_Ici : BddBelow (Ici a) :=
  sorry

theorem bddAbove_Iio : BddAbove (Iio a) :=
  sorry

theorem bddBelow_Ioi : BddBelow (Ioi a) :=
  sorry

theorem bddAbove_Icc : BddAbove (Icc a b) :=
  sorry

theorem bddBelow_Icc : BddBelow (Icc a b) :=
  sorry

theorem bddAbove_Ico : BddAbove (Ico a b) :=
  sorry

theorem bddBelow_Ico : BddBelow (Ico a b) :=
  sorry

theorem bddAbove_Ioc : BddAbove (Ioc a b) :=
  sorry

theorem bddBelow_Ioc : BddBelow (Ioc a b) :=
  sorry

theorem bddAbove_Ioo : BddAbove (Ioo a b) :=
  sorry

theorem bddBelow_Ioo : BddBelow (Ioo a b) :=
  sorry

theorem isGreatest_Icc (h : a ≤ b) : IsGreatest (Icc a b) b :=
  sorry

theorem isLeast_Icc (h : a ≤ b) : IsLeast (Icc a b) a :=
  sorry

theorem isLUB_Icc (h : a ≤ b) : IsLUB (Icc a b) b :=
  sorry

theorem isGLB_Icc (h : a ≤ b) : IsGLB (Icc a b) a :=
  sorry

theorem upperBounds_Icc (h : a ≤ b) : upperBounds (Icc a b) = Ici b :=
  sorry

theorem lowerBounds_Icc (h : a ≤ b) : lowerBounds (Icc a b) = Iic a :=
  sorry

theorem isGreatest_Ioc (h : a < b) : IsGreatest (Ioc a b) b :=
  sorry

theorem isLeast_Ico (h : a < b) : IsLeast (Ico a b) a :=
  sorry

theorem bddAbove_iff_subset_Iic : BddAbove s ↔ ∃ a, s ⊆ Iic a :=
  sorry

theorem bddBelow_iff_subset_Ici : BddBelow s ↔ ∃ a, s ⊆ Ici a :=
  sorry

/-! ### Singletons, `univ`, `∅` -/

theorem isGreatest_singleton : IsGreatest {a} a :=
  sorry

theorem isLeast_singleton : IsLeast {a} a :=
  sorry

theorem isLUB_singleton : IsLUB {a} a :=
  sorry

theorem isGLB_singleton : IsGLB {a} a :=
  sorry

theorem bddAbove_singleton : BddAbove ({a} : Set α) :=
  sorry

theorem bddBelow_singleton : BddBelow ({a} : Set α) :=
  sorry

theorem upperBounds_singleton : upperBounds {a} = Ici a :=
  sorry

theorem lowerBounds_singleton : lowerBounds {a} = Iic a :=
  sorry

theorem mem_upperBounds_univ : a ∈ upperBounds univ ↔ IsTop a :=
  sorry

theorem mem_lowerBounds_univ : a ∈ lowerBounds univ ↔ IsBot a :=
  sorry

theorem isGreatest_univ_iff : IsGreatest univ a ↔ IsTop a :=
  sorry

theorem isLeast_univ_iff : IsLeast univ a ↔ IsBot a :=
  sorry

theorem not_bddAbove_univ [NoTopOrder α] : ¬BddAbove (univ : Set α) :=
  sorry

theorem not_bddBelow_univ [NoBotOrder α] : ¬BddBelow (univ : Set α) :=
  sorry

theorem upperBounds_empty : upperBounds (∅ : Set α) = univ :=
  sorry

theorem lowerBounds_empty : lowerBounds (∅ : Set α) = univ :=
  sorry

theorem bddAbove_empty [Nonempty α] : BddAbove (∅ : Set α) :=
  sorry

theorem bddBelow_empty [Nonempty α] : BddBelow (∅ : Set α) :=
  sorry

theorem isGLB_empty_iff : IsGLB ∅ a ↔ IsTop a :=
  sorry

theorem isLUB_empty_iff : IsLUB ∅ a ↔ IsBot a :=
  sorry

theorem IsLUB.nonempty [NoBotOrder α] (hs : IsLUB s a) : s.Nonempty :=
  sorry

theorem IsGLB.nonempty [NoTopOrder α] (hs : IsGLB s a) : s.Nonempty :=
  sorry

theorem nonempty_of_not_bddAbove [Nonempty α] (h : ¬BddAbove s) : s.Nonempty :=
  sorry

theorem nonempty_of_not_bddBelow [Nonempty α] (h : ¬BddBelow s) : s.Nonempty :=
  sorry

/-! ### Comparing lower and upper bounds -/

theorem lowerBounds_le_upperBounds (ha : a ∈ lowerBounds s) (hb : b ∈ upperBounds s) :
    s.Nonempty → a ≤ b :=
  sorry

theorem isGLB_le_isLUB (ha : IsGLB s a) (hb : IsLUB s b) (hs : s.Nonempty) : a ≤ b :=
  sorry

theorem isLUB_lt_iff (ha : IsLUB s a) : a < b ↔ ∃ c ∈ upperBounds s, c < b :=
  sorry

theorem lt_isGLB_iff (ha : IsGLB s a) : b < a ↔ ∃ c ∈ lowerBounds s, b < c :=
  sorry

theorem le_of_isLUB_le_isGLB {x y : α} (ha : IsGLB s a) (hb : IsLUB s b) (hab : b ≤ a)
    (hx : x ∈ s) (hy : y ∈ s) : x ≤ y :=
  sorry

end Preorder

section OrderTop

variable {α : Type u} [PartialOrder α] {s : Set α}

theorem top_mem_upperBounds [OrderTop α] (s : Set α) : ⊤ ∈ upperBounds s :=
  sorry

theorem bot_mem_lowerBounds [OrderBot α] (s : Set α) : ⊥ ∈ lowerBounds s :=
  sorry

theorem isLeast_bot_iff [OrderBot α] : IsLeast s ⊥ ↔ ⊥ ∈ s :=
  sorry

theorem isGreatest_top_iff [OrderTop α] : IsGreatest s ⊤ ↔ ⊤ ∈ s :=
  sorry

theorem isGreatest_univ [OrderTop α] : IsGreatest (univ : Set α) ⊤ :=
  sorry

theorem isLeast_univ [OrderBot α] : IsLeast (univ : Set α) ⊥ :=
  sorry

protected theorem OrderTop.bddAbove [OrderTop α] (s : Set α) : BddAbove s :=
  sorry

protected theorem OrderBot.bddBelow [OrderBot α] (s : Set α) : BddBelow s :=
  sorry

end OrderTop

section PartialOrder

variable {α : Type u} [PartialOrder α] {s : Set α} {a b : α}

theorem IsLeast.unique (Ha : IsLeast s a) (Hb : IsLeast s b) : a = b :=
  sorry

theorem IsGreatest.unique (Ha : IsGreatest s a) (Hb : IsGreatest s b) : a = b :=
  sorry

theorem IsLeast.isLeast_iff_eq (Ha : IsLeast s a) : IsLeast s b ↔ a = b :=
  sorry

theorem IsGreatest.isGreatest_iff_eq (Ha : IsGreatest s a) : IsGreatest s b ↔ a = b :=
  sorry

theorem IsLUB.unique (Ha : IsLUB s a) (Hb : IsLUB s b) : a = b :=
  sorry

theorem IsGLB.unique (Ha : IsGLB s a) (Hb : IsGLB s b) : a = b :=
  sorry

end PartialOrder

section SemilatticeSup

variable {γ : Type u} [SemilatticeSup γ] {s : Set γ}

theorem bddAbove_iff_exists_ge (x₀ : γ) : BddAbove s ↔ ∃ x, x₀ ≤ x ∧ ∀ y ∈ s, y ≤ x :=
  sorry

theorem BddAbove.exists_ge (hs : BddAbove s) (x₀ : γ) : ∃ x, x₀ ≤ x ∧ ∀ y ∈ s, y ≤ x :=
  sorry

end SemilatticeSup

section SemilatticeInf

variable {γ : Type u} [SemilatticeInf γ] {s : Set γ}

theorem bddBelow_iff_exists_le (x₀ : γ) : BddBelow s ↔ ∃ x, x ≤ x₀ ∧ ∀ y ∈ s, x ≤ y :=
  sorry

theorem BddBelow.exists_le (hs : BddBelow s) (x₀ : γ) : ∃ x, x ≤ x₀ ∧ ∀ y ∈ s, x ≤ y :=
  sorry

end SemilatticeInf

section LinearOrder

variable {α : Type u} [LinearOrder α] {s : Set α} {a b : α}

theorem not_bddAbove_iff : ¬BddAbove s ↔ ∀ x, ∃ y ∈ s, x < y :=
  sorry

theorem not_bddBelow_iff : ¬BddBelow s ↔ ∀ x, ∃ y ∈ s, y < x :=
  sorry

theorem lt_isLUB_iff (h : IsLUB s a) : b < a ↔ ∃ c ∈ s, b < c :=
  sorry

theorem isGLB_lt_iff (h : IsGLB s a) : a < b ↔ ∃ c ∈ s, c < b :=
  sorry

theorem IsLUB.exists_between (h : IsLUB s a) (hb : b < a) : ∃ c ∈ s, b < c ∧ c ≤ a :=
  sorry

theorem IsGLB.exists_between (h : IsGLB s a) (hb : a < b) : ∃ c ∈ s, a ≤ c ∧ c < b :=
  sorry

theorem IsLUB.inter_Ici_of_mem (ha : IsLUB s a) (hb : b ∈ s) : IsLUB (s ∩ Ici b) a :=
  sorry

theorem IsGLB.inter_Iic_of_mem (ha : IsGLB s a) (hb : b ∈ s) : IsGLB (s ∩ Iic b) a :=
  sorry

end LinearOrder

end My
