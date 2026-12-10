import Core.Order.Cover
import Core.Order.Max
import Core.Order.Monotone.Defs

/-! # Graded orders

Mathlib: `Mathlib/Order/Grade.lean`.

An `𝕆`-graded order: a strictly monotone `grade : α → 𝕆` that sends covering pairs to covering
pairs, so every step up the Hasse diagram raises the grade by one step of `𝕆` (usually `ℕ`). The
subsets of a finite set, graded by cardinality, are the standard example. -/

universe u v

namespace My

class GradeOrder (𝕆 : Type u) (α : Type v) [Preorder 𝕆] [Preorder α] where
  protected grade : α → 𝕆
  grade_strictMono : StrictMono grade
  covBy_grade ⦃a b : α⦄ : a ⋖ b → grade a ⋖ grade b

class GradeMinOrder (𝕆 : Type u) (α : Type v) [Preorder 𝕆] [Preorder α]
    extends GradeOrder 𝕆 α where
  isMin_grade ⦃a : α⦄ : IsMin a → IsMin (grade a)

class GradeMaxOrder (𝕆 : Type u) (α : Type v) [Preorder 𝕆] [Preorder α]
    extends GradeOrder 𝕆 α where
  isMax_grade ⦃a : α⦄ : IsMax a → IsMax (grade a)

variable (𝕆 : Type u) {α : Type v} [Preorder 𝕆] [Preorder α] [GradeOrder 𝕆 α] {a b : α}

def grade : α → 𝕆 :=
  sorry

protected theorem CovBy.grade (h : a ⋖ b) : grade 𝕆 a ⋖ grade 𝕆 b :=
  sorry

theorem grade_strictMono : StrictMono (grade 𝕆 : α → 𝕆) :=
  sorry

theorem covBy_iff_lt_covBy_grade : a ⋖ b ↔ a < b ∧ grade 𝕆 a ⋖ grade 𝕆 b :=
  sorry

end My
