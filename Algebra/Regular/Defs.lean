import Core.Logic.Function

/-! # Regular elements

Mathlib: `Mathlib/Algebra/Regular/Defs.lean`.

`c` is left regular when `c * ·` is injective: `c * a = c * b` implies `a = b`. Right regular is
the mirror image. These are the field types of the cancellation mixins (`IsLeftCancelMul`, …, in
`Algebra/Group/Semigroup.lean`): a magma is left cancellative when every element is left regular. -/

universe u

namespace My

variable {R : Type u} [Mul R]

/-- `c * ·` is injective. -/
def IsLeftRegular (c : R) : Prop :=
  Function.Injective (c * ·)

/-- `· * c` is injective. -/
def IsRightRegular (c : R) : Prop :=
  Function.Injective (· * c)

-- both: `c` cancels on either side
structure IsRegular (c : R) : Prop where
  left : IsLeftRegular c
  right : IsRightRegular c

theorem isRegular_iff {c : R} : IsRegular c ↔ IsLeftRegular c ∧ IsRightRegular c := by
  apply Iff.intro
  case mp => exact λ reg => And.intro reg.left reg.right
  case mpr => exact λ ⟨left, right⟩ => IsRegular.mk left right

end My
