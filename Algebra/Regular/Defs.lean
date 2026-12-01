import Base.Logic.Function

/-! # Regular elements

Mathlib: `Mathlib/Algebra/Regular/Defs.lean`.

`c` is left regular when `c * ·` is injective: `c * a = c * b` lets you cancel `c`. Right regular is
the mirror image. These are the field types of the cancellation mixins (`IsLeftCancelMul`, …, in
`Algebra/Group/Semigroup.lean`): a magma is left cancellative when every element is left regular.

Mathlib also has `IsRegular c` (both sides, a structure): not here yet. -/

universe u

namespace My

variable {R : Type u} [Mul R]

/-- `c * ·` is injective. -/
def IsLeftRegular (c : R) : Prop :=
  Function.Injective (c * ·)

/-- `· * c` is injective. -/
def IsRightRegular (c : R) : Prop :=
  Function.Injective (· * c)

end My
