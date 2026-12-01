import Algebra.Group.Semigroup

/-! # Unital magmas and monoids

Mathlib: `Mathlib/Algebra/Group/Monoid.lean`.

- `MulOneClass`: a *unital magma*, a `1` on both sides and no associativity. Mathlib puts a
  bare `MulOne` (the two operations, no laws) in between: not here.
- `Monoid`: a semigroup that is a unital magma. Mathlib's also carries `npow` (see "`npow`,
  `zpow`, `div` as fields" in `ROADMAP.md`): not here, `^` is `npowRec` (`Group/Pow.lean`).
- `CommMonoid`, and the cancellative monoids `LeftCancelMonoid`, `RightCancelMonoid`,
  `CancelMonoid`, `CancelCommMonoid`.

The identity of a unital magma is unique (`e = e * e' = e'`), with no associativity: that is
why a `1` can be a field and not an `∃`. Inverses are another matter: unique only with
associativity (`left_inv_eq_right_inv`, below), and they fail to be in a
`Loop` (`Algebra/Group/Quasigroup.lean`).

A finite cancellative monoid is a group (`RightCancelMonoid.groupOfFinite`, in
`Algebra/Group/Defs.lean` since it needs `Group`). -/

universe u

namespace My

/-! ### Unital magmas -/

class MulOneClass (M : Type u) extends One M, Mul M where
  protected one_mul : ∀ a : M, 1 * a = a
  protected mul_one : ∀ a : M, a * 1 = a

section MulOneClass

variable {M : Type u} [MulOneClass M]

theorem one_mul (a : M) : 1 * a = a :=
  MulOneClass.one_mul a

theorem mul_one (a : M) : a * 1 = a :=
  MulOneClass.mul_one a

end MulOneClass

/-! ### Monoids -/

class Monoid (M : Type u) extends Semigroup M, MulOneClass M

class CommMonoid (M : Type u) extends Monoid M, CommSemigroup M

-- a left inverse and a right inverse of the same element agree: needs associativity
theorem left_inv_eq_right_inv {M : Type u} [Monoid M] {a b c : M} (hba : b * a = 1)
    (hac : a * c = 1) : b = c :=
  calc
    b
    _ = b * 1 := by rw [mul_one]
    _ = b * (a * c) := by rw [hac]
    _ = (b * a) * c := by rw [← mul_assoc]
    _ = 1 * c := by rw [hba]
    _ = c := by rw [one_mul]

/-! ### Cancellative monoids -/

class LeftCancelMonoid (M : Type u) extends Monoid M, LeftCancelSemigroup M

class RightCancelMonoid (M : Type u) extends Monoid M, RightCancelSemigroup M

class CancelMonoid (M : Type u) extends LeftCancelMonoid M, RightCancelMonoid M

-- (Mathlib: commutative, so one side is enough)
class CancelCommMonoid (M : Type u) extends CommMonoid M, LeftCancelMonoid M

-- only right cancellation to prove: the rest is the `CancelCommMonoid`'s own
instance (priority := 100) CancelCommMonoid.toCancelMonoid (M : Type u) [CancelCommMonoid M] :
    CancelMonoid M
    where
  mul_right_cancel :=
    let right := CommMagma.IsLeftCancelMul.toIsRightCancelMul M
    right.mul_right_cancel

instance (priority := 100) CancelMonoid.toIsCancelMul (M : Type u) [CancelMonoid M] :
    IsCancelMul M :=
  IsCancelMul.mk -- everything with implicit instances

end My
