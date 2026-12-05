import Algebra.Regular.Defs

/-! # Magmas, semigroups, cancellation

Mathlib: `Mathlib/Algebra/Group/Semigroup.lean`.

The bottom of the hierarchy. A *magma* is a type with a multiplication and nothing else: core's
`Mul` class, with no class of its own (as in Mathlib). On top of it, one axiom at a time:
- `Semigroup`: `*` is associative;
- `CommMagma`: `*` is commutative; `CommSemigroup`: both;
- the cancellation mixins `IsLeftCancelMul`, `IsRightCancelMul`, `IsCancelMul` (`Prop`-valued,
  over a bare `[Mul G]`), and `LeftCancelSemigroup`, `RightCancelSemigroup`.

Identities come one floor up (`MulOneClass`, `Monoid`: `Algebra/Group/Monoid.lean`), and
divisions on a separate branch (`Quasigroup`, `Loop`: `Algebra/Group/Quasigroup.lean`).

Not here yet, though Mathlib has them in this file: the general cancellation lemmas
(`mul_left_cancel`, `mul_right_inj`, `mul_right_injective`, … over `[IsLeftCancelMul G]`). Their
group versions are in `Algebra/Group/Basic.lean` under the same names; lowering them here means
moving each one down and proving it from the mixin, with groups getting it through
`Group.toCancelMonoid` (`Algebra/Group/Defs.lean`). -/

universe u

namespace My

/-! ### Cancellation mixins -/

class IsLeftCancelMul (G : Type u) [Mul G] : Prop where
  protected mul_left_cancel (a : G) : IsLeftRegular a

class IsRightCancelMul (G : Type u) [Mul G] : Prop where
  protected mul_right_cancel (a : G) : IsRightRegular a

class IsCancelMul (G : Type u) [Mul G] : Prop extends IsLeftCancelMul G, IsRightCancelMul G

/-! ### Semigroups -/

class Semigroup (G : Type u) extends Mul G where
  protected mul_assoc : ∀ a b c : G, a * b * c = a * (b * c)

-- the axiom, as a theorem outside the class namespace (as in Mathlib)
theorem mul_assoc {G : Type u} [Semigroup G] (a b c : G) : a * b * c = a * (b * c) :=
  Semigroup.mul_assoc a b c

/-! ### Commutativity -/

class CommMagma (G : Type u) extends Mul G where
  protected mul_comm : ∀ a b : G, a * b = b * a

class CommSemigroup (G : Type u) extends Semigroup G, CommMagma G

theorem mul_comm {G : Type u} [CommMagma G] (a b : G) : a * b = b * a :=
  CommMagma.mul_comm a b

-- (not in Mathlib) left and right multiplication by `a` are the same map
theorem CommMagma.left_mul_eq_right_mul (G : Type u) [CommMagma G] (a : G) : (a * ·) = (· * a) := by
  funext x
  rw [mul_comm]

-- in a commutative magma, cancelling on one side is cancelling on the other
theorem CommMagma.IsLeftCancelMul.toIsRightCancelMul (G : Type u) [CommMagma G]
    [IsLeftCancelMul G] : IsRightCancelMul G := by
  apply IsRightCancelMul.mk
  intro a
  have inj : Function.Injective _ := IsLeftCancelMul.mul_left_cancel a
  rw [left_mul_eq_right_mul G a] at inj
  intro _ _ h
  exact inj h

theorem CommMagma.IsRightCancelMul.toIsLeftCancelMul (G : Type u) [CommMagma G]
    [IsRightCancelMul G] : IsLeftCancelMul G := by
  apply IsLeftCancelMul.mk
  intro a
  have inj : Function.Injective _ := IsRightCancelMul.mul_right_cancel a
  rw [← left_mul_eq_right_mul G a] at inj
  intro _ _ h
  exact inj h

/-! ### Cancellative semigroups -/

class LeftCancelSemigroup (G : Type u) extends Semigroup G, IsLeftCancelMul G

class RightCancelSemigroup (G : Type u) extends Semigroup G, IsRightCancelMul G

end My
