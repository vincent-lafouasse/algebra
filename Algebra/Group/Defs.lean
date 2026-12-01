import Algebra.Group.Monoid
import Base.Basic.Finite.Defs

/-! # Groups

Mathlib: `Mathlib/Algebra/Group/Defs.lean` (`RightCancelMonoid.groupOfFinite`:
`Mathlib/GroupTheory/OrderOfElement.lean`).

Mathlib builds `Group` in layers. Here: magmas, semigroups and cancellation
(`Algebra/Group/Semigroup.lean`), unital magmas and monoids (`Algebra/Group/Monoid.lean`), then
`Group` on top of `Monoid` (`⁻¹` on both sides). Mathlib's `DivInvMonoid` layer and its power and
division fields are left out (`npow`, `zpow`, `div`): `^` is a plain definition, `npowRec`, in
`Pow.lean`. Mathlib has no `mul_inv_cancel` field (there it is a theorem): that field is not in
Mathlib.

Rings will need the split: a ring's multiplication is a monoid, not a group. So every lemma
that holds in any monoid is stated for `[Monoid M]`, and groups get it through
`Group.toMonoid`. "No `⁻¹` in the statement" is not enough: cancellation
(`mul_left_cancel`), `a * b = a ↔ b = 1`, and the uniqueness of inverses all fail in monoids.
In the monoid `ℕ → ℕ` under composition, a surjection has many right inverses.

`mul_one` and `mul_inv_cancel` follow from the other three, so an instance should not prove
them by hand: `Group.ofLeftAxioms` and `Group.ofRightAxioms` (in
`Algebra/Group/MinimalAxioms.lean`) build a group from three of the five.

A group is also a `Loop` (`Group.toLoop`), and an associative loop is a group (`Group.ofLoop`):
`Algebra/Group/Quasigroup.lean`.

`1`, `*` and `⁻¹` come from core's `One`, `Mul` and `Inv` classes, as in Mathlib. -/

universe u

namespace My

class Group (G : Type u) extends Monoid G, Inv G where
  protected inv_mul_cancel : ∀ a : G, a⁻¹ * a = 1
  protected mul_inv_cancel : ∀ a : G, a * a⁻¹ = 1

-- (Mathlib: the same two parents)
class CommGroup (G : Type u) extends Group G, CommMonoid G

section Monoid

variable {M : Type u} [Monoid M]

instance Monoid.to_isAssociative : Std.Associative (λ (a b : M) => a * b) :=
  Std.Associative.mk mul_assoc

end Monoid

section Group

variable {G : Type u} [Group G]

theorem inv_mul_cancel (a : G) : a⁻¹ * a = 1 :=
  Group.inv_mul_cancel a

theorem mul_inv_cancel (a : G) : a * a⁻¹ = 1 :=
  Group.mul_inv_cancel a

-- only the two cancellation laws to prove: `*` and `1` are the group's own
instance (priority := 100) Group.toCancelMonoid : CancelMonoid G where
  mul_left_cancel := by
    intro a x y (h : a * x = a * y)
    replace h := congrArg (a⁻¹ * .) h
    rw [← mul_assoc, ← mul_assoc] at h
    rw [inv_mul_cancel] at h
    rw [one_mul, one_mul] at h
    exact h
  mul_right_cancel := by
    intro a x y h
    replace h := congrArg (· * a⁻¹) h
    rw [mul_assoc, mul_assoc] at h
    rw [mul_inv_cancel] at h
    rw [mul_one, mul_one] at h
    exact h

end Group

/-! ### Finite cancellative monoids are groups -/

-- `a * ·` is injective on a finite type, hence surjective: something hits `1`
@[instance_reducible]
noncomputable def RightCancelMonoid.groupOfFinite {H : Type u} [RightCancelMonoid H] [Finite H] :
    Group H :=
  sorry

instance CommMonoid.to_isCommutative {M : Type u} [CommMonoid M] :
    Std.Commutative (λ (a b : M) => a * b) :=
  Std.Commutative.mk mul_comm

end My
