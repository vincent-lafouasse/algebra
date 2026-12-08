import Algebra.Group.Defs

/-! # Division classes

Mathlib: `Mathlib/Algebra/Group/DivInvMonoid.lean` (`InvolutiveInv`, `DivInvMonoid`, `DivisionMonoid`,
`DivisionCommMonoid`), `Mathlib/Algebra/Group/Ext.lean` (`DivInvMonoid.ext`).

`/` itself is core's `Div` class, as `*`, `1`, `⁻¹` are core's `Mul`, `One`, `Inv`.

- `InvolutiveInv`: a `⁻¹` with `a⁻¹⁻¹ = a`, nothing else.
- `DivInvMonoid`: a monoid with `⁻¹` and `/` such that `a / b = a * b⁻¹`. No group law:
  `⁻¹` is any function. In Mathlib it also carries `zpow`, and `Group` extends it.
- `DivisionMonoid`: `⁻¹` is involutive, reverses products, and is the inverse wherever one exists.
  Groups are division monoids, and so are groups with zero (`0⁻¹ = 0`).
- `DivisionCommMonoid`: commutative.

Left out until the decisions in `ROADMAP.md` are taken: the `zpow` field, and `Group` extending
`DivInvMonoid` ("`npow`, `zpow`, `div` as fields"; division waits for `to_additive`). -/

universe u

namespace My

class InvolutiveInv (G : Type u) extends Inv G where
  protected inv_inv : ∀ x : G, x⁻¹⁻¹ = x

class DivInvMonoid (G : Type u) extends Monoid G, Inv G, Div G where
  protected div_eq_mul_inv : ∀ a b : G, a / b = a * b⁻¹

class DivisionMonoid (G : Type u) extends DivInvMonoid G, InvolutiveInv G where
  protected mul_inv_rev : ∀ a b : G, (a * b)⁻¹ = b⁻¹ * a⁻¹
  protected inv_eq_of_mul : ∀ a b : G, a * b = 1 → a⁻¹ = b

class DivisionCommMonoid (G : Type u) extends DivisionMonoid G, CommMonoid G

theorem DivInvMonoid.ext {M : Type u} ⦃m₁ m₂ : DivInvMonoid M⦄
    (h_mul : (letI := m₁; HMul.hMul : M → M → M) = (letI := m₂; HMul.hMul : M → M → M))
    (h_inv : (letI := m₁; Inv.inv : M → M) = (letI := m₂; Inv.inv : M → M)) :
    m₁ = m₂ :=
  sorry

end My
