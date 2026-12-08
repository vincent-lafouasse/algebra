import Algebra.Group.Defs
import Algebra.Group.Quasigroup

/-! # Extensionality of the structures below `Group`

Mathlib: `Mathlib/Algebra/Group/Ext.lean` (from `Monoid` up), `Mathlib/Algebra/Group/Monoid.lean`
(`MulOneClass.ext`). The magma-level ones (`Semigroup`, `CommMagma`, …) and `Quasigroup`, `Loop`
are not in Mathlib: names follow the same `X.ext` pattern.

Two instances of one class on the same type are equal as soon as their multiplications are:
`1`, `⁻¹`, `ldiv`, `rdiv` are determined by `*`, and the other fields are proofs. Equality of
structures only matters for instance diamonds; isomorphism (`≃*`) is the usual notion.

`(letI := m₁; HMul.hMul : M → M → M)` is "the `*` of the instance `m₁`", spelled as Mathlib does
so that it is the `HMul.hMul` that `a * b` elaborates to. Mathlib's `DivInvMonoid.ext` is in
`ShadowRealm/Algebra/Group/Division.lean`. -/

universe u

namespace My

/-! ### Magmas and semigroups -/

theorem Semigroup.ext {M : Type u} ⦃m₁ m₂ : Semigroup M⦄
    (h_mul : (letI := m₁; HMul.hMul : M → M → M) = (letI := m₂; HMul.hMul : M → M → M)) :
    m₁ = m₂ :=
  sorry

theorem CommMagma.ext {M : Type u} ⦃m₁ m₂ : CommMagma M⦄
    (h_mul : (letI := m₁; HMul.hMul : M → M → M) = (letI := m₂; HMul.hMul : M → M → M)) :
    m₁ = m₂ :=
  sorry

theorem CommSemigroup.ext {M : Type u} ⦃m₁ m₂ : CommSemigroup M⦄
    (h_mul : (letI := m₁; HMul.hMul : M → M → M) = (letI := m₂; HMul.hMul : M → M → M)) :
    m₁ = m₂ :=
  sorry

theorem LeftCancelSemigroup.ext {M : Type u} ⦃m₁ m₂ : LeftCancelSemigroup M⦄
    (h_mul : (letI := m₁; HMul.hMul : M → M → M) = (letI := m₂; HMul.hMul : M → M → M)) :
    m₁ = m₂ :=
  sorry

theorem RightCancelSemigroup.ext {M : Type u} ⦃m₁ m₂ : RightCancelSemigroup M⦄
    (h_mul : (letI := m₁; HMul.hMul : M → M → M) = (letI := m₂; HMul.hMul : M → M → M)) :
    m₁ = m₂ :=
  sorry

/-! ### Unital magmas and monoids -/

theorem MulOneClass.ext {M : Type u} ⦃m₁ m₂ : MulOneClass M⦄
    (h_mul : (letI := m₁; HMul.hMul : M → M → M) = (letI := m₂; HMul.hMul : M → M → M)) :
    m₁ = m₂ :=
  sorry

theorem Monoid.ext {M : Type u} ⦃m₁ m₂ : Monoid M⦄
    (h_mul : (letI := m₁; HMul.hMul : M → M → M) = (letI := m₂; HMul.hMul : M → M → M)) :
    m₁ = m₂ :=
  sorry

theorem CommMonoid.toMonoid_injective {M : Type u} :
    Function.Injective (@CommMonoid.toMonoid M) :=
  sorry

theorem CommMonoid.ext {M : Type u} ⦃m₁ m₂ : CommMonoid M⦄
    (h_mul : (letI := m₁; HMul.hMul : M → M → M) = (letI := m₂; HMul.hMul : M → M → M)) :
    m₁ = m₂ :=
  sorry

theorem LeftCancelMonoid.toMonoid_injective {M : Type u} :
    Function.Injective (@LeftCancelMonoid.toMonoid M) :=
  sorry

theorem LeftCancelMonoid.ext {M : Type u} ⦃m₁ m₂ : LeftCancelMonoid M⦄
    (h_mul : (letI := m₁; HMul.hMul : M → M → M) = (letI := m₂; HMul.hMul : M → M → M)) :
    m₁ = m₂ :=
  sorry

theorem RightCancelMonoid.toMonoid_injective {M : Type u} :
    Function.Injective (@RightCancelMonoid.toMonoid M) :=
  sorry

theorem RightCancelMonoid.ext {M : Type u} ⦃m₁ m₂ : RightCancelMonoid M⦄
    (h_mul : (letI := m₁; HMul.hMul : M → M → M) = (letI := m₂; HMul.hMul : M → M → M)) :
    m₁ = m₂ :=
  sorry

theorem CancelMonoid.toLeftCancelMonoid_injective {M : Type u} :
    Function.Injective (@CancelMonoid.toLeftCancelMonoid M) :=
  sorry

theorem CancelMonoid.toRightCancelMonoid_injective {M : Type u} :
    Function.Injective (@CancelMonoid.toRightCancelMonoid M) :=
  sorry

theorem CancelMonoid.ext {M : Type u} ⦃m₁ m₂ : CancelMonoid M⦄
    (h_mul : (letI := m₁; HMul.hMul : M → M → M) = (letI := m₂; HMul.hMul : M → M → M)) :
    m₁ = m₂ :=
  sorry

theorem CancelCommMonoid.toCommMonoid_injective {M : Type u} :
    Function.Injective (@CancelCommMonoid.toCommMonoid M) :=
  sorry

theorem CancelCommMonoid.ext {M : Type u} ⦃m₁ m₂ : CancelCommMonoid M⦄
    (h_mul : (letI := m₁; HMul.hMul : M → M → M) = (letI := m₂; HMul.hMul : M → M → M)) :
    m₁ = m₂ :=
  sorry

/-! ### Quasigroups and loops -/

theorem Quasigroup.ext {Q : Type u} ⦃q₁ q₂ : Quasigroup Q⦄
    (h_mul : (letI := q₁; HMul.hMul : Q → Q → Q) = (letI := q₂; HMul.hMul : Q → Q → Q)) :
    q₁ = q₂ :=
  sorry

theorem Loop.ext {L : Type u} ⦃l₁ l₂ : Loop L⦄
    (h_mul : (letI := l₁; HMul.hMul : L → L → L) = (letI := l₂; HMul.hMul : L → L → L)) :
    l₁ = l₂ :=
  sorry

/-! ### Groups -/

theorem Group.toMonoid_injective {G : Type u} : Function.Injective (@Group.toMonoid G) :=
  sorry

theorem Group.ext {G : Type u} ⦃g₁ g₂ : Group G⦄
    (h_mul : (letI := g₁; HMul.hMul : G → G → G) = (letI := g₂; HMul.hMul : G → G → G)) :
    g₁ = g₂ :=
  sorry

theorem CommGroup.toGroup_injective {G : Type u} : Function.Injective (@CommGroup.toGroup G) :=
  sorry

theorem CommGroup.ext {G : Type u} ⦃g₁ g₂ : CommGroup G⦄
    (h_mul : (letI := g₁; HMul.hMul : G → G → G) = (letI := g₂; HMul.hMul : G → G → G)) :
    g₁ = g₂ :=
  sorry

end My
