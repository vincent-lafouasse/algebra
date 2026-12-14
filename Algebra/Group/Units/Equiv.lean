import Algebra.Group.Equiv
import Algebra.Group.Units.Defs

/-! # Translations

Mathlib: `Mathlib/Algebra/Group/Units/Equiv.lean`.

Left translation `x ↦ a * x` is a permutation of `G`, with inverse `x ↦ a⁻¹ * x`: that is
`Equiv.mulLeft a`. It is *not* a hom (it sends `1` to `a`), so it lives in `Perm G`, not in
`MulAut G`. -/

universe u

namespace My

namespace Equiv

variable {G : Type u} [Group G]

/-- Left multiplication by `a`, as a permutation of `G`. -/
protected def mulLeft (a : G) : Perm G where
  toFun := (a * ·)
  invFun := (a⁻¹ * ·)
  left_inv x := inv_mul_cancel_left a x
  right_inv x := mul_inv_cancel_left a x

theorem coe_mulLeft (a : G) : ((Equiv.mulLeft a : Perm G) : G → G) = (a * ·) :=
  rfl

theorem mulLeft_symm_apply (a : G) : ((Equiv.mulLeft a).symm : G → G) = (a⁻¹ * ·) :=
  rfl

theorem mulLeft_symm (a : G) : (Equiv.mulLeft a).symm = Equiv.mulLeft a⁻¹ :=
  Equiv.ext λ _ => rfl

/-- Right multiplication by `a`, as a permutation of `G`. -/
protected def mulRight (a : G) : Perm G where
  toFun := (· * a)
  invFun := (· * a⁻¹)
  left_inv x := mul_inv_cancel_right x a
  right_inv x := inv_mul_cancel_right x a

theorem coe_mulRight (a : G) : ((Equiv.mulRight a : Perm G) : G → G) = (· * a) :=
  rfl

theorem mulRight_symm (a : G) : (Equiv.mulRight a).symm = Equiv.mulRight a⁻¹ :=
  Equiv.ext λ _ => rfl

theorem mulRight_symm_apply (a : G) : ((Equiv.mulRight a).symm : G → G) = (· * a⁻¹) :=
  rfl

end Equiv

-- (Mathlib: `_root_.Group.mulLeft_bijective`, stated in the `Equiv` section)
theorem Group.mulLeft_bijective {G : Type u} [Group G] (a : G) : Function.Bijective (a * ·) :=
  Equiv.bijective <| Equiv.mulLeft a

theorem Group.mulRight_bijective {G : Type u} [Group G] (a : G) : Function.Bijective (· * a) :=
  Equiv.bijective <| Equiv.mulRight a

/-! ### Units -/

-- every element of a group is a unit
def toUnits {G : Type u} [Group G] : G ≃* Gˣ :=
  sorry

-- (Mathlib generates this with `simps`)
theorem val_toUnits_apply {G : Type u} [Group G] (x : G) : ((toUnits x : Gˣ) : G) = x :=
  sorry

theorem toUnits_val_apply {G : Type u} [Group G] (x : Gˣ) : toUnits (x : G) = x :=
  sorry

namespace Units

variable {M : Type u} [Monoid M]

-- left multiplication by a unit, as a permutation of `M`
def mulLeft (u : Mˣ) : Equiv.Perm M :=
  sorry

-- (Mathlib generates this with `simps`)
theorem mulLeft_apply (u : Mˣ) (x : M) : u.mulLeft x = u * x :=
  sorry

theorem mulLeft_symm (u : Mˣ) : u.mulLeft.symm = u⁻¹.mulLeft :=
  sorry

theorem mulLeft_bijective (a : Mˣ) : Function.Bijective ((a * ·) : M → M) :=
  sorry

-- right multiplication by a unit, as a permutation of `M`
def mulRight (u : Mˣ) : Equiv.Perm M :=
  sorry

-- (Mathlib generates this with `simps`)
theorem mulRight_apply (u : Mˣ) (x : M) : u.mulRight x = x * u :=
  sorry

theorem mulRight_symm (u : Mˣ) : u.mulRight.symm = u⁻¹.mulRight :=
  sorry

theorem mulRight_bijective (a : Mˣ) : Function.Bijective ((· * a) : M → M) :=
  sorry

end Units

end My
