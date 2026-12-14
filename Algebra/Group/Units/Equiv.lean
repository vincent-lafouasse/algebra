import Algebra.Group.Equiv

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
  left_inv := inv_mul_cancel_left a
  right_inv := mul_inv_cancel_left a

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
  left_inv _x := Eq.symm <| eq_mul_inv_of_mul_eq rfl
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

end My
