import Algebra.Group.Defs

/-! # Units

Mathlib: `Mathlib/Algebra/Group/Units/Defs.lean`.

A unit of a monoid `α` is an element bundled with a two-sided inverse: `αˣ`, a group. `IsUnit a`
says `a` is the value of some unit. -/

universe u

namespace My

structure Units (α : Type u) [Monoid α] where
  val : α
  inv : α
  val_inv : val * inv = 1
  inv_val : inv * val = 1

postfix:1024 "ˣ" => Units

namespace Units

variable {α : Type u} [Monoid α] {a b : αˣ}

instance : CoeHead αˣ α :=
  sorry

instance instInv : Inv αˣ :=
  sorry

theorem val_mk (a : α) (b h₁ h₂) : ↑(Units.mk a b h₁ h₂) = a :=
  sorry

theorem val_injective : Function.Injective (val : αˣ → α) :=
  sorry

theorem ext {u v : αˣ} (huv : u.val = v.val) : u = v :=
  sorry

theorem val_inj {a b : αˣ} : (a : α) = b ↔ a = b :=
  sorry

instance : Mul αˣ :=
  sorry

instance : One αˣ :=
  sorry

theorem val_mul : (↑(a * b) : α) = a * b :=
  sorry

theorem val_one : ((1 : αˣ) : α) = 1 :=
  sorry

theorem inv_mk (x y : α) (h₁ h₂) : (mk x y h₁ h₂)⁻¹ = mk y x h₂ h₁ :=
  sorry

theorem inv_mul : (↑a⁻¹ * a : α) = 1 :=
  sorry

theorem mul_inv : (a * ↑a⁻¹ : α) = 1 :=
  sorry

instance instMonoid : Monoid αˣ :=
  { mul_assoc := sorry, one_mul := sorry, mul_one := sorry }

instance instGroup : Group αˣ :=
  { inv_mul_cancel := sorry, mul_inv_cancel := sorry }

instance instCommGroupUnits {α : Type u} [CommMonoid α] : CommGroup αˣ :=
  { mul_comm := sorry }

end Units

def IsUnit {M : Type u} [Monoid M] (a : M) : Prop :=
  sorry

theorem isUnit_def {M : Type u} [Monoid M] {a : M} : IsUnit a ↔ ∃ u : Mˣ, (u : M) = a :=
  sorry

variable {M : Type u} [Monoid M] {a b : M}

protected theorem Units.isUnit (u : Mˣ) : IsUnit (u : M) :=
  sorry

theorem isUnit_one : IsUnit (1 : M) :=
  sorry

theorem IsUnit.mul : IsUnit a → IsUnit b → IsUnit (a * b) :=
  sorry

end My
