import Algebra.Group.Defs
import Algebra.Group.Pow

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

instance : CoeHead αˣ α where
  coe := Units.val

instance instInv : Inv αˣ where
  inv u :=
    { val := u.inv
      inv := u.val
      val_inv := u.inv_val
      inv_val := u.val_inv }

theorem val_mk (a : α) (b h₁ h₂) : ↑(Units.mk a b h₁ h₂) = a :=
  rfl

-- private lemma perhaps
theorem inv_eq_of_val_eq (h : a.val = b.val) : a.inv = b.inv :=
  calc
    a.inv
    _ = a.inv * 1 := mul_one a.inv |> Eq.symm
    _ = a.inv * (b.val * b.inv) := by rw [val_inv]
    _ = a.inv * (a.val * b.inv) := by rw [h]
    _ = (a.inv * a.val) * b.inv := by simp only [mul_assoc]
    _ = 1 * b.inv := by rw [inv_val]
    _ = b.inv := one_mul b.inv

theorem val_injective : Function.Injective (val : αˣ → α) := by
  intro ⟨aᵥ, aᵢ, _, _⟩ ⟨bᵥ, bᵢ, _, _⟩ h_val
  have h_inv : aᵢ = bᵢ := inv_eq_of_val_eq h_val
  subst h_val h_inv
  rfl

theorem ext {u v : αˣ} (huv : u.val = v.val) : u = v :=
  val_injective huv

theorem val_inj {a b : αˣ} : (a : α) = b ↔ a = b := by
  apply Iff.intro
  case mp => exact ext
  case mpr => exact λ he => congrArg Units.val he

instance : Mul αˣ where
  mul := λ ⟨aᵥ, aᵢ, haiv, havi⟩ ⟨bᵥ, bᵢ, hbiv, hbvi⟩ => by
    apply Units.mk (aᵥ * bᵥ) (bᵢ * aᵢ)
    case inv_val =>
      calc
        (bᵢ * aᵢ) * (aᵥ * bᵥ)
        _ = bᵢ * (aᵢ * aᵥ) * bᵥ := by simp only [mul_assoc]
        _ = 1 := by rw [havi, mul_one, hbvi]
    case val_inv =>
      calc
        (aᵥ * bᵥ) * (bᵢ * aᵢ)
        _ = aᵥ * (bᵥ * bᵢ) * aᵢ := by simp only [mul_assoc]
        _ = 1 := by rw [hbiv, mul_one, haiv]

instance : One αˣ where
  one :=
    { val := 1
      inv := 1
      val_inv := one_mul 1
      inv_val := one_mul 1 }

theorem val_mul : (↑(a * b) : α) = a * b :=
  rfl

theorem val_one : ((1 : αˣ) : α) = 1 :=
  rfl

theorem inv_mk (x y : α) (h₁ h₂) : (mk x y h₁ h₂)⁻¹ = mk y x h₂ h₁ :=
  rfl

theorem inv_mul : (↑a⁻¹ * a : α) = 1 :=
  a.inv_val

theorem mul_inv : (a * ↑a⁻¹ : α) = 1 :=
  a.val_inv

instance instMonoid : Monoid αˣ where
  mul_assoc a b c := by
    apply Units.ext
    simp only [val_mul]
    exact mul_assoc a.val b.val c.val
  one_mul x := by
    apply Units.ext
    rw [val_mul, val_one]
    exact one_mul x.val
  mul_one x := by
    apply Units.ext
    rw [val_mul, val_one]
    exact mul_one x.val

instance instGroup : Group αˣ where
  inv_mul_cancel x := by
    apply Units.ext
    rw [val_mul, inv_mul]
    exact Eq.symm val_one
  mul_inv_cancel x := by
    apply Units.ext
    rw [val_mul, mul_inv]
    exact Eq.symm val_one

instance instCommGroupUnits {α : Type u} [CommMonoid α] : CommGroup αˣ where
  mul_comm a b := by
    apply Units.ext
    simp only [val_mul]
    exact mul_comm a.val b.val

theorem mk_val (u : αˣ) (y : α) (h₁ : (u : α) * y = 1) (h₂ : y * u = 1) : mk (u : α) y h₁ h₂ = u :=
  Units.ext <| Eq.refl u.val

theorem val_eq_one {a : αˣ} : (a : α) = 1 ↔ a = 1 :=
  sorry

theorem inv_eq_val_inv : a.inv = ((a⁻¹ : αˣ) : α) :=
  sorry

-- an equal copy of `u`, with chosen values for `val` and `inv`
def copy (u : αˣ) (val : α) (hv : val = u) (inv : α) (hi : inv = ↑u⁻¹) : αˣ :=
  sorry

theorem copy_eq (u : αˣ) (val : α) (hv : val = u) (inv : α) (hi : inv = ↑u⁻¹) :
    u.copy val hv inv hi = u :=
  sorry

section Cancel

variable {u : αˣ}

theorem inv_mul_of_eq {a : α} (h : ↑u = a) : ↑u⁻¹ * a = 1 :=
  sorry

theorem mul_inv_of_eq {a : α} (h : ↑u = a) : a * ↑u⁻¹ = 1 :=
  sorry

theorem mul_inv_cancel_left (a : αˣ) (b : α) : (a : α) * (↑a⁻¹ * b) = b :=
  sorry

theorem inv_mul_cancel_left (a : αˣ) (b : α) : (↑a⁻¹ : α) * (a * b) = b :=
  sorry

theorem inv_mul_eq_iff_eq_mul {b c : α} : ↑a⁻¹ * b = c ↔ b = a * c :=
  sorry

theorem commute_coe_inv : Commute (a : α) ↑a⁻¹ :=
  sorry

theorem commute_inv_coe : Commute ↑a⁻¹ (a : α) :=
  sorry

theorem val_pow_eq_pow_val (n : ℕ) : ↑(a ^ n) = ((a : α) ^ n : α) :=
  sorry

theorem inv_pow_eq_pow_inv (n : ℕ) : ↑(a ^ n)⁻¹ = ((↑a⁻¹ : α) ^ n : α) :=
  sorry

end Cancel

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

theorem isUnit_iff_exists {x : M} : IsUnit x ↔ ∃ b, x * b = 1 ∧ b * x = 1 :=
  sorry

theorem isUnit_iff_exists_and_exists : IsUnit a ↔ (∃ b, a * b = 1) ∧ (∃ c, c * a = 1) :=
  sorry

theorem IsUnit.exists_right_inv (h : IsUnit a) : ∃ b, a * b = 1 :=
  sorry

theorem IsUnit.exists_left_inv (h : IsUnit a) : ∃ b, b * a = 1 :=
  sorry

theorem IsUnit.pow (n : ℕ) : IsUnit a → IsUnit (a ^ n) :=
  sorry

theorem Units.isUnit_mul_units (a : M) (u : Mˣ) : IsUnit (a * u) ↔ IsUnit a :=
  sorry

theorem Units.isUnit_units_mul (u : Mˣ) (a : M) : IsUnit (↑u * a) ↔ IsUnit a :=
  sorry

theorem IsUnit.mul_left_iff (ha : IsUnit a) : IsUnit (a * b) ↔ IsUnit b :=
  sorry

theorem IsUnit.mul_right_iff (hb : IsUnit b) : IsUnit (a * b) ↔ IsUnit a :=
  sorry

theorem Group.isUnit {G : Type u} [Group G] (a : G) : IsUnit a :=
  sorry

/-! ### The unit of `IsUnit a` -/

-- the unit whose value is `a`, by choice
protected noncomputable def IsUnit.unit (h : IsUnit a) : Mˣ :=
  sorry

theorem IsUnit.unit_spec (h : IsUnit a) : ↑h.unit = a :=
  sorry

theorem IsUnit.unit_one (h : IsUnit (1 : M)) : h.unit = 1 :=
  sorry

theorem IsUnit.unit_mul (ha : IsUnit a) (hb : IsUnit b) : (ha.mul hb).unit = ha.unit * hb.unit :=
  sorry

theorem IsUnit.val_inv_mul (h : IsUnit a) : ↑h.unit⁻¹ * a = 1 :=
  sorry

theorem IsUnit.mul_val_inv (h : IsUnit a) : a * ↑h.unit⁻¹ = 1 :=
  sorry

/-! ### Monoids with a single unit -/

section Subsingleton

variable [Subsingleton Mˣ]

theorem Units.eq_one (u : Mˣ) : u = 1 :=
  sorry

theorem IsUnit.eq_one : IsUnit a → a = 1 :=
  sorry

theorem isUnit_iff_eq_one : IsUnit a ↔ a = 1 :=
  sorry

end Subsingleton

end My
