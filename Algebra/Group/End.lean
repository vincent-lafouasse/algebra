import Algebra.Group.Units.Equiv
import Algebra.Group.MinimalAxioms

/-! # Automorphisms and conjugation

Mathlib: `Mathlib/Algebra/Group/End.lean`.

`MulAut G` is `G ≃* G`, made a group under composition. It is an `abbrev`, as in Mathlib.

Mathlib's convention: `e₁ * e₂` is "first `e₂`, then `e₁`", like function composition, so
`e₁ * e₂ = e₂.trans e₁`. -/

universe u v

namespace My

/-! ### Permutations

`Equiv.Perm α` (`α ≃ α`, in `Core/Logic/Equiv.lean`) is a group under composition, with the
same conventions as `MulAut` below: `f * g` is "first `g`, then `f`". -/

namespace Equiv.Perm

variable {α : Type u}

instance : Mul (Perm α) :=
  sorry

instance : One (Perm α) :=
  sorry

instance : Inv (Perm α) :=
  sorry

-- the three left axioms; `Group.ofLeftAxioms` proves the rest (as for `MulAut`)
instance permGroup : Group (Perm α) :=
  sorry

theorem mul_apply (f g : Perm α) (x : α) : (f * g) x = f (g x) :=
  sorry

theorem one_apply (x : α) : (1 : Perm α) x = x :=
  sorry

theorem one_def : (1 : Perm α) = Equiv.refl α :=
  sorry

theorem mul_def (f g : Perm α) : f * g = g.trans f :=
  sorry

theorem inv_def (f : Perm α) : f⁻¹ = f.symm :=
  sorry

-- the same three, as equations of functions
theorem coe_mul (f g : Perm α) : ((f * g : Perm α) : α → α) = f ∘ g :=
  sorry

theorem coe_one : ((1 : Perm α) : α → α) = id :=
  sorry

theorem coe_inv (f : Perm α) : ((f⁻¹ : Perm α) : α → α) = f.symm :=
  sorry

-- moving `f` across an equation
theorem eq_inv_iff_eq {f : Perm α} {x y : α} : x = f⁻¹ y ↔ f x = y :=
  sorry

theorem inv_eq_iff_eq {f : Perm α} {x y : α} : f⁻¹ x = y ↔ x = f y :=
  sorry

theorem inv_symm (f : Perm α) : f⁻¹.symm = f :=
  sorry

theorem symm_inv (f : Perm α) : f.symm⁻¹ = f :=
  sorry

theorem commute_iff_functionCommute {f g : Perm α} : Commute f g ↔ Function.Commute f g :=
  sorry

/-! ### Powers and fixed points -/

section Pow

variable {f : Perm α}

theorem pow_apply_eq_self_of_apply_eq_self {x : α} (hfx : f x = x) : ∀ n : ℕ, (f ^ n) x = x :=
  sorry

theorem zpow_apply_eq_self_of_apply_eq_self {x : α} (hfx : f x = x) : ∀ n : ℤ, (f ^ n) x = x :=
  sorry

theorem pow_apply_eq_of_apply_apply_eq_self {x : α} (hffx : f (f x) = x) :
    ∀ n : ℕ, (f ^ n) x = x ∨ (f ^ n) x = f x :=
  sorry

theorem apply_pow_apply_eq_iff (f : Perm α) (n : ℕ) {x : α} : f ((f ^ n) x) = (f ^ n) x ↔ f x = x :=
  sorry

theorem apply_zpow_apply_eq_iff (f : Perm α) (n : ℤ) {x : α} :
    f ((f ^ n) x) = (f ^ n) x ↔ f x = x :=
  sorry

theorem zpow_apply_comm (σ : Perm α) (m n : ℤ) {x : α} :
    (σ ^ m) ((σ ^ n) x) = (σ ^ n) ((σ ^ m) x) :=
  sorry

end Pow

/-! ### Restriction to a stable subtype -/

section Subtype

variable {p : α → Prop}

-- `f` on the elements satisfying `p`, which `f` preserves
def subtypePerm (f : Perm α) (h : ∀ x, p (f x) ↔ p x) : Perm { x // p x } :=
  sorry

theorem subtypePerm_apply (f : Perm α) (h : ∀ x, p (f x) ↔ p x) (x : { x // p x }) :
    subtypePerm f h x = ⟨f x, (h _).2 x.property⟩ :=
  sorry

-- Mathlib: `h` is a default argument `fun _ => Iff.rfl`
theorem subtypePerm_one (p : α → Prop) (h : ∀ x, p ((1 : Perm α) x) ↔ p x) :
    @subtypePerm α p 1 h = 1 :=
  sorry

-- Mathlib: `hfg` is built from `hf` and `hg`, through `(f * g) x = f (g x)` by `rfl`
theorem subtypePerm_mul (f g : Perm α) (hf : ∀ x, p (f x) ↔ p x) (hg : ∀ x, p (g x) ↔ p x)
    (hfg : ∀ x, p ((f * g) x) ↔ p x) :
    (subtypePerm f hf * subtypePerm g hg : Perm { x // p x }) = subtypePerm (f * g) hfg :=
  sorry

end Subtype

end Equiv.Perm

namespace Equiv

variable {α : Type u} {β : Type v}

theorem permCongr_eq_mul (e p : Perm α) : e.permCongr p = e * p * e⁻¹ :=
  sorry

theorem permCongr_mul (e : α ≃ β) (p q : Perm α) :
    e.permCongr (p * q) = e.permCongr p * e.permCongr q :=
  sorry

end Equiv

/-! ### Composing translations

Mathlib: `Mathlib/Algebra/Group/End.lean`. The translations themselves are in
`Algebra/Group/Units/Equiv.lean`.

`a ↦ mulLeft a` is a hom `G → Perm G` (`mulLeft_mul`, `mulLeft_one`), and an injective one:
that is Cayley's theorem (`Algebra/GroupTheory/Perm/Subgroup.lean`). Right translation reverses
the order: `mulRight (a * b) = mulRight b * mulRight a`. -/

namespace Equiv

variable {G : Type u} [Group G]

/-! #### `a ↦ mulLeft a` is a hom, `a ↦ mulRight a` an anti-hom -/

section

variable (a b : G)

theorem mulLeft_one : Equiv.mulLeft (1 : G) = 1 :=
  sorry

theorem mulRight_one : Equiv.mulRight (1 : G) = 1 :=
  sorry

theorem mulLeft_mul : Equiv.mulLeft (a * b) = Equiv.mulLeft a * Equiv.mulLeft b :=
  sorry

-- the order reverses
theorem mulRight_mul : Equiv.mulRight (a * b) = Equiv.mulRight b * Equiv.mulRight a :=
  sorry

theorem inv_mulLeft : (Equiv.mulLeft a)⁻¹ = Equiv.mulLeft a⁻¹ :=
  sorry

theorem inv_mulRight : (Equiv.mulRight a)⁻¹ = Equiv.mulRight a⁻¹ :=
  sorry

theorem pow_mulLeft (n : ℕ) : Equiv.mulLeft a ^ n = Equiv.mulLeft (a ^ n) :=
  sorry

theorem pow_mulRight (n : ℕ) : Equiv.mulRight a ^ n = Equiv.mulRight (a ^ n) :=
  sorry

theorem zpow_mulLeft (n : ℤ) : Equiv.mulLeft a ^ n = Equiv.mulLeft (a ^ n) :=
  sorry

theorem zpow_mulRight (n : ℤ) : Equiv.mulRight a ^ n = Equiv.mulRight (a ^ n) :=
  sorry

end

end Equiv

abbrev MulAut (G : Type u) [Group G] : Type u :=
  G ≃* G

namespace MulAut

variable {G : Type u} [Group G]

instance : Mul (MulAut G) :=
  Mul.mk <| flip MulEquiv.trans

instance : One (MulAut G) :=
  One.mk <| MulEquiv.refl G

instance : Inv (MulAut G) :=
  Inv.mk MulEquiv.symm

instance : Group (MulAut G) :=
  let this_mul_assoc : ∀ a b c : MulAut G, a * b * c = a * (b * c) := λ _ _ _ => rfl
  let this_one_mul : ∀ x : MulAut G, 1 * x = x := λ _ => rfl
  let this_inv_mul_cancel : ∀ x : MulAut G, x⁻¹ * x = 1 := MulEquiv.self_trans_symm
  Group.ofLeftAxioms this_mul_assoc this_one_mul this_inv_mul_cancel

theorem mul_def (e₁ e₂ : MulAut G) : e₁ * e₂ = MulEquiv.trans e₂ e₁ :=
  rfl

theorem one_def : (1 : MulAut G) = MulEquiv.refl G :=
  rfl

theorem inv_def (e : MulAut G) : e⁻¹ = MulEquiv.symm e :=
  rfl

theorem mul_apply (e₁ e₂ : MulAut G) (x : G) : (e₁ * e₂) x = e₁ (e₂ x) :=
  rfl

theorem one_apply (x : G) : (1 : MulAut G) x = x :=
  rfl

theorem inv_apply (e : MulAut G) (x : G) : e⁻¹ x = MulEquiv.symm e x :=
  rfl

theorem coe_mul (e₁ e₂ : MulAut G) : ((e₁ * e₂ : MulAut G) : G → G) = e₁ ∘ e₂ :=
  sorry

theorem coe_one : ((1 : MulAut G) : G → G) = id :=
  sorry

theorem inv_symm (e : MulAut G) : MulEquiv.symm e⁻¹ = e :=
  sorry

theorem symm_inv (e : MulAut G) : (MulEquiv.symm e)⁻¹ = e :=
  sorry

theorem apply_inv_self (e : MulAut G) (m : G) : e (e⁻¹ m) = m :=
  sorry

theorem inv_apply_self (e : MulAut G) (m : G) : e⁻¹ (e m) = m :=
  sorry

-- an automorphism as a permutation of the underlying type
def toPerm : MulAut G →* Equiv.Perm G :=
  sorry

-- (not in Mathlib, where the definition unfolds)
theorem toPerm_apply (e : MulAut G) (x : G) : toPerm e x = e x :=
  sorry

/-! ### Conjugation

`conj g` is the inner automorphism `x ↦ g * x * g⁻¹`, and `conj` itself is a hom. -/

def conj : G →* MulAut G where
  toFun g :=
    { toFun := (g * · * g⁻¹)
      invFun := (g⁻¹ * · * g)
      left_inv := by
        intro x
        show g⁻¹ * (g * x * g⁻¹) * g = x
        rw [mul_assoc, inv_mul_cancel_right, inv_mul_cancel_left]
      right_inv := by
        intro x
        show g * (g⁻¹ * x * g) * g⁻¹ = x
        rw [mul_assoc, mul_inv_cancel_right, mul_inv_cancel_left]
      map_mul' := λ x y => Eq.symm conj_mul }
  map_one' := by
    apply MulEquiv.ext
    intro x
    show 1 * x * 1⁻¹ = x
    rw [one_mul, inv_one, mul_one]
  map_mul' := by
    intro x y
    apply MulEquiv.ext
    intro a
    show x * y * a * (x * y)⁻¹ = x * (y * a * y⁻¹) * x⁻¹
    calc
      x * y * a * (x * y)⁻¹
      _ = x * y * a * (y⁻¹ * x⁻¹) := by rw [mul_inv_rev]
      _ = x * (y * a * y⁻¹) * x⁻¹ := by simp only [mul_assoc]

theorem conj_apply (g x : G) : conj g x = g * x * g⁻¹ :=
  rfl

theorem conj_symm_apply (g x : G) : MulEquiv.symm (conj g) x = g⁻¹ * x * g :=
  rfl

theorem conj_inv_apply (g x : G) : (conj g)⁻¹ x = g⁻¹ * x * g :=
  rfl

end MulAut

end My
