import Algebra.Group.Hom
import Core.Logic.Equiv

/-! # Isomorphisms `G ≃* H`

Mathlib: `Mathlib/Algebra/Group/Equiv/Defs.lean`.

An isomorphism is a bijection `G ≃ H` (with its inverse as data) that preserves `*`.
Mathlib writes `structure MulEquiv extends G ≃ H, MulHom G H`; here it extends `G ≃ H` only.
(Extending our `MonoidHom` would add a `map_one'` field, which follows from `map_mul'`: that
is why Mathlib extends `MulHom`, the hom without it, which is not defined here.) -/

universe u v w

namespace My

structure MulEquiv (G : Type u) (H : Type v) [Group G] [Group H] extends G ≃ H where
  map_mul' : ∀ x y : G, toFun (x * y) = toFun x * toFun y

infixl:25 " ≃* " => MulEquiv

namespace MulEquiv

variable {G : Type u} {H : Type v} {K : Type w} [Group G] [Group H] [Group K]

-- `e x` goes through the underlying bijection (Mathlib: through `EquivLike`)
attribute [coe] MulEquiv.toEquiv

instance : CoeFun (G ≃* H) (λ _ => G → H) :=
  ⟨λ iso => iso.toEquiv.toFun⟩ -- iso.toFun would have sufficed but better be explicit

theorem ext {e e' : G ≃* H} (h : ∀ x, e x = e' x) : e = e' := by
  obtain ⟨inner_equiv, _hf_mul⟩ := e
  obtain ⟨inner_equiv', _hf_mul'⟩ := e'
  have he : inner_equiv = inner_equiv' := Equiv.ext h
  subst he
  rfl

theorem ext_iff {e e' : G ≃* H} : e = e' ↔ ∀ x, e x = e' x := by
  refine ⟨?_, ext⟩
  intro he
  intro x
  subst he
  rfl

theorem coe_toEquiv (e : G ≃* H) : (e.toEquiv : G → H) = e :=
  rfl

def toMonoidHom (e : G ≃* H) : G →* H :=
  MonoidHom.mk' e.toFun e.map_mul'

protected theorem map_mul (e : G ≃* H) (x y : G) : e (x * y) = e x * e y :=
  e.map_mul' x y

protected theorem map_one (e : G ≃* H) : e 1 = 1 :=
  e.toMonoidHom.map_one

protected theorem map_inv (e : G ≃* H) (x : G) : e x⁻¹ = (e x)⁻¹ :=
  e.toMonoidHom.map_inv x

theorem coe_toMonoidHom (e : G ≃* H) : (e.toMonoidHom : G → H) = e :=
  rfl

theorem toMonoidHom_injective : Function.Injective (toMonoidHom : (G ≃* H) → (G →* H)) := by
  rintro ⟨e₁, _⟩ ⟨e₂, _⟩ heq
  have h : e₁.toFun = e₂.toFun := by
    unfold toMonoidHom at heq
    injection heq
  apply MulEquiv.ext
  intro x
  show e₁.toFun x = e₂.toFun x
  rw [h]

/-! ### refl, symm, trans -/

protected def refl (G : Type u) [Group G] : G ≃* G where
  toEquiv := Equiv.refl G
  map_mul' := λ _ _ => rfl

-- the inverse of an isomorphism is again a hom
protected def symm (e : G ≃* H) : H ≃* G where
  toEquiv := Equiv.symm e.toEquiv
  map_mul' := by
    intro x y
    let f : G → H := e.toFun
    let fi : H → G := e.invFun
    have hr : ∀ b : H, f (fi b) = b := e.right_inv
    have hl : ∀ a : G, fi (f a) = a := e.left_inv
    have hm : ∀ (x y : G), f (x * y) = f x * f y := e.map_mul
    calc
      fi (x * y)
      _ = fi (f (fi x) * f (fi y)) := by rw [hr, hr]
      _ = fi (f (fi x * fi y)) := by rw [← hm]
      _ = fi x * fi y := by rw [hl]

protected def trans (e : G ≃* H) (e' : H ≃* K) : G ≃* K where
  toEquiv := Equiv.trans e.toEquiv e'.toEquiv
  map_mul' := by
    intro (x : G) (y : G)
    calc
      (Equiv.trans e.toEquiv e'.toEquiv).toFun (x * y)
      _ = e'.toFun (e.toFun (x * y)) := rfl
      _ = e'.toFun (e.toFun x * e.toFun y) := by rw [e.map_mul]
      _ = e'.toFun (e.toFun x) * e'.toFun (e.toFun y) := by rw [e'.map_mul]
      _ = (Equiv.trans e.toEquiv e'.toEquiv).toFun x * (Equiv.trans e.toEquiv e'.toEquiv).toFun y :=
        rfl

theorem refl_apply (x : G) : MulEquiv.refl G x = x :=
  rfl

theorem trans_apply (e : G ≃* H) (e' : H ≃* K) (x : G) : e.trans e' x = e' (e x) :=
  rfl

theorem symm_apply_apply (e : G ≃* H) (x : G) : e.symm (e x) = x :=
  Equiv.symm_apply_apply e.toEquiv x

theorem apply_symm_apply (e : G ≃* H) (y : H) : e (e.symm y) = y :=
  Equiv.apply_symm_apply e.toEquiv y

theorem symm_symm (e : G ≃* H) : e.symm.symm = e :=
  rfl

theorem self_trans_symm (e : G ≃* H) : e.trans e.symm = MulEquiv.refl G := by
  apply ext
  intro (x : G)
  rw [trans_apply]
  rw [symm_apply_apply]
  rw [refl_apply] -- or just rfl, i don't care

theorem symm_trans_self (e : G ≃* H) : e.symm.trans e = MulEquiv.refl H := by
  apply ext
  intro (y : H)
  rw [trans_apply]
  rw [apply_symm_apply]
  rfl

theorem toMonoidHom_refl : (MulEquiv.refl G).toMonoidHom = MonoidHom.id G := by
  apply MonoidHom.ext
  intro x
  rfl

theorem toMonoidHom_trans (e : G ≃* H) (e' : H ≃* K) :
    (e.trans e').toMonoidHom = e'.toMonoidHom ∘* e.toMonoidHom := by
  apply MonoidHom.ext
  intro (x : G)
  rfl

protected theorem injective (e : G ≃* H) : Function.Injective e :=
  e.toEquiv.injective

protected theorem surjective (e : G ≃* H) : Function.Surjective e :=
  e.toEquiv.surjective

protected theorem bijective (e : G ≃* H) : Function.Bijective e :=
  e.toEquiv.bijective

/-! ### A bijective hom is an isomorphism

The inverse is `Function.surjInv`, picked by choice, hence `noncomputable`. -/

noncomputable def ofBijective (f : G →* H) (hf : Function.Bijective f) : G ≃* H where
  toEquiv := Equiv.ofBijective f.toFun hf
  map_mul' := by
    intro x y
    let bij := Equiv.ofBijective f.toFun hf
    calc
      bij.toFun (x * y)
      _ = f (x * y) := rfl
      _ = f x * f y := by rw [f.map_mul]
      _ = bij.toFun x * bij.toFun y := rfl

theorem ofBijective_apply (f : G →* H) (hf : Function.Bijective f) (x : G) :
    ofBijective f hf x = f x :=
  rfl

end MulEquiv

end My
