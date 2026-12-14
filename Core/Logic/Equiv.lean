import Core.Logic.Function
import Core.Data.Quot

/-! # Bijections `α ≃ β`

Mathlib: `Mathlib/Logic/Equiv/Defs.lean`.

An equivalence is a function *with a chosen inverse*, not a bijective function: the inverse is
data. `e x` applies it; `e.symm` is the inverse. -/

universe u v w x

namespace My

structure Equiv (α : Sort u) (β : Sort v) where
  toFun : α → β
  invFun : β → α
  left_inv : Function.LeftInverse invFun toFun
  right_inv : Function.RightInverse invFun toFun

infixl:25 " ≃ " => Equiv

namespace Equiv

variable {α : Sort u} {β : Sort v} {γ : Sort w}

attribute [coe] Equiv.toFun

instance : CoeFun (α ≃ β) (λ _ => α → β) :=
  ⟨Equiv.toFun⟩

/-- The permutations of `α`: bijections from `α` to itself. They form a group under
composition (`Algebra/Group/End.lean`). -/
abbrev Perm (α : Sort u) :=
  Equiv α α

-- two equivalences with the same forward function are equal (the inverse is determined)
theorem ext {e e' : α ≃ β} (h : ∀ x, e x = e' x) : e = e' := by
  obtain ⟨f, g, hl, _⟩ := e
  obtain ⟨f', g', _, hr'⟩ := e'
  have hfe : f = f' := funext h
  subst hfe
  have hge : g = g' := Function.LeftInverse.eq_rightInverse hl hr'
  subst hge
  rfl

-- `ext` and its converse (Mathlib generates it from `@[ext]`)
theorem ext_iff {e e' : α ≃ β} : e = e' ↔ ∀ x, e x = e' x := by
  refine ⟨?_, ext⟩
  intro he
  subst he
  intro _
  rfl

protected def refl (α : Sort u) : α ≃ α where
  toFun := id
  invFun := id
  left_inv := λ _ => rfl
  right_inv := λ _ => rfl

protected def symm (e : α ≃ β) : β ≃ α where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv

protected def trans (e : α ≃ β) (e' : β ≃ γ) : α ≃ γ where
  toFun := e'.toFun ∘ e.toFun
  invFun := e.invFun ∘ e'.invFun
  left_inv := by
    intro x
    repeat rw [Function.comp_apply]
    rw [e'.left_inv]
    rw [e.left_inv]
  right_inv := by
    intro y
    repeat rw [Function.comp_apply]
    rw [e.right_inv]
    rw [e'.right_inv]

theorem invFun_as_coe (e : α ≃ β) : e.invFun = e.symm :=
  rfl

theorem refl_apply (x : α) : Equiv.refl α x = x :=
  rfl

theorem trans_apply (e : α ≃ β) (e' : β ≃ γ) (x : α) : e.trans e' x = e' (e x) :=
  rfl

theorem symm_apply_apply (e : α ≃ β) (x : α) : e.symm (e x) = x :=
  calc
    e.symm (e x)
    _ = e.invFun (e x) := rfl
    _ = x := by rw [e.left_inv]

theorem apply_symm_apply (e : α ≃ β) (y : β) : e (e.symm y) = y :=
  calc
    e (e.symm y)
    _ = e.toFun (e.invFun y) := rfl
    _ = y := by rw [e.right_inv]

theorem symm_symm (e : α ≃ β) : e.symm.symm = e :=
  rfl

theorem trans_refl (e : α ≃ β) : e.trans (Equiv.refl β) = e :=
  rfl

theorem refl_trans (e : α ≃ β) : (Equiv.refl α).trans e = e :=
  rfl

theorem self_trans_symm (e : α ≃ β) : e.trans e.symm = Equiv.refl α := by
  apply ext
  intro x
  rw [trans_apply]
  rw [symm_apply_apply]
  rfl

theorem symm_trans_self (e : α ≃ β) : e.symm.trans e = Equiv.refl β := by
  apply ext
  intro y
  rw [trans_apply]
  rw [apply_symm_apply]
  rfl

theorem trans_assoc {δ : Sort x} (ab : α ≃ β) (bc : β ≃ γ) (cd : γ ≃ δ) :
    (ab.trans bc).trans cd = ab.trans (bc.trans cd) :=
  rfl

protected theorem injective (e : α ≃ β) : Function.Injective e :=
  Function.LeftInverse.injective e.left_inv

protected theorem surjective (e : α ≃ β) : Function.Surjective e :=
  Function.RightInverse.surjective e.right_inv

protected theorem bijective (e : α ≃ β) : Function.Bijective e :=
  ⟨Equiv.injective e, Equiv.surjective e⟩

-- the converse: a bijective function gets an inverse, by choice (`Function.surjInv`)
noncomputable def ofBijective (f : α → β) (hf : Function.Bijective f) : α ≃ β where
  toFun := f
  invFun := Function.surjInv hf.surjective
  left_inv := Function.leftInverse_surjInv hf
  right_inv := Function.rightInverse_surjInv hf.surjective

theorem ofBijective_apply (f : α → β) (hf : Function.Bijective f) (x : α) :
    ofBijective f hf x = f x :=
  rfl

theorem ofBijective_apply_symm_apply (f : α → β) (hf : Function.Bijective f) (x : β) :
    f ((ofBijective f hf).symm x) = x :=
  sorry

theorem ofBijective_symm_apply_apply (f : α → β) (hf : Function.Bijective f) (x : α) :
    (ofBijective f hf).symm (f x) = x :=
  sorry

/-! ### Coercion -/

theorem coe_fn_mk (f : α → β) (g : β → α) (l : Function.LeftInverse g f)
    (r : Function.RightInverse g f) : (Equiv.mk f g l r : α → β) = f :=
  sorry

theorem coe_fn_injective : @Function.Injective (α ≃ β) (α → β) (λ e => e) :=
  sorry

protected theorem coe_inj {e₁ e₂ : α ≃ β} : (e₁ : α → β) = e₂ ↔ e₁ = e₂ :=
  sorry

protected theorem congr_arg {f : Equiv α β} {x x' : α} : x = x' → f x = f x' :=
  sorry

protected theorem congr_fun {f g : Equiv α β} (h : f = g) (x : α) : f x = g x :=
  sorry

theorem toFun_as_coe (e : α ≃ β) : e.toFun = e :=
  sorry

theorem coe_refl : (Equiv.refl α : α → α) = id :=
  sorry

theorem coe_trans (f : α ≃ β) (g : β ≃ γ) : (f.trans g : α → γ) = g ∘ f :=
  sorry

/-! ### Inverse -/

theorem left_inv' (e : α ≃ β) : Function.LeftInverse e.symm e :=
  sorry

theorem right_inv' (e : α ≃ β) : Function.RightInverse e.symm e :=
  sorry

theorem symm_mk (f : α → β) (g : β → α) (hl : Function.LeftInverse g f)
    (hr : Function.RightInverse g f) : (Equiv.mk f g hl hr).symm = Equiv.mk g f hr hl :=
  sorry

theorem symm_symm_apply (f : α ≃ β) (b : α) : f.symm.symm b = f b :=
  sorry

theorem refl_symm : (Equiv.refl α).symm = Equiv.refl α :=
  sorry

theorem symm_bijective : Function.Bijective (Equiv.symm : (α ≃ β) → β ≃ α) :=
  sorry

theorem leftInverse_symm (f : α ≃ β) : Function.LeftInverse f.symm f :=
  sorry

theorem rightInverse_symm (f : α ≃ β) : Function.RightInverse f.symm f :=
  sorry

theorem symm_comp_self (e : α ≃ β) : e.symm ∘ e = id :=
  sorry

theorem self_comp_symm (e : α ≃ β) : e ∘ e.symm = id :=
  sorry

theorem apply_eq_iff_eq (f : α ≃ β) {x y : α} : f x = f y ↔ x = y :=
  sorry

theorem symm_apply_eq (e : α ≃ β) {x : β} {y : α} : e.symm x = y ↔ x = e y :=
  sorry

theorem eq_symm_apply (e : α ≃ β) {x : β} {y : α} : y = e.symm x ↔ e y = x :=
  sorry

theorem apply_eq_iff_eq_symm_apply {x : α} {y : β} (f : α ≃ β) : f x = y ↔ x = f.symm y :=
  sorry

theorem symm_trans_apply (f : α ≃ β) (g : β ≃ γ) (a : γ) :
    (f.trans g).symm a = f.symm (g.symm a) :=
  sorry

theorem symm_trans (f : α ≃ β) (g : β ≃ γ) : (f.trans g).symm = g.symm.trans f.symm :=
  sorry

theorem trans_cancel_left (e : α ≃ β) (f : β ≃ γ) (g : α ≃ γ) :
    e.trans f = g ↔ f = e.symm.trans g :=
  sorry

theorem trans_cancel_right (e : α ≃ β) (f : β ≃ γ) (g : α ≃ γ) :
    e.trans f = g ↔ e = g.trans f.symm :=
  sorry

theorem trans_eq_refl_iff_eq_symm {f : α ≃ β} {g : β ≃ α} : f.trans g = Equiv.refl α ↔ f = g.symm :=
  sorry

theorem trans_eq_refl_iff_symm_eq {f : α ≃ β} {g : β ≃ α} : f.trans g = Equiv.refl α ↔ f.symm = g :=
  sorry

/-! ### Composing functions with an equivalence -/

theorem injective_comp (e : α ≃ β) (f : β → γ) :
    Function.Injective (f ∘ e) ↔ Function.Injective f :=
  sorry

theorem comp_injective (f : α → β) (e : β ≃ γ) :
    Function.Injective (e ∘ f) ↔ Function.Injective f :=
  sorry

theorem surjective_comp (e : α ≃ β) (f : β → γ) :
    Function.Surjective (f ∘ e) ↔ Function.Surjective f :=
  sorry

theorem comp_surjective (f : α → β) (e : β ≃ γ) :
    Function.Surjective (e ∘ f) ↔ Function.Surjective f :=
  sorry

theorem bijective_comp (e : α ≃ β) (f : β → γ) :
    Function.Bijective (f ∘ e) ↔ Function.Bijective f :=
  sorry

theorem comp_bijective (f : α → β) (e : β ≃ γ) :
    Function.Bijective (e ∘ f) ↔ Function.Bijective f :=
  sorry

theorem eq_comp_symm (e : α ≃ β) (f : β → γ) (g : α → γ) : f = g ∘ e.symm ↔ f ∘ e = g :=
  sorry

theorem comp_symm_eq (e : α ≃ β) (f : β → γ) (g : α → γ) : g ∘ e.symm = f ↔ g = f ∘ e :=
  sorry

theorem eq_symm_comp (e : α ≃ β) (f : γ → α) (g : γ → β) : f = e.symm ∘ g ↔ e ∘ f = g :=
  sorry

theorem symm_comp_eq (e : α ≃ β) (f : γ → α) (g : γ → β) : e.symm ∘ g = f ↔ g = e ∘ f :=
  sorry

/-! ### Transporting quantifiers and properties -/

section Congr

variable (e : α ≃ β) {p : α → Prop} {q : β → Prop}

protected theorem forall_congr_right : (∀ a, q (e a)) ↔ ∀ b, q b :=
  sorry

protected theorem forall_congr_left : (∀ a, p a) ↔ ∀ b, p (e.symm b) :=
  sorry

protected theorem exists_congr_right : (∃ a, q (e a)) ↔ ∃ b, q b :=
  sorry

protected theorem exists_congr_left : (∃ a, p a) ↔ ∃ b, p (e.symm b) :=
  sorry

end Congr

protected theorem subsingleton (e : α ≃ β) [Subsingleton β] : Subsingleton α :=
  sorry

theorem nonempty_congr (e : α ≃ β) : Nonempty α ↔ Nonempty β :=
  sorry

def ofIff {P Q : Prop} (h : P ↔ Q) : P ≃ Q :=
  sorry

/-! ### Equivalences between function spaces and equivalences -/

def arrowCongr {α₁ : Sort u} {β₁ : Sort v} {α₂ : Sort w} {β₂ : Sort x} (e₁ : α₁ ≃ α₂)
    (e₂ : β₁ ≃ β₂) : (α₁ → β₁) ≃ (α₂ → β₂) :=
  sorry

-- (Mathlib generates this with `simps`)
theorem arrowCongr_apply {α₁ : Sort u} {β₁ : Sort v} {α₂ : Sort w} {β₂ : Sort x} (e₁ : α₁ ≃ α₂)
    (e₂ : β₁ ≃ β₂) (f : α₁ → β₁) : arrowCongr e₁ e₂ f = e₂ ∘ f ∘ e₁.symm :=
  sorry

-- conjugation by `e`: `f ↦ e ∘ f ∘ e.symm`
def conj (e : α ≃ β) : (α → α) ≃ (β → β) :=
  sorry

-- (Mathlib generates this with `simps!`)
theorem conj_apply (e : α ≃ β) (f : α → α) : e.conj f = e ∘ f ∘ e.symm :=
  sorry

def equivCongr {δ : Sort x} (ab : α ≃ β) (cd : γ ≃ δ) : (α ≃ γ) ≃ (β ≃ δ) :=
  sorry

theorem equivCongr_apply_apply {δ : Sort x} (ab : α ≃ β) (cd : γ ≃ δ) (e : α ≃ γ) (x : β) :
    ab.equivCongr cd e x = cd (e (ab.symm x)) :=
  sorry

-- Mathlib: for `Type*`
def permCongr (e : α ≃ β) : Perm α ≃ Perm β :=
  sorry

theorem permCongr_apply (e : α ≃ β) (p : Perm α) (x : β) :
    e.permCongr p x = e (p (e.symm x)) :=
  sorry

end Equiv

/-! ### Equivalences of quotients

`Quot.congr` is the general one: an equivalence `e : α ≃ β` that turns `ra` into `rb` passes to
the quotients. `congrRight` is the case `e = Equiv.refl`: one type, two relations relating the
same pairs. The `Quotient` versions are the `Quot` ones for setoids. -/

variable {α : Sort u} {β : Sort v}

namespace Quot

/-- An equivalence `e : α ≃ β` with `ra a₁ a₂ ↔ rb (e a₁) (e a₂)` passes to the quotients. -/
protected def congr {ra : α → α → Prop} {rb : β → β → Prop} (e : α ≃ β)
    (eq : ∀ a₁ a₂, ra a₁ a₂ ↔ rb (e a₁) (e a₂)) : Quot ra ≃ Quot rb := by
  let toFun := Quot.map e.toFun <| λ a b => (eq a b).mp
  have eq' : ∀ ⦃a b : β⦄, rb a b → ra (e.invFun a) (e.invFun b) := by
    intro a b hr
    let x := e.invFun a
    let y := e.invFun b
    rw [eq x y]
    rw [e.right_inv, e.right_inv]
    exact hr
  let invFun := Quot.map e.invFun eq'
  have left : Function.LeftInverse invFun toFun := by
    intro qα
    let ⟨x, hx⟩ := Quot.exists_rep qα
    subst hx
    show Quot.mk ra (e.invFun (e x)) = Quot.mk ra x
    rw [e.left_inv]
  have right : Function.LeftInverse toFun invFun := by
    intro qβ
    let ⟨y, hy⟩ := Quot.exists_rep qβ
    subst hy
    show Quot.mk rb (e.toFun (e.invFun y)) = Quot.mk rb y
    rw [e.right_inv]
  apply Equiv.mk toFun invFun left right

theorem congr_mk {ra : α → α → Prop} {rb : β → β → Prop} (e : α ≃ β)
    (eq : ∀ a₁ a₂ : α, ra a₁ a₂ ↔ rb (e a₁) (e a₂)) (a : α) :
    Quot.congr e eq (Quot.mk ra a) = Quot.mk rb (e a) :=
  rfl

/-- Two relations on `α` relating the same pairs have the same quotient. -/
protected def congrRight {r r' : α → α → Prop} (eq : ∀ a₁ a₂, r a₁ a₂ ↔ r' a₁ a₂) :
    Quot r ≃ Quot r' :=
  Quot.congr (Equiv.refl α) eq

/-- `e : α ≃ β` carries `r` over to `β`, and the quotients are equivalent. -/
protected def congrLeft {r : α → α → Prop} (e : α ≃ β) :
    Quot r ≃ Quot (λ b b' => r (e.symm b) (e.symm b')) := by
  apply Quot.congr e
  intro a b
  repeat rw [Equiv.symm_apply_apply]

end Quot

namespace Quotient

protected def congr {ra : Setoid α} {rb : Setoid β} (e : α ≃ β)
    (eq : ∀ a₁ a₂, ra a₁ a₂ ↔ rb (e a₁) (e a₂)) : Quotient ra ≃ Quotient rb :=
  Quot.congr e eq

theorem congr_mk {ra : Setoid α} {rb : Setoid β} (e : α ≃ β)
    (eq : ∀ a₁ a₂ : α, ra a₁ a₂ ↔ rb (e a₁) (e a₂)) (a : α) :
    Quotient.congr e eq (Quotient.mk ra a) = Quotient.mk rb (e a) :=
  rfl

protected def congrRight {r r' : Setoid α} (eq : ∀ a₁ a₂, r a₁ a₂ ↔ r' a₁ a₂) :
    Quotient r ≃ Quotient r' :=
  Quot.congrRight eq

end Quotient

end My
