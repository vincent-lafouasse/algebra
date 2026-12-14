import Core.Order.Monotone.Defs
import Core.Order.Basic
import Core.Logic.Equiv
import Core.Data.Set
import Core.Order.Max

/-! # Order isomorphisms, order homs

Mathlib: `Mathlib/Order/Hom/Basic.lean`. The order on subtypes is in `Order/Basic`, `Set.Ici` and
`Set.Icc` in `Order/Interval/Set/Defs`.

An order isomorphism `α ≃o β` is a bijection with `e a ≤ e b ↔ a ≤ b`. Mathlib defines it
as `RelIso (· ≤ ·) (· ≤ ·)`, a bijection preserving any relation; here it is its own
structure, extending `α ≃ β` (not in Mathlib), with Mathlib's field name `map_rel_iff'`.

An order hom `α →o β` is a monotone map, bundled with its proof (Mathlib's `OrderHom`).

Not here: `OrderEmbedding` (`↪o`), `OrderHomClass`/`OrderIsoClass`, the `Prod`, `Pi`, `OrderDual`
and `curry` constructions, `OrderHom.const`, and the `PartialOrder (α →o β)` instance. -/

universe u v w x

namespace My

/-! ### Order isomorphisms -/

structure OrderIso (α : Type u) (β : Type v) [LE α] [LE β] extends α ≃ β where
  map_rel_iff' : ∀ {a b : α}, toFun a ≤ toFun b ↔ a ≤ b

infixl:25 " ≃o " => OrderIso

namespace OrderIso

variable {α : Type u} {β : Type v} [LE α] [LE β]

instance : CoeFun (α ≃o β) (λ _ => α → β) :=
  sorry

theorem le_iff_le (e : α ≃o β) {x y : α} : e x ≤ e y ↔ x ≤ y :=
  sorry

theorem toFun_eq_coe {f : α ≃o β} : f.toFun = f :=
  sorry

theorem coe_toEquiv (e : α ≃o β) : (e.toEquiv : α → β) = e :=
  sorry

theorem ext {f g : α ≃o β} (h : (f : α → β) = g) : f = g :=
  sorry

protected theorem bijective (e : α ≃o β) : Function.Bijective e :=
  sorry

protected theorem injective (e : α ≃o β) : Function.Injective e :=
  sorry

protected theorem surjective (e : α ≃o β) : Function.Surjective e :=
  sorry

theorem apply_eq_iff_eq (e : α ≃o β) {x y : α} : e x = e y ↔ x = y :=
  sorry

/-! #### Identity, inverse, composition -/

def refl (α : Type u) [LE α] : α ≃o α :=
  sorry

theorem coe_refl : (refl α : α → α) = id :=
  sorry

theorem refl_apply (x : α) : refl α x = x :=
  sorry

theorem refl_toEquiv : (refl α).toEquiv = Equiv.refl α :=
  sorry

def symm (e : α ≃o β) : β ≃o α :=
  sorry

theorem apply_symm_apply (e : α ≃o β) (x : β) : e (e.symm x) = x :=
  sorry

theorem symm_apply_apply (e : α ≃o β) (x : α) : e.symm (e x) = x :=
  sorry

theorem symm_refl (α : Type u) [LE α] : (refl α).symm = refl α :=
  sorry

theorem symm_apply_eq (e : α ≃o β) {x : α} {y : β} : e.symm y = x ↔ y = e x :=
  sorry

theorem eq_symm_apply (e : α ≃o β) {x : α} {y : β} : x = e.symm y ↔ e x = y :=
  sorry

theorem apply_eq_iff_eq_symm_apply (e : α ≃o β) (x : α) (y : β) : e x = y ↔ x = e.symm y :=
  sorry

theorem symm_symm (e : α ≃o β) : e.symm.symm = e :=
  sorry

theorem symm_injective : Function.Injective (symm : α ≃o β → β ≃o α) :=
  sorry

theorem toEquiv_symm (e : α ≃o β) : e.symm.toEquiv = e.toEquiv.symm :=
  sorry

theorem coe_symm_toEquiv (e : α ≃o β) : (e.toEquiv.symm : β → α) = e.symm :=
  sorry

theorem le_symm_apply (e : α ≃o β) {x : α} {y : β} : x ≤ e.symm y ↔ e x ≤ y :=
  sorry

theorem symm_apply_le (e : α ≃o β) {x : α} {y : β} : e.symm y ≤ x ↔ y ≤ e x :=
  sorry

section trans

variable {γ : Type w} {δ : Type x} [LE γ] [LE δ]

def trans (e : α ≃o β) (e' : β ≃o γ) : α ≃o γ :=
  sorry

theorem coe_trans (e : α ≃o β) (e' : β ≃o γ) : (e.trans e' : α → γ) = e' ∘ e :=
  sorry

theorem trans_apply (e : α ≃o β) (e' : β ≃o γ) (x : α) : e.trans e' x = e' (e x) :=
  sorry

theorem toEquiv_trans (e : α ≃o β) (e' : β ≃o γ) :
    (e.trans e').toEquiv = e.toEquiv.trans e'.toEquiv :=
  sorry

theorem refl_trans (e : α ≃o β) : (refl α).trans e = e :=
  sorry

theorem trans_refl (e : α ≃o β) : e.trans (refl β) = e :=
  sorry

theorem symm_trans_apply (e₁ : α ≃o β) (e₂ : β ≃o γ) (c : γ) :
    (e₁.trans e₂).symm c = e₁.symm (e₂.symm c) :=
  sorry

theorem symm_trans (e₁ : α ≃o β) (e₂ : β ≃o γ) : (e₁.trans e₂).symm = e₂.symm.trans e₁.symm :=
  sorry

theorem self_trans_symm (e : α ≃o β) : e.trans e.symm = OrderIso.refl α :=
  sorry

theorem symm_trans_self (e : α ≃o β) : e.symm.trans e = OrderIso.refl β :=
  sorry

theorem trans_assoc (f : α ≃o β) (g : β ≃o γ) (h : γ ≃o δ) :
    (f.trans g).trans h = f.trans (g.trans h) :=
  sorry

end trans

end OrderIso

namespace OrderIso

variable {α : Type u} {β : Type v} [Preorder α] [Preorder β]

protected theorem monotone (e : α ≃o β) : Monotone e :=
  sorry

protected theorem strictMono (e : α ≃o β) : StrictMono e :=
  sorry

theorem lt_iff_lt (e : α ≃o β) {x y : α} : e x < e y ↔ x < y :=
  sorry

theorem lt_symm_apply (e : α ≃o β) {x : α} {y : β} : x < e.symm y ↔ e x < y :=
  sorry

theorem isMax_apply (f : α ≃o β) {x : α} : IsMax (f x) ↔ IsMax x :=
  sorry

theorem isMin_apply (f : α ≃o β) {x : α} : IsMin (f x) ↔ IsMin x :=
  sorry

end OrderIso

/-! ### Monotone maps, bundled -/

structure OrderHom (α : Type u) (β : Type v) [Preorder α] [Preorder β] where
  toFun : α → β
  monotone' : Monotone toFun

infixr:25 " →o " => OrderHom

namespace OrderHom

variable {α : Type u} {β : Type v} [Preorder α] [Preorder β]

instance : CoeFun (α →o β) (λ _ => α → β) :=
  sorry

theorem coe_mk (f : α → β) (hf : Monotone f) : ((⟨f, hf⟩ : α →o β) : α → β) = f :=
  sorry

protected theorem monotone (f : α →o β) : Monotone f :=
  sorry

theorem ext (f g : α →o β) (h : (f : α → β) = g) : f = g :=
  sorry

theorem toFun_eq_coe (f : α →o β) : f.toFun = f :=
  sorry

protected theorem mono (f : α →o β) : Monotone f :=
  sorry

protected def copy (f : α →o β) (f' : α → β) (h : f' = f) : α →o β :=
  sorry

theorem coe_copy (f : α →o β) (f' : α → β) (h : f' = f) : (f.copy f' h : α → β) = f' :=
  sorry

theorem copy_eq (f : α →o β) (f' : α → β) (h : f' = f) : f.copy f' h = f :=
  sorry

/-! #### Pointwise order -/

-- Mathlib: `Preorder.lift` along the coercion
instance : Preorder (α →o β) :=
  sorry

-- (not in Mathlib, where the instance unfolds)
theorem le_def {f g : α →o β} : f ≤ g ↔ ∀ x, f x ≤ g x :=
  sorry

theorem apply_mono {f g : α →o β} {x y : α} (h₁ : f ≤ g) (h₂ : x ≤ y) : f x ≤ g y :=
  sorry

/-! #### Identity and composition -/

section comp

variable {γ : Type w} {δ : Type x} [Preorder γ] [Preorder δ]

def id : α →o α :=
  sorry

def comp (g : β →o γ) (f : α →o β) : α →o γ :=
  sorry

-- (Mathlib: generated by `simps`)
theorem comp_coe (g : β →o γ) (f : α →o β) : (g.comp f : α → γ) = g ∘ f :=
  sorry

theorem comp_mono ⦃g₁ g₂ : β →o γ⦄ (hg : g₁ ≤ g₂) ⦃f₁ f₂ : α →o β⦄ (hf : f₁ ≤ f₂) :
    g₁.comp f₁ ≤ g₂.comp f₂ :=
  sorry

theorem comp_id (f : α →o β) : comp f id = f :=
  sorry

theorem id_comp (f : α →o β) : comp id f = f :=
  sorry

theorem comp_assoc (f : γ →o δ) (g : β →o γ) (h : α →o β) :
    (f.comp g).comp h = f.comp (g.comp h) :=
  sorry

end comp

end OrderHom

-- (Mathlib: generated by `simps`; stated outside the namespace, where `id` is the function)
theorem OrderHom.id_coe {α : Type u} [Preorder α] : (OrderHom.id : α →o α) = (id : α → α) :=
  sorry

namespace OrderIso

variable {α : Type u} {β : Type v} [Preorder α] [Preorder β]

def toOrderHom (e : α ≃o β) : α →o β :=
  sorry

theorem coe_toOrderHom (e : α ≃o β) : (e.toOrderHom : α → β) = e :=
  sorry

def ofHomInv (f : α →o β) (g : β →o α) (h₁ : f.comp g = .id) (h₂ : g.comp f = .id) : α ≃o β :=
  sorry

end OrderIso

end My
