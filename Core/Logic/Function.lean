import Base
import Core.Basic.ExistsUnique

/-! # Functions

Mathlib: `Mathlib/Logic/Function/Defs.lean`, `Mathlib/Logic/Function/Basic.lean`.

Core Lean already has `Function.Injective`, `Function.Surjective`, `Function.LeftInverse`,
`Function.RightInverse`, `Function.HasLeftInverse`, `Function.HasRightInverse`.
`Function.RightInverse g f` means `∀ y, f (g y) = y`: `g` is a right inverse *of `f`*.

Not here: `Function.update`, `Function.extend`, `Injective2`, `IsPartialInv`, the `Pi`/`Prod`
maps, Cantor's theorem, and the lemmas that need `Nontrivial`. -/

universe u v w x

namespace My

namespace Function

variable {α : Sort u} {β : Sort v} {γ : Sort w}

def swap {φ : α → β → Sort w} (f : ∀ x y, φ x y) : ∀ y x, φ x y := λ y x => f x y

theorem swap_def {φ : α → β → Sort w} (f : ∀ x y, φ x y) : swap f = λ y x => f x y :=
  rfl

def Bijective (f : α → β) : Prop :=
  Function.Injective f ∧ Function.Surjective f

theorem Bijective.injective {f : α → β} (hf : Bijective f) : Function.Injective f :=
  And.left hf

theorem Bijective.surjective {f : α → β} (hf : Bijective f) : Function.Surjective f :=
  And.right hf

-- (not in Mathlib: there, `Bijective` unfolds by `Iff.rfl`)
theorem bijective_iff (f : α → β) : Bijective f ↔ Function.Injective f ∧ Function.Surjective f :=
  Iff.rfl

/-! ### Composition and identity -/

-- (Mathlib: `Mathlib/Logic/Function/Defs.lean`)
theorem comp_assoc {δ : Sort x} (f : γ → δ) (g : β → γ) (h : α → β) : (f ∘ g) ∘ h = f ∘ g ∘ h :=
  rfl

theorem Injective.comp {g : β → γ} {f : α → β} (hg : Function.Injective g)
    (hf : Function.Injective f) : Function.Injective (g ∘ f) := λ _ _ hgf => hf (hg hgf)

theorem Surjective.comp {g : β → γ} {f : α → β} (hg : Function.Surjective g)
    (hf : Function.Surjective f) : Function.Surjective (g ∘ f) := by
  intro (c : γ)
  obtain ⟨b, hb⟩ := hg c
  obtain ⟨a, ha⟩ := hf b
  refine ⟨a, ?_⟩
  rw [← hb, ← ha]
  rfl

theorem Bijective.comp {g : β → γ} {f : α → β} (hg : Bijective g) (hf : Bijective f) :
    Bijective (g ∘ f) :=
  ⟨Injective.comp hg.injective hf.injective, Surjective.comp hg.surjective hf.surjective⟩

theorem bijective_id : Bijective (@id α) :=
  have is_inj : Function.Injective (@id α) := λ _ _ h => h
  have is_surj : Function.Surjective (@id α) := λ a => ⟨a, rfl⟩
  ⟨is_inj, is_surj⟩

-- if f ∘ g is injective, the inner g is; if f ∘ g is surjective, the outer f is
theorem Injective.of_comp {f : α → β} {g : γ → α} (I : Function.Injective (f ∘ g)) :
    Function.Injective g := λ _ _ h => I (congrArg f h)

theorem Surjective.of_comp {f : α → β} {g : γ → α} (S : Function.Surjective (f ∘ g)) :
    Function.Surjective f := by
  intro b
  obtain ⟨a, ha⟩ := S b
  exact ⟨g a, ha⟩

-- a left inverse makes f injective, a right inverse makes it surjective (core has both)
theorem LeftInverse.injective {g : β → α} {f : α → β} (h : Function.LeftInverse g f) :
    Function.Injective f := by
  intro a b he
  replace he := congrArg g he
  rw [h a, h b] at he
  exact he

theorem RightInverse.surjective {f : α → β} {g : β → α} (h : Function.RightInverse g f) :
    Function.Surjective f := λ b => ⟨g b, h b⟩

-- a left inverse and a right inverse of the same function are equal
-- (Mathlib: `Mathlib/Logic/Function/Basic.lean`)
theorem LeftInverse.eq_rightInverse {f : α → β} {g₁ g₂ : β → α} (h₁ : Function.LeftInverse g₁ f)
    (h₂ : Function.RightInverse g₂ f) : g₁ = g₂ :=
  have h₁ : g₁ ∘ f = @id α := Function.LeftInverse.id h₁
  have h₂ : f ∘ g₂ = @id β := Function.RightInverse.id h₂
  calc
    g₁
    _ = g₁ ∘ @id β := Eq.symm (Function.comp_id g₁)
    _ = g₁ ∘ (f ∘ g₂) := by rw [h₂]
    _ = (g₁ ∘ f) ∘ g₂ := by rw [comp_assoc]
    _ = (@id α) ∘ g₂ := by rw [h₁]
    _ = g₂ := Function.id_comp g₂

/-! ### Involutions

`f : α → α` is an involution if doing it twice does nothing: `f (f x) = x`. Example: `x ↦ x⁻¹`
in a group (`inv_involutive`). An involution is its own inverse on both sides, so everything
below follows from `leftInverse`, `rightInverse` and the two lemmas just above. -/

-- (Mathlib: `Mathlib/Logic/Function/Basic.lean`)
def Involutive {α : Sort u} (f : α → α) : Prop :=
  ∀ x, f (f x) = x

namespace Involutive

variable {f : α → α} (h : Involutive f)

include h

theorem comp_self : f ∘ f = id :=
  funext h

protected theorem leftInverse : Function.LeftInverse f f :=
  h

protected theorem rightInverse : Function.RightInverse f f :=
  h

protected theorem injective : Function.Injective f :=
  h.leftInverse.injective

protected theorem surjective : Function.Surjective f :=
  h.rightInverse.surjective

protected theorem bijective : Bijective f :=
  And.intro h.injective h.surjective

-- an involution moves across `=` (compare `Function.Injective.eq_iff`)
protected theorem eq_iff {x y : α} : f x = y ↔ x = f y := by
  apply Iff.intro
  · intro h'
    subst h'
    exact Eq.symm (h x)
  · intro h'
    subst h'
    exact h y

end Involutive

-- (not in Mathlib; the closest is `not_injective_iff`)
-- the ← direction needs classical logic: `Classical.byContradiction`
theorem injective_iff_ne (f : α → β) : Function.Injective f ↔ ∀ a b : α, a ≠ b → f a ≠ f b := by
  refine ⟨λ h_inj _ _ hne hfne => hne (h_inj hfne), ?_⟩
  intro h a b hfeq
  refine Classical.byContradiction ?_
  intro hne
  exact (h a b hne) hfeq

/-! ### Inverses by choice -/

-- a right inverse of a surjective function, picked by choice
noncomputable def surjInv {f : α → β} (h : Function.Surjective f) (b : β) : α :=
  Classical.choose (h b)

theorem surjInv_eq {f : α → β} (h : Function.Surjective f) (b : β) : f (surjInv h b) = b :=
  Classical.choose_spec (h b)

theorem rightInverse_surjInv {f : α → β} (hf : Function.Surjective f) :
    Function.RightInverse (surjInv hf) f := λ b => surjInv_eq hf b

theorem leftInverse_surjInv {f : α → β} (hf : Bijective f) :
    Function.LeftInverse (surjInv hf.surjective) f := by
  intro a
  let b := surjInv hf.surjective (f a)
  have hfeq : f b = f a := surjInv_eq hf.surjective (f a)
  exact hf.injective hfeq

-- an inverse of *any* f: a preimage of y if there is one, an arbitrary element if not
open Classical in
noncomputable def invFun [Nonempty α] (f : α → β) : β → α := λ b =>
  if has_preimage : ∃ a, f a = b then Classical.choose has_preimage
  else Classical.choice ‹Nonempty α›

-- the only interface lemma that looks inside `invFun`
theorem invFun_eq [Nonempty α] {f : α → β} {b : β} (h : ∃ a, f a = b) : f (invFun f b) = b := by
  unfold invFun
  rw [dite_eq_left h]
  exact Classical.choose_spec h

theorem leftInverse_invFun [Nonempty α] {f : α → β} (hf : Function.Injective f) :
    Function.LeftInverse (invFun f) f := by
  intro a
  let b := invFun f (f a)
  have hfeq : f b = f a := invFun_eq ⟨a, rfl⟩
  exact hf hfeq

theorem rightInverse_invFun [Nonempty α] {f : α → β} (hf : Function.Surjective f) :
    Function.RightInverse (invFun f) f := λ b => invFun_eq (hf b)

-- `Nonempty α` is needed: if α is empty and β isn't, there is no `β → α` at all
theorem injective_iff_hasLeftInverse [Nonempty α] {f : α → β} :
    Function.Injective f ↔ Function.HasLeftInverse f := by
  have mp : Function.Injective f → Function.HasLeftInverse f := λ h_inj =>
    ⟨invFun f, leftInverse_invFun h_inj⟩
  refine ⟨mp, ?_⟩
  rintro ⟨f_inv, hf_inv⟩
  exact LeftInverse.injective hf_inv

theorem surjective_iff_hasRightInverse {f : α → β} :
    Function.Surjective f ↔ Function.HasRightInverse f := by
  have mp : Function.Surjective f → Function.HasRightInverse f := λ h_surj =>
    ⟨surjInv h_surj, surjInv_eq h_surj⟩
  refine ⟨mp, ?_⟩
  rintro ⟨f_inv, hf_inv⟩
  exact RightInverse.surjective hf_inv

theorem bijective_iff_has_inverse {f : α → β} :
    Bijective f ↔ ∃ g : β → α, Function.LeftInverse g f ∧ Function.RightInverse g f := by
  constructor
  · intro h_bij
    refine ⟨surjInv h_bij.surjective, ?_⟩
    have h_left := leftInverse_surjInv h_bij
    have h_right := rightInverse_surjInv h_bij.surjective
    exact ⟨h_left, h_right⟩
  · intro ⟨f_inv, h_left, h_right⟩
    have h_inj := LeftInverse.injective h_left
    have h_surj := RightInverse.surjective h_right
    exact ⟨h_inj, h_surj⟩

/-! ### Inverses -/

section Inverses

variable {f : α → β} {g : β → α}

theorem LeftInverse.eq (h : Function.LeftInverse g f) (x : α) : g (f x) = x :=
  sorry

theorem RightInverse.eq (h : Function.RightInverse g f) (x : β) : f (g x) = x :=
  sorry

theorem LeftInverse.comp_eq_id {f : α → β} {g : β → α} (h : Function.LeftInverse f g) :
    f ∘ g = id :=
  sorry

theorem leftInverse_iff_comp {f : α → β} {g : β → α} : Function.LeftInverse f g ↔ f ∘ g = id :=
  sorry

theorem RightInverse.comp_eq_id {f : α → β} {g : β → α} (h : Function.RightInverse f g) :
    g ∘ f = id :=
  sorry

theorem rightInverse_iff_comp {f : α → β} {g : β → α} : Function.RightInverse f g ↔ g ∘ f = id :=
  sorry

theorem LeftInverse.comp {f : α → β} {g : β → α} {h : β → γ} {i : γ → β}
    (hf : Function.LeftInverse f g) (hh : Function.LeftInverse h i) :
    Function.LeftInverse (h ∘ f) (g ∘ i) :=
  sorry

theorem RightInverse.comp {f : α → β} {g : β → α} {h : β → γ} {i : γ → β}
    (hf : Function.RightInverse f g) (hh : Function.RightInverse h i) :
    Function.RightInverse (h ∘ f) (g ∘ i) :=
  sorry

theorem LeftInverse.rightInverse (h : Function.LeftInverse g f) : Function.RightInverse f g :=
  sorry

theorem RightInverse.leftInverse (h : Function.RightInverse g f) : Function.LeftInverse f g :=
  sorry

theorem LeftInverse.surjective {f : α → β} {g : β → α} (h : Function.LeftInverse f g) :
    Function.Surjective f := λ y => Exists.intro (g y) (h y)

theorem RightInverse.injective {f : α → β} {g : β → α} (h : Function.RightInverse f g) :
    Function.Injective f :=
  sorry

theorem LeftInverse.rightInverse_of_injective {f : α → β} {g : β → α} (h : Function.LeftInverse f g)
    (hf : Function.Injective f) : Function.RightInverse f g :=
  sorry

theorem LeftInverse.rightInverse_of_surjective {f : α → β} {g : β → α}
    (h : Function.LeftInverse f g) (hg : Function.Surjective g) : Function.RightInverse f g :=
  sorry

theorem RightInverse.leftInverse_of_surjective {f : α → β} {g : β → α} :
    Function.RightInverse f g → Function.Surjective f → Function.LeftInverse f g :=
  sorry

theorem RightInverse.leftInverse_of_injective {f : α → β} {g : β → α} :
    Function.RightInverse f g → Function.Injective g → Function.LeftInverse f g :=
  sorry

end Inverses

/-! ### Composition -/

section Comp

variable {f : α → β}

theorem Injective.of_comp_iff (hf : Function.Injective f) (g : γ → α) :
    Function.Injective (f ∘ g) ↔ Function.Injective g :=
  sorry

theorem Injective.of_comp_iff' (f : α → β) {g : γ → α} (hg : Bijective g) :
    Function.Injective (f ∘ g) ↔ Function.Injective f :=
  sorry

theorem Injective.of_comp_right {g : γ → α} (I : Function.Injective (f ∘ g))
    (hg : Function.Surjective g) : Function.Injective f :=
  sorry

theorem Surjective.of_comp_iff (f : α → β) {g : γ → α} (hg : Function.Surjective g) :
    Function.Surjective (f ∘ g) ↔ Function.Surjective f :=
  sorry

theorem Surjective.of_comp_iff' (hf : Bijective f) (g : γ → α) :
    Function.Surjective (f ∘ g) ↔ Function.Surjective g :=
  sorry

theorem Surjective.of_comp_left {g : γ → α} (S : Function.Surjective (f ∘ g))
    (hf : Function.Injective f) : Function.Surjective g :=
  sorry

theorem Bijective.of_comp_iff (f : α → β) {g : γ → α} (hg : Bijective g) :
    Bijective (f ∘ g) ↔ Bijective f :=
  sorry

theorem Bijective.of_comp_iff' {f : α → β} (hf : Bijective f) (g : γ → α) :
    Bijective (f ∘ g) ↔ Bijective g :=
  sorry

theorem Bijective.of_comp_left {f : α → β} {g : γ → α} (hfg : Bijective (f ∘ g))
    (hf : Function.Injective f) : Bijective g :=
  sorry

protected theorem Surjective.forall (hf : Function.Surjective f) {p : β → Prop} :
    (∀ y, p y) ↔ ∀ x, p (f x) :=
  sorry

protected theorem Surjective.forall₂ (hf : Function.Surjective f) {p : β → β → Prop} :
    (∀ y₁ y₂, p y₁ y₂) ↔ ∀ x₁ x₂, p (f x₁) (f x₂) :=
  sorry

protected theorem Surjective.exists (hf : Function.Surjective f) {p : β → Prop} :
    (∃ y, p y) ↔ ∃ x, p (f x) :=
  sorry

protected theorem Surjective.exists₂ (hf : Function.Surjective f) {p : β → β → Prop} :
    (∃ y₁ y₂, p y₁ y₂) ↔ ∃ x₁ x₂, p (f x₁) (f x₂) :=
  sorry

theorem Surjective.injective_comp_right (hf : Function.Surjective f) :
    Function.Injective λ g : β → γ => g ∘ f :=
  sorry

protected theorem Surjective.right_cancellable (hf : Function.Surjective f) {g₁ g₂ : β → γ} :
    g₁ ∘ f = g₂ ∘ f ↔ g₁ = g₂ :=
  sorry

theorem Injective.surjective_comp_right [Nonempty γ] (hf : Function.Injective f) :
    Function.Surjective λ g : β → γ => g ∘ f :=
  sorry

theorem Injective.comp_left {g : β → γ} (hg : Function.Injective g) :
    Function.Injective (g ∘ · : (α → β) → α → γ) :=
  sorry

theorem injective_comp_left_iff [Nonempty α] {g : β → γ} :
    Function.Injective (g ∘ · : (α → β) → α → γ) ↔ Function.Injective g :=
  sorry

theorem Surjective.comp_left {g : β → γ} (hg : Function.Surjective g) :
    Function.Surjective (g ∘ · : (α → β) → α → γ) :=
  sorry

theorem surjective_comp_left_iff [Nonempty α] {g : β → γ} :
    Function.Surjective (g ∘ · : (α → β) → α → γ) ↔ Function.Surjective g :=
  sorry

theorem Bijective.comp_left {g : β → γ} (hg : Bijective g) : Bijective (g ∘ · : (α → β) → α → γ) :=
  sorry

theorem Bijective.comp_right (hf : Bijective f) : Bijective λ g : β → γ => g ∘ f :=
  sorry

end Comp

/-! ### Particular functions -/

section Particular

variable {f : α → β}

theorem injective_of_subsingleton [Subsingleton α] (f : α → β) : Function.Injective f :=
  sorry

theorem bijective_of_subsingleton [Subsingleton α] (f : α → α) : Bijective f :=
  sorry

theorem surjective_to_subsingleton [Nonempty α] [Subsingleton β] (f : α → β) :
    Function.Surjective f :=
  sorry

theorem not_injective_iff : ¬Function.Injective f ↔ ∃ a b, f a = f b ∧ a ≠ b :=
  sorry

theorem ne_iff {β : α → Sort v} {f₁ f₂ : ∀ a, β a} : f₁ ≠ f₂ ↔ ∃ a, f₁ a ≠ f₂ a :=
  sorry

theorem const_injective [Nonempty α] : Function.Injective (Function.const α : β → α → β) :=
  sorry

theorem const_inj [Nonempty α] {y₁ y₂ : β} : Function.const α y₁ = Function.const α y₂ ↔ y₁ = y₂ :=
  sorry

theorem Injective.existsUnique_iff_exists (hf : Function.Injective f) {b : β} :
    (∃! a, f a = b) ↔ ∃ a, f a = b :=
  sorry

theorem bijective_iff_existsUnique (f : α → β) : Bijective f ↔ ∀ b : β, ∃! a : α, f a = b :=
  sorry

protected theorem Bijective.existsUnique {f : α → β} (hf : Bijective f) (b : β) :
    ∃! a : α, f a = b :=
  sorry

theorem Bijective.existsUnique_iff {f : α → β} (hf : Bijective f) {p : β → Prop} :
    (∃! y, p y) ↔ ∃! x, p (f x) :=
  sorry

theorem Involutive.leftInverse_iff {f : α → α} (hf : Involutive f) {g : α → α} :
    Function.LeftInverse g f ↔ g = f :=
  sorry

end Particular

/-! ### More on `surjInv` and `invFun` -/

section More

variable {f : α → β}

theorem comp_surjInv (hf : Function.Surjective f) : f ∘ surjInv hf = id :=
  sorry

theorem injective_surjInv (h : Function.Surjective f) : Function.Injective (surjInv h) :=
  sorry

theorem invFun_comp [Nonempty α] (hf : Function.Injective f) : invFun f ∘ f = id :=
  sorry

theorem invFun_surjective [Nonempty α] (hf : Function.Injective f) :
    Function.Surjective (invFun f) :=
  sorry

theorem invFun_eq_of_injective_of_rightInverse [Nonempty α] {g : β → α} (hf : Function.Injective f)
    (hg : Function.RightInverse g f) : invFun f = g :=
  sorry

theorem Injective.hasLeftInverse [Nonempty α] (hf : Function.Injective f) :
    Function.HasLeftInverse f :=
  sorry

theorem Surjective.hasRightInverse (hf : Function.Surjective f) : Function.HasRightInverse f :=
  sorry

end More

end Function

end My
