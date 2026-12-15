import Core.Data.Set.Image
import Core.Logic.Equiv

/-! # Functions between sets

Mathlib: `Mathlib/Data/Set/Function.lean`.

`Function.Injective f` speaks about all of `α`. Often only part of it matters: `f` sends
`s` into `t`, is injective on `s`, hits all of `t`. These are the "`On`" versions:

- `MapsTo f s t`: `f` sends `s` into `t`;
- `InjOn f s`: `f` is injective on `s`;
- `SurjOn f s t`: every point of `t` is `f x` for some `x ∈ s`;
- `BijOn f s t`: all three, a bijection from `s` onto `t`;
- `EqOn f g s`: `f` and `g` agree on `s`;
- `LeftInvOn g f s`, `InvOn g f s t`: inverses on sets.

`f` stays a function on all of `α`; nothing is restricted until `MapsTo.restrict`, which
turns a `MapsTo` into a genuine function `↥s → ↥t`. With that, `BijOn f s t` gives
`↥s ≃ ↥t`: how a bijection between sets becomes a bijection between types. -/

universe u v w

namespace My

namespace Set

variable {α : Type u} {β : Type v} {γ : Type w}

-- (Mathlib: `Data/Set/Operations.lean`)
def MapsTo (f : α → β) (s : Set α) (t : Set β) : Prop :=
  ∀ ⦃x⦄, x ∈ s → f x ∈ t

-- (Mathlib: `Data/Set/Operations.lean`)
def InjOn (f : α → β) (s : Set α) : Prop :=
  ∀ ⦃a₁⦄, a₁ ∈ s → ∀ ⦃a₂⦄, a₂ ∈ s → f a₁ = f a₂ → a₁ = a₂

-- (Mathlib: `Data/Set/Operations.lean`)
def SurjOn (f : α → β) (s : Set α) (t : Set β) : Prop :=
  t ⊆ f '' s

-- (Mathlib: `Data/Set/Operations.lean`)
def BijOn (f : α → β) (s : Set α) (t : Set β) : Prop :=
  MapsTo f s t ∧ InjOn f s ∧ SurjOn f s t

-- (Mathlib: `Data/Set/Operations.lean`)
def EqOn (f₁ f₂ : α → β) (s : Set α) : Prop :=
  ∀ ⦃x⦄, x ∈ s → f₁ x = f₂ x

-- `f'` undoes `f` on `s`
-- (Mathlib: `Data/Set/Operations.lean`)
def LeftInvOn (f' : β → α) (f : α → β) (s : Set α) : Prop :=
  ∀ ⦃x⦄, x ∈ s → f' (f x) = x

-- `f'` is undone by `f` on `t`
-- (Mathlib: `Data/Set/Operations.lean`)
abbrev RightInvOn (f' : β → α) (f : α → β) (t : Set β) : Prop :=
  LeftInvOn f f' t

-- (Mathlib: `Data/Set/Operations.lean`)
def InvOn (g : β → α) (f : α → β) (s : Set α) (t : Set β) : Prop :=
  LeftInvOn g f s ∧ RightInvOn g f t

/-! ### `MapsTo` -/

-- (Mathlib: `Data/Set/Operations.lean`)
theorem mapsTo_image (f : α → β) (s : Set α) : MapsTo f s (f '' s) :=
  sorry

-- (Mathlib: `Data/Set/Operations.lean`)
theorem mapsTo_preimage (f : α → β) (t : Set β) : MapsTo f (f ⁻¹' t) t :=
  sorry

theorem mapsTo_iff_subset_preimage {f : α → β} {s : Set α} {t : Set β} :
    MapsTo f s t ↔ s ⊆ f ⁻¹' t :=
  sorry

theorem MapsTo.comp {g : β → γ} {f : α → β} {s : Set α} {t : Set β} {p : Set γ} (hg : MapsTo g t p)
    (hf : MapsTo f s t) : MapsTo (g ∘ f) s p :=
  sorry

/-- `f`, seen as a function `↥s → ↥t`. -/
-- (Mathlib: `Data/Set/Operations.lean`)
def MapsTo.restrict (f : α → β) (s : Set α) (t : Set β) (h : MapsTo f s t) : s → t := λ x =>
  ⟨f x.val, h x.property⟩

-- (Mathlib: `MapsTo.val_restrict_apply`)
-- (Mathlib: `Data/Set/Restrict.lean`)
theorem MapsTo.val_restrict_apply {f : α → β} {s : Set α} {t : Set β} (h : MapsTo f s t) (x : s) :
    (MapsTo.restrict f s t h x).val = f x.val :=
  sorry

/-! ### `InjOn` -/

-- injective on a set, then on any smaller one
theorem InjOn.mono {f : α → β} {s₁ s₂ : Set α} (h : s₁ ⊆ s₂) (ht : InjOn f s₂) : InjOn f s₁ :=
  sorry

theorem injOn_univ {f : α → β} : InjOn f univ ↔ Function.Injective f :=
  sorry

theorem InjOn.comp {g : β → γ} {f : α → β} {s : Set α} {t : Set β} (hg : InjOn g t) (hf : InjOn f s)
    (h : MapsTo f s t) : InjOn (g ∘ f) s :=
  sorry

-- a left inverse on `s` makes `f` injective on `s` (compare `LeftInverse.injective`)
theorem LeftInvOn.injOn {f' : β → α} {f : α → β} {s : Set α} (h : LeftInvOn f' f s) : InjOn f s :=
  sorry

/-! ### `SurjOn` -/

theorem surjOn_univ {f : α → β} : SurjOn f univ univ ↔ Function.Surjective f :=
  sorry

theorem SurjOn.comp {g : β → γ} {f : α → β} {s : Set α} {t : Set β} {p : Set γ} (hg : SurjOn g t p)
    (hf : SurjOn f s t) : SurjOn (g ∘ f) s p :=
  sorry

/-! ### `BijOn` -/

theorem BijOn.mk {f : α → β} {s : Set α} {t : Set β} (h₁ : MapsTo f s t) (h₂ : InjOn f s)
    (h₃ : SurjOn f s t) : BijOn f s t :=
  sorry

theorem BijOn.image_eq {f : α → β} {s : Set α} {t : Set β} (h : BijOn f s t) : f '' s = t :=
  sorry

theorem BijOn.comp {g : β → γ} {f : α → β} {s : Set α} {t : Set β} {p : Set γ} (hg : BijOn g t p)
    (hf : BijOn f s t) : BijOn (g ∘ f) s p :=
  sorry

theorem bijOn_univ {f : α → β} : BijOn f univ univ ↔ Function.Bijective f :=
  sorry

-- inverses on sets give a bijection (compare `Function.bijective_iff_has_inverse`)
theorem InvOn.bijOn {f : α → β} {f' : β → α} {s : Set α} {t : Set β} (h : InvOn f' f s t)
    (hf : MapsTo f s t) (hf' : MapsTo f' t s) : BijOn f s t :=
  sorry

/-- A bijection between sets is a bijection between their types. -/
-- (Mathlib: `Logic/Equiv/Set.lean`)
noncomputable def BijOn.equiv (f : α → β) {s : Set α} {t : Set β} (h : BijOn f s t) : s ≃ t :=
  sorry

/-! ### `EqOn` -/

-- functions that agree on `s` have the same image of `s`
theorem EqOn.image_eq {f₁ f₂ : α → β} {s : Set α} (heq : EqOn f₁ f₂ s) : f₁ '' s = f₂ '' s :=
  sorry

/-! ### More on the predicates -/

section More

variable {f f₁ f₂ f₃ : α → β} {g : β → γ} {f' : β → α} {s s₁ s₂ : Set α} {t t₁ t₂ : Set β}

theorem EqOn.symm (h : EqOn f₁ f₂ s) : EqOn f₂ f₁ s :=
  sorry

theorem eqOn_comm : EqOn f₁ f₂ s ↔ EqOn f₂ f₁ s :=
  sorry

theorem eqOn_refl (f : α → β) (s : Set α) : EqOn f f s :=
  sorry

theorem EqOn.trans (h₁ : EqOn f₁ f₂ s) (h₂ : EqOn f₂ f₃ s) : EqOn f₁ f₃ s :=
  sorry

theorem EqOn.mono (hs : s₁ ⊆ s₂) (hf : EqOn f₁ f₂ s₂) : EqOn f₁ f₂ s₁ :=
  sorry

theorem eqOn_univ (f₁ f₂ : α → β) : EqOn f₁ f₂ univ ↔ f₁ = f₂ :=
  sorry

theorem EqOn.comp_left (h : EqOn f₁ f₂ s) : EqOn (g ∘ f₁) (g ∘ f₂) s :=
  sorry

theorem EqOn.mapsTo_iff (H : EqOn f₁ f₂ s) : MapsTo f₁ s t ↔ MapsTo f₂ s t :=
  sorry

theorem EqOn.injOn_iff (H : EqOn f₁ f₂ s) : InjOn f₁ s ↔ InjOn f₂ s :=
  sorry

theorem EqOn.surjOn_iff (h : EqOn f₁ f₂ s) : SurjOn f₁ s t ↔ SurjOn f₂ s t :=
  sorry

theorem EqOn.bijOn_iff (H : EqOn f₁ f₂ s) : BijOn f₁ s t ↔ BijOn f₂ s t :=
  sorry

theorem MapsTo.mono (hf : MapsTo f s₁ t₁) (hs : s₂ ⊆ s₁) (ht : t₁ ⊆ t₂) : MapsTo f s₂ t₂ :=
  sorry

theorem MapsTo.mono_left (hf : MapsTo f s₁ t) (hs : s₂ ⊆ s₁) : MapsTo f s₂ t :=
  sorry

theorem MapsTo.mono_right (hf : MapsTo f s t₁) (ht : t₁ ⊆ t₂) : MapsTo f s t₂ :=
  sorry

theorem mapsTo_id (s : Set α) : MapsTo id s s :=
  sorry

theorem mapsTo_univ (f : α → β) (s : Set α) : MapsTo f s univ :=
  sorry

theorem mapsTo_empty (f : α → β) (t : Set β) : MapsTo f ∅ t :=
  sorry

theorem MapsTo.image_subset (h : MapsTo f s t) : f '' s ⊆ t :=
  sorry

theorem mapsTo_iff_image_subset : MapsTo f s t ↔ f '' s ⊆ t :=
  sorry

theorem MapsTo.union (h₁ : MapsTo f s₁ t) (h₂ : MapsTo f s₂ t) : MapsTo f (s₁ ∪ s₂) t :=
  sorry

theorem MapsTo.inter (h₁ : MapsTo f s t₁) (h₂ : MapsTo f s t₂) : MapsTo f s (t₁ ∩ t₂) :=
  sorry

theorem mapsTo_range (f : α → β) (s : Set α) : MapsTo f s (range f) :=
  sorry

theorem InjOn.eq_iff {x y : α} (h : InjOn f s) (hx : x ∈ s) (hy : y ∈ s) : f x = f y ↔ x = y :=
  sorry

theorem InjOn.ne_iff {x y : α} (h : InjOn f s) (hx : x ∈ s) (hy : y ∈ s) : f x ≠ f y ↔ x ≠ y :=
  sorry

theorem injOn_empty (f : α → β) : InjOn f ∅ :=
  sorry

theorem injOn_singleton (f : α → β) (a : α) : InjOn f {a} :=
  sorry

theorem injOn_id (s : Set α) : InjOn id s :=
  sorry

theorem InjOn.image_inter {s t u : Set α} (hf : InjOn f u) (hs : s ⊆ u) (ht : t ⊆ u) :
    f '' (s ∩ t) = f '' s ∩ f '' t :=
  sorry

theorem InjOn.image_of_comp (h : InjOn (g ∘ f) s) : InjOn g (f '' s) :=
  sorry

theorem SurjOn.mono (hs : s₁ ⊆ s₂) (ht : t₁ ⊆ t₂) (hf : SurjOn f s₁ t₂) : SurjOn f s₂ t₁ :=
  sorry

theorem SurjOn.subset_range (h : SurjOn f s t) : t ⊆ range f :=
  sorry

theorem surjOn_image (f : α → β) (s : Set α) : SurjOn f s (f '' s) :=
  sorry

theorem surjOn_empty (f : α → β) (s : Set α) : SurjOn f s ∅ :=
  sorry

theorem surjOn_id (s : Set α) : SurjOn id s s :=
  sorry

theorem SurjOn.image_eq_of_mapsTo (h₁ : SurjOn f s t) (h₂ : MapsTo f s t) : f '' s = t :=
  sorry

theorem BijOn.mapsTo (h : BijOn f s t) : MapsTo f s t :=
  sorry

theorem BijOn.injOn (h : BijOn f s t) : InjOn f s :=
  sorry

theorem BijOn.surjOn (h : BijOn f s t) : SurjOn f s t :=
  sorry

theorem bijOn_empty (f : α → β) : BijOn f ∅ ∅ :=
  sorry

theorem bijOn_id (s : Set α) : BijOn id s s :=
  sorry

theorem BijOn.bijective (h : BijOn f s t) : Function.Bijective (MapsTo.restrict f s t h.mapsTo) :=
  sorry

theorem InjOn.bijOn_image (h : InjOn f s) : BijOn f s (f '' s) :=
  sorry

theorem LeftInvOn.eq (h : LeftInvOn f' f s) {x : α} (hx : x ∈ s) : f' (f x) = x :=
  sorry

theorem LeftInvOn.mono (hf : LeftInvOn f' f s) (ht : s₁ ⊆ s) : LeftInvOn f' f s₁ :=
  sorry

theorem InvOn.symm (h : InvOn f' f s t) : InvOn f f' t s :=
  sorry

theorem InvOn.mono (h : InvOn f' f s t) (hs : s₁ ⊆ s) (ht : t₁ ⊆ t) : InvOn f' f s₁ t₁ :=
  sorry

end More

end Set

namespace Function

theorem Injective.injOn {α : Type u} {β : Type v} {f : α → β} (h : Function.Injective f)
    {s : Set α} : Set.InjOn f s :=
  sorry

end Function

end My
