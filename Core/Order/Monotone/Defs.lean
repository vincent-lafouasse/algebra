import Core.Order.Defs.PartialOrder
import Core.Order.Defs.LinearOrder
import Core.Data.Set
import Core.Order.Basic

/-! # Monotone functions

Mathlib: `Mathlib/Order/Monotone/Defs.lean`.

`Monotone f`: `a ≤ b → f a ≤ f b`. `Antitone f`: the order is reversed, `a ≤ b → f b ≤ f a`.
`StrictMono f`: `a < b → f a < f b`; `StrictAnti f` the reverse. The `…On s` versions compare
only points of `s`. -/

universe u v w

namespace My

variable {α : Type u} {β : Type v} {γ : Type w} [Preorder α] [Preorder β] [Preorder γ]

def Monotone (f : α → β) : Prop :=
  ∀ ⦃a b⦄, a ≤ b → f a ≤ f b

def Antitone (f : α → β) : Prop :=
  ∀ ⦃a b⦄, a ≤ b → f b ≤ f a

def StrictMono [Preorder α] [Preorder β] (f : α → β) : Prop :=
  sorry

-- (not in Mathlib, where the definition unfolds)
theorem strictMono_def {f : α → β} : StrictMono f ↔ ∀ ⦃a b⦄, a < b → f a < f b :=
  sorry

def StrictAnti [Preorder α] [Preorder β] (f : α → β) : Prop :=
  sorry

theorem strictAnti_def {f : α → β} : StrictAnti f ↔ ∀ ⦃a b⦄, a < b → f b < f a :=
  sorry

/-! ### On a set

`MonotoneOn f s`: monotone for comparisons between points of `s` only. The `_def` lemmas are
the interface (not in Mathlib, where the definitions unfold). -/

def MonotoneOn [Preorder α] [Preorder β] (f : α → β) (s : Set α) : Prop :=
  sorry

def AntitoneOn [Preorder α] [Preorder β] (f : α → β) (s : Set α) : Prop :=
  sorry

def StrictMonoOn [Preorder α] [Preorder β] (f : α → β) (s : Set α) : Prop :=
  sorry

def StrictAntiOn [Preorder α] [Preorder β] (f : α → β) (s : Set α) : Prop :=
  sorry

theorem monotoneOn_def {f : α → β} {s : Set α} :
    MonotoneOn f s ↔ ∀ ⦃a⦄, a ∈ s → ∀ ⦃b⦄, b ∈ s → a ≤ b → f a ≤ f b :=
  sorry

theorem antitoneOn_def {f : α → β} {s : Set α} :
    AntitoneOn f s ↔ ∀ ⦃a⦄, a ∈ s → ∀ ⦃b⦄, b ∈ s → a ≤ b → f b ≤ f a :=
  sorry

theorem strictMonoOn_def {f : α → β} {s : Set α} :
    StrictMonoOn f s ↔ ∀ ⦃a⦄, a ∈ s → ∀ ⦃b⦄, b ∈ s → a < b → f a < f b :=
  sorry

theorem strictAntiOn_def {f : α → β} {s : Set α} :
    StrictAntiOn f s ↔ ∀ ⦃a⦄, a ∈ s → ∀ ⦃b⦄, b ∈ s → a < b → f b < f a :=
  sorry

/-! ### Using and weakening -/

section Basic

variable {f : α → β} {s : Set α} {a b : α}

theorem Monotone.imp (hf : Monotone f) (h : a ≤ b) : f a ≤ f b :=
  sorry

theorem Antitone.imp (hf : Antitone f) (h : a ≤ b) : f b ≤ f a :=
  sorry

theorem StrictMono.imp (hf : StrictMono f) (h : a < b) : f a < f b :=
  sorry

theorem StrictAnti.imp (hf : StrictAnti f) (h : a < b) : f b < f a :=
  sorry

protected theorem Monotone.monotoneOn (hf : Monotone f) (s : Set α) : MonotoneOn f s :=
  sorry

protected theorem Antitone.antitoneOn (hf : Antitone f) (s : Set α) : AntitoneOn f s :=
  sorry

protected theorem StrictMono.strictMonoOn (hf : StrictMono f) (s : Set α) : StrictMonoOn f s :=
  sorry

protected theorem StrictAnti.strictAntiOn (hf : StrictAnti f) (s : Set α) : StrictAntiOn f s :=
  sorry

theorem monotoneOn_univ : MonotoneOn f Set.univ ↔ Monotone f :=
  sorry

theorem antitoneOn_univ : AntitoneOn f Set.univ ↔ Antitone f :=
  sorry

theorem strictMonoOn_univ : StrictMonoOn f Set.univ ↔ StrictMono f :=
  sorry

theorem strictAntiOn_univ : StrictAntiOn f Set.univ ↔ StrictAnti f :=
  sorry

-- it is enough to check strict inequalities
theorem monotone_iff_forall_lt {α' : Type u} [PartialOrder α'] {f : α' → β} :
    Monotone f ↔ ∀ ⦃a b⦄, a < b → f a ≤ f b :=
  sorry

theorem antitone_iff_forall_lt {α' : Type u} [PartialOrder α'] {f : α' → β} :
    Antitone f ↔ ∀ ⦃a b⦄, a < b → f b ≤ f a :=
  sorry

-- strict implies weak, in a partial order
protected theorem StrictMonoOn.monotoneOn {α' : Type u} [PartialOrder α'] {f : α' → β} {s : Set α'}
    (hf : StrictMonoOn f s) : MonotoneOn f s :=
  sorry

protected theorem StrictAntiOn.antitoneOn {α' : Type u} [PartialOrder α'] {f : α' → β} {s : Set α'}
    (hf : StrictAntiOn f s) : AntitoneOn f s :=
  sorry

protected theorem StrictMono.monotone {α' : Type u} [PartialOrder α'] {f : α' → β}
    (hf : StrictMono f) : Monotone f :=
  sorry

protected theorem StrictAnti.antitone {α' : Type u} [PartialOrder α'] {f : α' → β}
    (hf : StrictAnti f) : Antitone f :=
  sorry

-- weak and injective implies strict
theorem Monotone.strictMono_of_injective {β' : Type v} [PartialOrder β'] {f : α → β'}
    (h₁ : Monotone f) (h₂ : Function.Injective f) : StrictMono f :=
  sorry

theorem Antitone.strictAnti_of_injective {β' : Type v} [PartialOrder β'] {f : α → β'}
    (h₁ : Antitone f) (h₂ : Function.Injective f) : StrictAnti f :=
  sorry

-- a monotone map cannot reverse a strict inequality
theorem Monotone.reflect_lt {α' : Type u} [LinearOrder α'] {f : α' → β} (hf : Monotone f) {a b : α'}
    (h : f a < f b) : a < b :=
  sorry

theorem Antitone.reflect_lt {α' : Type u} [LinearOrder α'] {f : α' → β} (hf : Antitone f) {a b : α'}
    (h : f a < f b) : b < a :=
  sorry

end Basic

/-! ### Particular functions -/

-- on a one-point domain (or codomain), everything is monotone
protected theorem Subsingleton.monotone [Subsingleton α] (f : α → β) : Monotone f :=
  sorry

protected theorem Subsingleton.antitone [Subsingleton α] (f : α → β) : Antitone f :=
  sorry

theorem Subsingleton.monotone' [Subsingleton β] (f : α → β) : Monotone f :=
  sorry

theorem Subsingleton.antitone' [Subsingleton β] (f : α → β) : Antitone f :=
  sorry

protected theorem Subsingleton.strictMono [Subsingleton α] (f : α → β) : StrictMono f :=
  sorry

protected theorem Subsingleton.strictAnti [Subsingleton α] (f : α → β) : StrictAnti f :=
  sorry

theorem monotoneOn_id {s : Set α} : MonotoneOn id s :=
  sorry

theorem strictMono_id : StrictMono (id : α → α) :=
  sorry

theorem strictMonoOn_id {s : Set α} : StrictMonoOn id s :=
  sorry

theorem monotoneOn_const {c : β} {s : Set α} : MonotoneOn (λ _ : α => c) s :=
  sorry

theorem antitone_const {c : β} : Antitone λ _ : α => c :=
  sorry

theorem antitoneOn_const {c : β} {s : Set α} : AntitoneOn (λ _ : α => c) s :=
  sorry

-- `f` reflects `≤` as well as preserving it
theorem strictMono_of_le_iff_le {f : α → β} (h : ∀ x y, x ≤ y ↔ f x ≤ f y) : StrictMono f :=
  sorry

theorem strictAnti_of_le_iff_le {f : α → β} (h : ∀ x y, x ≤ y ↔ f y ≤ f x) : StrictAnti f :=
  sorry

theorem Function.Injective.of_lt_imp_ne {α' : Type u} [LinearOrder α'] {f : α' → β}
    (h : ∀ x y, x < y → f x ≠ f y) : Function.Injective f :=
  sorry

theorem Function.Injective.of_eq_imp_le {α' : Type u} [PartialOrder α'] {f : α' → β}
    (h : ∀ {x y}, f x = f y → x ≤ y) : Function.Injective f :=
  sorry

theorem Subtype.val_monotone (p : α → Prop) : Monotone (Subtype.val : Subtype p → α) :=
  sorry

theorem Subtype.val_strictMono (p : α → Prop) : StrictMono (Subtype.val : Subtype p → α) :=
  sorry

theorem monotone_id : Monotone (id : α → α) :=
  sorry

theorem monotone_const {c : β} : Monotone λ _ : α => c :=
  sorry

protected theorem Monotone.comp {g : β → γ} {f : α → β} (hg : Monotone g) (hf : Monotone f) :
    Monotone (g ∘ f) :=
  sorry

-- reversing the order twice preserves it
protected theorem Antitone.comp {g : β → γ} {f : α → β} (hg : Antitone g) (hf : Antitone f) :
    Monotone (g ∘ f) :=
  sorry

theorem Monotone.comp_antitone {g : β → γ} {f : α → β} (hg : Monotone g) (hf : Antitone f) :
    Antitone (g ∘ f) :=
  sorry

theorem Antitone.comp_monotone {g : β → γ} {f : α → β} (hg : Antitone g) (hf : Monotone f) :
    Antitone (g ∘ f) :=
  sorry

protected theorem StrictMono.comp {g : β → γ} {f : α → β} (hg : StrictMono g) (hf : StrictMono f) :
    StrictMono (g ∘ f) :=
  sorry

theorem StrictMono.comp_strictAnti {g : β → γ} {f : α → β} (hg : StrictMono g) (hf : StrictAnti f) :
    StrictAnti (g ∘ f) :=
  sorry

protected theorem StrictAnti.comp {g : β → γ} {f : α → β} (hg : StrictAnti g) (hf : StrictAnti f) :
    StrictMono (g ∘ f) :=
  sorry

theorem StrictAnti.comp_strictMono {g : β → γ} {f : α → β} (hg : StrictAnti g) (hf : StrictMono f) :
    StrictAnti (g ∘ f) :=
  sorry

end My
