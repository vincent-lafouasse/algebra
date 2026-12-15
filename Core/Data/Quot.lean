import Core.Logic.Function
import Core.Logic.Relation
import Lean.Meta.CoeAttr
import Lean.Elab.Command

/-! # Quotients

Mathlib: `Mathlib/Data/Quot.lean`.

A `Setoid α` is a relation `r` on `α` with a proof `iseqv` that it is an equivalence relation.
`Quotient s` is the type of its classes: every element is `⟦a⟧` (`Quotient.mk s a`) for some
`a : α`, and `⟦a⟧ = ⟦b⟧` exactly when `a ≈ b`. Both `G ⧸ H` and `ConjClasses G` are built this
way.

Naming, in this library: `a b : α` are elements (representatives), `q q₁ q₂` classes, and
`qa` the class of a given `a` (`hqa : ⟦a⟧ = qa`). -/

universe u v w

namespace My

variable {α : Sort u} {β : Sort v}

/-! ### Notation -/

-- `s x y` for `s.r x y`, printed `↑s x y` (Mathlib: `.coeFun`, printed `s x y`)
run_cmd
  Lean.Elab.Command.liftTermElabM do
      Lean.Meta.registerCoercion ``Setoid.r (some { numArgs := 2, coercee := 1, type := .coe })

instance {α : Sort u} : CoeFun (Setoid α) (λ _ => α → α → Prop) :=
  ⟨λ s => s.r⟩

theorem Setoid.ext {α : Sort u} : ∀ {s t : Setoid α}, (∀ a b, s a b ↔ t a b) → s = t :=
  sorry

/-- `⟦a⟧`: the class of `a`, for the setoid Lean infers from the expected type. -/
notation:arg "⟦" a "⟧" => Quotient.mk _ a

namespace Quotient

variable {sa : Setoid α} {sb : Setoid β}

/-! ### Equality and induction -/

theorem eq {r : Setoid α} {x y : α} : Quotient.mk r x = ⟦y⟧ ↔ r x y :=
  Iff.intro Quotient.exact Quotient.sound

theorem «forall» {p : Quotient sa → Prop} : (∀ q, p q) ↔ ∀ a : α, p ⟦a⟧ := by
  apply Iff.intro
  · intro h a
    let qa : Quotient sa := Quotient.mk sa a
    exact h qa
  · intro h q
    let ⟨(a : α), ha⟩ : ∃ a, ⟦a⟧ = q := Quotient.exists_rep q
    subst ha
    exact h a

theorem «exists» {p : Quotient sa → Prop} : (∃ q, p q) ↔ ∃ a : α, p ⟦a⟧ := by
  apply Iff.intro
  · intro ⟨q, hq⟩
    let ⟨a, ha⟩ := Quotient.exists_rep q
    subst ha
    exact Exists.intro a hq
  · intro ⟨a, ha⟩
    let qa : Quotient sa := Quotient.mk sa a
    exact Exists.intro qa ha

-- every class has a representative
theorem mk_surjective : Function.Surjective (Quotient.mk sa) :=
  Quotient.exists_rep

/-! ### Lifting functions -/

-- `lift` computes on classes the way `f` does on representatives
theorem lift_mk (f : α → β) (h : ∀ a b : α, a ≈ b → f a = f b) (x : α) :
    Quotient.lift f h (Quotient.mk sa x) = f x :=
  rfl

theorem lift_comp_mk (f : α → β) (h : ∀ a b : α, a ≈ b → f a = f b) :
    Quotient.lift f h ∘ Quotient.mk sa = f :=
  funext λ _ => rfl

/-- A map between quotients, from a map `f` that sends related elements to related elements. -/
protected def map (f : α → β) (h : ∀ ⦃a b : α⦄, a ≈ b → f a ≈ f b) : Quotient sa → Quotient sb := by
  intro (q : Quotient sa)
  let g : α → Quotient sb := λ a => Quotient.mk sb (f a)
  have hg : ∀ ⦃a b : α⦄, a ≈ b → g a = g b := λ _ _ hab => Quotient.sound (h hab)
  exact Quotient.lift g hg q

theorem map_mk (f : α → β) (h : ∀ ⦃a b : α⦄, a ≈ b → f a ≈ f b) (x : α) :
    Quotient.map f h (⟦x⟧ : Quotient sa) = (⟦f x⟧ : Quotient sb) :=
  rfl

/-- The same for two arguments: how a binary operation (e.g. `*` on `G ⧸ N`) is defined on
classes. -/
protected def map₂ {γ : Sort w} {sc : Setoid γ} (f : α → β → γ)
    (h : ∀ ⦃a₁ a₂⦄, a₁ ≈ a₂ → ∀ ⦃b₁ b₂⦄, b₁ ≈ b₂ → f a₁ b₁ ≈ f a₂ b₂) :
    Quotient sa → Quotient sb → Quotient sc := by
  intro qα qβ
  let g : α → β → Quotient sc := λ a b => Quotient.mk sc (f a b)
  have hg : ∀ (a₁ : α) (b₁ : β) (a₂ : α) (b₂ : β), a₁ ≈ a₂ → b₁ ≈ b₂ → g a₁ b₁ = g a₂ b₂ := by
    intro a₁ b₁ a₂ b₂ ha hb
    have hf : f a₁ b₁ ≈ f a₂ b₂ := h ha hb
    have hg : g a₁ b₁ = g a₂ b₂ := Quotient.sound hf
    exact hg
  exact Quotient.lift₂ g hg qα qβ

theorem map₂_mk {γ : Sort w} {sc : Setoid γ} (f : α → β → γ)
    (h : ∀ ⦃a₁ a₂⦄, a₁ ≈ a₂ → ∀ ⦃b₁ b₂⦄, b₁ ≈ b₂ → f a₁ b₁ ≈ f a₂ b₂) (x : α) (y : β) :
    Quotient.map₂ f h (⟦x⟧ : Quotient sa) (⟦y⟧ : Quotient sb) = (⟦f x y⟧ : Quotient sc) :=
  rfl

/-! ### A chosen representative

`Quotient.out q` picks some `a` with `⟦a⟧ = q`, by choice: noncomputable. -/

noncomputable def out {s : Setoid α} : Quotient s → α := λ q =>
  Classical.choose (Quotient.exists_rep q)

theorem out_eq {s : Setoid α} (q : Quotient s) : ⟦Quotient.out q⟧ = q :=
  Classical.choose_spec (Quotient.exists_rep q)

-- the chosen representative of `⟦a⟧` is related to `a`, not necessarily `a` itself
theorem mk_out {s : Setoid α} (a : α) : s (Quotient.out (⟦a⟧ : Quotient s)) a :=
  Quotient.exact (out_eq (Quotient.mk s a))

theorem mk_eq_iff_out {s : Setoid α} {a : α} {q : Quotient s} : ⟦a⟧ = q ↔ a ≈ Quotient.out q := by
  rw [← out_eq q]
  rw [eq]
  rw [out_eq q]

theorem eq_mk_iff_out {s : Setoid α} {q : Quotient s} {a : α} : q = ⟦a⟧ ↔ Quotient.out q ≈ a :=
  Iff.intro (s.iseqv.symm ∘ mk_eq_iff_out.mp ∘ Eq.symm) (Eq.symm ∘ mk_eq_iff_out.mpr ∘ s.iseqv.symm)

theorem out_equiv_out {s : Setoid α} {q₁ q₂ : Quotient s} :
    Quotient.out q₁ ≈ Quotient.out q₂ ↔ q₁ = q₂ := by
  conv =>
    rhs; rw [← out_eq q₁]
  conv =>
    rhs; rw [← out_eq q₂]
  rw [eq]

theorem out_injective {s : Setoid α} : Function.Injective (@Quotient.out α s) := by
  intro q₁ q₂ he
  rw [← out_eq q₁]
  rw [← out_eq q₂]
  exact congrArg (Quotient.mk s) he

theorem out_inj {s : Setoid α} {q₁ q₂ : Quotient s} : Quotient.out q₁ = Quotient.out q₂ ↔ q₁ = q₂ :=
  Iff.intro (@out_injective α s q₁ q₂) (congrArg Quotient.out)

theorem eq_iff_equiv {r : Setoid α} {x y : α} : Quotient.mk r x = ⟦y⟧ ↔ x ≈ y :=
  sorry

theorem liftOn_mk {s : Setoid α} (f : α → β) (h : ∀ a b : α, a ≈ b → f a = f b) (x : α) :
    Quotient.liftOn (Quotient.mk s x) f h = f x :=
  sorry

theorem lift_surjective_iff {s : Setoid α} (f : α → β) (h : ∀ (a b : α), a ≈ b → f a = f b) :
    Function.Surjective (Quotient.lift f h : Quotient s → β) ↔ Function.Surjective f :=
  sorry

theorem lift_surjective {s : Setoid α} (f : α → β) (h : ∀ (a b : α), a ≈ b → f a = f b)
    (hf : Function.Surjective f) : Function.Surjective (Quotient.lift f h : Quotient s → β) :=
  sorry

theorem map_surjective {f : α → β} (h : ∀ ⦃a b : α⦄, a ≈ b → f a ≈ f b)
    (hf : Function.Surjective f) : Function.Surjective (Quotient.map (sa := sa) (sb := sb) f h) :=
  sorry

end Quotient

theorem nonempty_quotient_iff (s : Setoid α) : Nonempty (Quotient s) ↔ Nonempty α :=
  sorry

/-! ### Maps between quotients -/

namespace Quot

/-- `f` on classes, for an `f` that sends related elements to related elements. -/
protected def map {ra : α → α → Prop} {rb : β → β → Prop} (f : α → β)
    (h : ∀ ⦃a b : α⦄, ra a b → rb (f a) (f b)) : Quot ra → Quot rb :=
  let g : α → Quot rb := Quot.mk rb ∘ f
  have hg : ∀ (a b : α), ra a b → g a = g b := by
    intro a b hr
    exact Quot.sound (h hr)
  Quot.lift g hg

theorem lift_mk {r : α → α → Prop} (f : α → β) (h : ∀ a₁ a₂, r a₁ a₂ → f a₁ = f a₂) (a : α) :
    Quot.lift f h (Quot.mk r a) = f a :=
  rfl

section More

variable {γ : Sort w} {r : α → α → Prop} {s : β → β → Prop}

theorem mk_surjective : Function.Surjective (Quot.mk r) :=
  sorry

theorem surjective_lift {f : α → γ} (h : ∀ a₁ a₂, r a₁ a₂ → f a₁ = f a₂) :
    Function.Surjective (Quot.lift f h) ↔ Function.Surjective f :=
  sorry

theorem map_surjective {f : α → β} (h : ∀ ⦃a b : α⦄, r a b → s (f a) (f b))
    (hf : Function.Surjective f) : Function.Surjective (Quot.map f h) :=
  sorry

-- (not in Mathlib, where the definition unfolds)
theorem map_mk {f : α → β} (h : ∀ ⦃a b : α⦄, r a b → s (f a) (f b)) (a : α) :
    Quot.map f h (Quot.mk r a) = Quot.mk s (f a) :=
  sorry

-- the identity on representatives, into the quotient by a coarser relation
protected def mapRight {r' : α → α → Prop} (h : ∀ a₁ a₂, r a₁ a₂ → r' a₁ a₂) : Quot r → Quot r' :=
  sorry

-- (not in Mathlib, where the definition unfolds)
theorem mapRight_mk {r' : α → α → Prop} (h : ∀ a₁ a₂, r a₁ a₂ → r' a₁ a₂) (a : α) :
    Quot.mapRight h (Quot.mk r a) = Quot.mk r' a :=
  sorry

def factor {α : Type u} (r s : α → α → Prop) (h : ∀ x y, r x y → s x y) : Quot r → Quot s :=
  sorry

theorem factor_mk_eq {α : Type u} (r s : α → α → Prop) (h : ∀ x y, r x y → s x y) :
    factor r s h ∘ Quot.mk _ = Quot.mk _ :=
  sorry

protected theorem induction_on₂ {δ : Quot r → Quot s → Prop} (q₁ : Quot r) (q₂ : Quot s)
    (h : ∀ a b, δ (Quot.mk r a) (Quot.mk s b)) : δ q₁ q₂ :=
  sorry

protected def lift₂ (f : α → β → γ) (hr : ∀ a b₁ b₂, s b₁ b₂ → f a b₁ = f a b₂)
    (hs : ∀ a₁ a₂ b, r a₁ a₂ → f a₁ b = f a₂ b) (q₁ : Quot r) (q₂ : Quot s) : γ :=
  sorry

theorem lift₂_mk (f : α → β → γ) (hr : ∀ a b₁ b₂, s b₁ b₂ → f a b₁ = f a b₂)
    (hs : ∀ a₁ a₂ b, r a₁ a₂ → f a₁ b = f a₂ b) (a : α) (b : β) :
    Quot.lift₂ f hr hs (Quot.mk r a) (Quot.mk s b) = f a b :=
  sorry

-- a representative of each class, by choice
noncomputable def out (q : Quot r) : α :=
  sorry

-- (Mathlib: `q.out`; the alias that lets dot notation find it is at the end of this file)
theorem out_eq (q : Quot r) : Quot.mk r (Quot.out q) = q :=
  sorry

end More

end Quot

/-! ### Quotients by an arbitrary relation -/

open My.Relation

-- (Mathlib: `Logic/Relation.lean`)
theorem Quot.eqvGen_exact {α : Type u} {r : α → α → Prop} {a b : α}
    (H : Quot.mk r a = Quot.mk r b) : EqvGen r a b :=
  sorry

-- (Mathlib: `Logic/Relation.lean`)
theorem Quot.eqvGen_sound {α : Type u} {r : α → α → Prop} {a b : α} (H : EqvGen r a b) :
    Quot.mk r a = Quot.mk r b :=
  sorry

theorem Quot.eq {α : Type u} {r : α → α → Prop} {x y : α} :
    Quot.mk r x = Quot.mk r y ↔ EqvGen r x y :=
  sorry

theorem Equivalence.quot_mk_eq_iff {α : Type u} {r : α → α → Prop} (h : Equivalence r) (x y : α) :
    Quot.mk r x = Quot.mk r y ↔ r x y :=
  sorry

end My

/-! ### `q.out` on core's quotients

Dot notation on `q : Quot r` or `q : Quotient s` looks in the root `Quot`, `Quotient`
namespaces. These aliases (no new declarations) let `q.out` find `My.Quot.out` and
`My.Quotient.out`, as in Mathlib. -/

namespace Quot

export My.Quot (out)

end Quot

namespace Quotient

export My.Quotient (out)

end Quotient
