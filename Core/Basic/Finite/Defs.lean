import Core.Data.Fin.Embedding
import Core.Data.Set

/-! # Finite and infinite types

Mathlib: `Mathlib/Basic/Finite/Defs.lean`.

`Finite α` says `α` is in bijection with some `Fin n`. It is a `Prop`: it says *that* `α` has
finitely many elements, not *which* bijection (Mathlib's `Fintype` is the data version, with an
explicit list of elements).

`Infinite α` is `¬Finite α`, as a class. -/

universe u v

namespace My

-- (Mathlib: the root `Finite`, a `class inductive` with the one constructor `intro`)
class inductive Finite (α : Sort u) : Prop
  | intro {n : ℕ} : α ≃ Fin n → Finite α

variable {α : Sort u} {β : Sort v}

theorem finite_iff_exists_equiv_fin : Finite α ↔ ∃ n, Nonempty (α ≃ Fin n) :=
  sorry

theorem Finite.exists_equiv_fin (α : Sort u) [Finite α] : ∃ n : ℕ, Nonempty (α ≃ Fin n) :=
  sorry

theorem Finite.of_equiv (α : Sort u) [Finite α] (f : α ≃ β) : Finite β :=
  sorry

theorem Equiv.finite_iff (f : α ≃ β) : Finite α ↔ Finite β :=
  sorry

theorem Finite.ofBijective [Finite α] {f : α → β} (h : Function.Bijective f) : Finite β :=
  sorry

-- (Mathlib gets it from `Fintype (Fin n)` through `Finite.of_fintype`; named here, not in Mathlib)
instance Finite.instFin (n : ℕ) : Finite (Fin n) :=
  sorry

/-! ### Injective self-maps are surjective -/

-- (Mathlib: `Mathlib/Data/Fintype/Card.lean`)
theorem Finite.surjective_of_injective [Finite α] {f : α → α} (hinj : Function.Injective f) :
    Function.Surjective f :=
  sorry

/-! ### Infinite types -/

class Infinite (α : Sort u) : Prop where
  not_finite : ¬Finite α

theorem not_finite_iff_infinite : ¬Finite α ↔ Infinite α :=
  sorry

theorem Equiv.infinite_iff (e : α ≃ β) : Infinite α ↔ Infinite β :=
  sorry

-- every type is one or the other (classical)
theorem finite_or_infinite (α : Sort u) : Finite α ∨ Infinite α :=
  sorry

theorem not_infinite_iff_finite : ¬Infinite α ↔ Finite α :=
  sorry

theorem not_finite (α : Sort u) [Infinite α] [Finite α] : False :=
  sorry

protected theorem Finite.false [Infinite α] (_ : Finite α) : False :=
  sorry

protected theorem Infinite.false [Finite α] (_ : Infinite α) : False :=
  sorry

theorem Function.Bijective.finite_iff {f : α → β} (h : Function.Bijective f) :
    Finite α ↔ Finite β :=
  sorry

/-! ### Finite sets -/

protected def Set.Finite {α : Type u} (s : Set α) : Prop :=
  sorry

theorem Set.finite_coe_iff {α : Type u} {s : Set α} : Finite s ↔ s.Finite :=
  sorry

namespace Set

variable {α : Type u} {β : Type v}

theorem toFinite (s : Set α) [Finite s] : s.Finite :=
  sorry

protected theorem Finite.to_subtype {s : Set α} (h : s.Finite) : Finite s :=
  sorry

protected def Infinite (s : Set α) : Prop :=
  sorry

-- (not in Mathlib, where the definition unfolds)
theorem infinite_def {s : Set α} : s.Infinite ↔ ¬s.Finite :=
  sorry

theorem not_infinite {s : Set α} : ¬s.Infinite ↔ s.Finite :=
  sorry

theorem Infinite.not_finite {s : Set α} (hs : s.Infinite) : ¬s.Finite :=
  sorry

protected theorem finite_or_infinite (s : Set α) : s.Finite ∨ s.Infinite :=
  sorry

theorem infinite_coe_iff {s : Set α} : Infinite s ↔ s.Infinite :=
  sorry

end Set

theorem Equiv.set_finite_iff {α : Type u} {β : Type v} {s : Set α} {t : Set β} (hst : s ≃ t) :
    s.Finite ↔ t.Finite :=
  sorry

end My
