import Base.Data.Fin.Embedding

/-! # Finite and infinite types

Mathlib: `Mathlib/Basic/Finite/Defs.lean`.

`Finite α` says `α` is in bijection with some `Fin n`. It is a `Prop`: it says *that* `α` has
finitely many elements, not *which* bijection (Mathlib's `Fintype` is the data version, with an
explicit list of elements; it needs `Finset`, milestone 6). Mathlib's advice applies here too:
state theorems with `Finite`.

`Infinite α` is `¬Finite α`, as a class so that instance search can use it (e.g. for
`Nat.card_eq_zero_of_infinite`). -/

universe u v

namespace My

-- (Mathlib: the root `Finite`, a `class inductive` with the one constructor `intro`)
class inductive Finite (α : Sort u) : Prop
  | intro {n : Nat} : α ≃ _root_.Fin n → Finite α

variable {α : Sort u} {β : Sort v}

theorem finite_iff_exists_equiv_fin : Finite α ↔ ∃ n, Nonempty (α ≃ _root_.Fin n) :=
  sorry

theorem Finite.exists_equiv_fin (α : Sort u) [Finite α] : ∃ n : Nat, Nonempty (α ≃ _root_.Fin n) :=
  sorry

theorem Finite.of_equiv (α : Sort u) [Finite α] (f : α ≃ β) : Finite β :=
  sorry

theorem Equiv.finite_iff (f : α ≃ β) : Finite α ↔ Finite β :=
  sorry

theorem Finite.ofBijective [Finite α] {f : α → β} (h : Function.Bijective f) : Finite β :=
  sorry

-- (Mathlib gets it from `Fintype (Fin n)` through `Finite.of_fintype`; named here, not in Mathlib)
instance Finite.instFin (n : Nat) : Finite (_root_.Fin n) :=
  sorry

/-! ### Injective self-maps are surjective -/

-- (Mathlib: `Mathlib/Data/Fintype/Card.lean`, proved there with `Finset` cardinalities.)
-- An injective `f` that missed some `y` would squeeze `n` elements into `n - 1` places: down to
-- `Fin`, then pigeonhole, `Fin.le_of_injective`.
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

end My
