import Base.Basic.Finite.Defs

/-! # The number of elements of a type

Mathlib: `Mathlib/SetTheory/Cardinal/Finite.lean`.

`Nat.card α` is the number of elements of `α` if `α` is finite, and `0` if it is infinite. Mathlib
defines it through cardinals (`Cardinal.toNat (Cardinal.mk α)`), which brings ordinals, Zorn and
universe lifts along; here it is defined directly from `Fin`, with the same name, the same `0`
convention and the same interface, so downstream statements (`Subgroup.index`,
`Subgroup.card_subgroup_dvd_card`, `orderOf_dvd_card`, …) read as in Mathlib.

Use it through the lemmas below, never by unfolding: `card_eq_of_equiv_fin` is the one that
looks inside, and it is where pigeonhole (`Fin.equiv_iff_eq`) is needed, to make the `n`
unique. -/

universe u v

namespace My

namespace Nat

/-- The number of elements of `α`: the `n` with `α ≃ Fin n` if there is one, `0` if `α` is
infinite. -/
protected def card (α : Type u) : _root_.Nat :=
  sorry

variable {α : Type u} {β : Type v}

-- the interface: the only lemma that looks inside `Nat.card`
theorem card_eq_of_equiv_fin {n : _root_.Nat} (f : α ≃ _root_.Fin n) : Nat.card α = n :=
  sorry

-- the `0` convention
theorem card_eq_zero_of_infinite [Infinite α] : Nat.card α = 0 :=
  sorry

theorem card_fin (n : _root_.Nat) : Nat.card (_root_.Fin n) = n :=
  sorry

-- in bijection, same number of elements (finite or not)
theorem card_congr (f : α ≃ β) : Nat.card α = Nat.card β :=
  sorry

theorem card_eq_of_bijective (f : α → β) (hf : Function.Bijective f) : Nat.card α = Nat.card β :=
  sorry

theorem card_unique [Nonempty α] [Subsingleton α] : Nat.card α = 1 :=
  sorry

-- a nonzero count means finite (the converse of the `0` convention)
theorem finite_of_card_ne_zero (h : Nat.card α ≠ 0) : Finite α :=
  sorry

theorem card_pos_iff : 0 < Nat.card α ↔ Nonempty α ∧ Finite α :=
  sorry

-- the count of a product: what Lagrange's `G ≃ (G ⧸ H) × H` turns into `|G| = [G : H] · |H|`
theorem card_prod (α : Type u) (β : Type v) : Nat.card (α × β) = Nat.card α * Nat.card β :=
  sorry

end Nat

end My
