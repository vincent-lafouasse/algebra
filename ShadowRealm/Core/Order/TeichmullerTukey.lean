import Core.Basic.Finite.Defs
import Core.Order.Max

/-! # The Teichmüller–Tukey lemma

Mathlib: `Mathlib/Order/TeichmullerTukey.lean`.

A family `F` of sets is of finite character when a set belongs to `F` exactly when all its finite
subsets do. Then every member of `F` lies in a maximal one: an equivalent of Zorn's lemma,
phrased for families of sets (linearly independent sets, algebraically independent sets). -/

universe u

namespace My

namespace Order

variable {α : Type u}

def IsOfFiniteCharacter (F : Set (Set α)) : Prop :=
  sorry

-- (not in Mathlib, where the definition unfolds)
theorem isOfFiniteCharacter_def {F : Set (Set α)} :
    IsOfFiniteCharacter F ↔ ∀ x, x ∈ F ↔ ∀ y ⊆ x, y.Finite → y ∈ F :=
  sorry

theorem IsOfFiniteCharacter.exists_maximal {F : Set (Set α)} (hF : IsOfFiniteCharacter F)
    {x : Set α} (xF : x ∈ F) : ∃ m, x ⊆ m ∧ Maximal (· ∈ F) m :=
  sorry

end Order

end My
