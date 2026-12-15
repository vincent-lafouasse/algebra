import Core.Order.Defs.Lattice
import Core.Order.Max

/-! # Irreducible elements

Mathlib: `Mathlib/Order/Irreducible.lean`.

`SupIrred a`: `a` is not minimal and is not the join of two elements both different from it.
In a finite lattice every element is a join of sup-irreducibles, so they play the role of
primes. The dual is `InfIrred`. -/

universe u

namespace My

variable {α : Type u} [SemilatticeSup α] {a : α}

def SupIrred (a : α) : Prop :=
  sorry

-- (not in Mathlib, where the definition unfolds)
theorem supIrred_def : SupIrred a ↔ ¬IsMin a ∧ ∀ ⦃b c⦄, b ⊔ c = a → b = a ∨ c = a :=
  sorry

theorem SupIrred.not_isMin (ha : SupIrred a) : ¬IsMin a :=
  sorry

end My
