import Core.Logic.Equiv
import Core.Data.Set.Image

/-! # Equivalences and sets

Mathlib: `Mathlib/Logic/Equiv/Set.lean`.

For an equivalence `e : α ≃ β`, taking the image under `e` is taking the preimage under
`e.symm`. -/

universe u v

namespace My

namespace Equiv

variable {α : Type u} {β : Type v}

theorem image_eq_preimage_symm (e : α ≃ β) (s : Set α) : e '' s = e.symm ⁻¹' s :=
  sorry

end Equiv

end My
