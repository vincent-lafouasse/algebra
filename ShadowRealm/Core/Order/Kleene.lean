import Core.Order.OmegaCompletePartialOrder
import Core.Order.BourbakiWitt
import Core.Data.Set.Image

/-! # Kleene's fixed-point theorem

Mathlib: `Mathlib/Order/FixedPoints.lean` (`fixedPoints.lfp_eq_sSup_iterate`),
`Mathlib/Order/BourbakiWitt.lean` (the `OmegaCompletePartialOrder` instance).

For an ω-Scott-continuous monotone `f` on a complete lattice, the least fixed point is the
supremum of the iterates `f^[n] ⊥`.

Mathlib states this in `FixedPoints.lean`, which imports `BourbakiWitt.lean`; here the import runs
the other way, so the theorem has its own file. Mathlib writes `⨆ n, f^[n] ⊥`; with no `iSup` or
`f^[n]` here, it is `sSup (Set.range λ n => Nat.repeat f n ⊥)`. -/

universe u

namespace My

open OmegaCompletePartialOrder

variable {α : Type u}

-- (Mathlib: `ChainCompletePartialOrder.instOmegaCompletePartialOrder`)
instance ChainCompletePartialOrder.toOmegaCompletePartialOrder [ChainCompletePartialOrder α] :
    OmegaCompletePartialOrder α :=
  { toPartialOrder := inferInstance, ωSup := sorry, le_ωSup := sorry, ωSup_le := sorry }

namespace fixedPoints

variable [CompleteLattice α] (f : α →o α)

theorem lfp_eq_sSup_iterate (h : ωScottContinuous f) :
    f.lfp = sSup (Set.range λ n => Nat.repeat f n ⊥) :=
  sorry

end fixedPoints

end My
