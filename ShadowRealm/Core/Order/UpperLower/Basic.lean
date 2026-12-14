import Core.Order.CompleteLattice.Defs
import Core.Order.Interval.Set.Defs
import Core.Order.Defs.Unbundled

/-! # The lattice of lower sets

Mathlib: `Mathlib/Order/UpperLower/CompleteLattice.lean` (the lattice instances),
`Mathlib/Order/UpperLower/Principal.lean` (`LowerSet.Iic`).

Lower sets are closed under arbitrary unions and intersections, so they form a complete
distributive lattice, ordered by inclusion. `LowerSet.Iic a`: everything below `a`, the
principal lower set. -/

universe u

namespace My

namespace LowerSet

variable {α : Type u} [Preorder α]

theorem ext {s t : LowerSet α} (h : s.carrier = t.carrier) : s = t :=
  sorry

instance : CompleteLattice (LowerSet α) :=
  sorry

instance : DistribLattice (LowerSet α) :=
  sorry

-- (not in Mathlib, where it comes from the `SetLike` instance)
theorem le_iff_subset {s t : LowerSet α} : s ≤ t ↔ s.carrier ⊆ t.carrier :=
  sorry

def Iic (a : α) : LowerSet α :=
  sorry

-- (not in Mathlib, where `LowerSet.coe_Iic` states it with `Set.Iic`)
theorem mem_Iic_iff {a b : α} : b ∈ (Iic a).carrier ↔ b ≤ a :=
  sorry

-- (Mathlib: generated from `UpperSet.le_Ici` by `to_dual`)
theorem Iic_le {s : LowerSet α} {a : α} : Iic a ≤ s ↔ a ∈ s.carrier :=
  sorry

end LowerSet

end My
