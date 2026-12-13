import Core.Order.Disjoint
import Core.Data.Set.Lattice

/-! # Disjoint sets

Mathlib: [`Mathlib/Data/Set/Disjoint.lean`](https://github.com/leanprover-community/mathlib4/blob/81afe3a0946c01d15986110352287a067ed4f2e4/Mathlib/Data/Set/Disjoint.lean).

In the lattice of sets, `Disjoint s t` is "no common element". -/

universe u

namespace My

theorem Set.disjoint_left {β : Type u} {s t : Set β} : Disjoint s t ↔ ∀ ⦃a⦄, a ∈ s → a ∉ t :=
  sorry

end My
