import Core.Order.Disjoint
import Core.Data.Set.Lattice

/-! # Disjoint sets

Mathlib: [`Mathlib/Data/Set/Disjoint.lean`](https://github.com/leanprover-community/mathlib4/blob/81afe3a0946c01d15986110352287a067ed4f2e4/Mathlib/Data/Set/Disjoint.lean).

In the lattice of sets, `Disjoint s t` is "no common element". -/

universe u

namespace My

theorem Set.disjoint_left {β : Type u} {s t : Set β} : Disjoint s t ↔ ∀ ⦃a⦄, a ∈ s → a ∉ t := by
  rw [@disjoint_iff]
  apply Iff.intro
  · intro h x hs ht
    have hst : x ∈ s ⊓ t := ⟨hs, ht⟩
    rw [bot_eq_empty] at h
    rw [h] at hst
    exact False.elim hst
  · intro h
    rw [@eq_bot_iff]
    intro x ⟨hs, ht⟩
    have h := h hs
    exact h ht

end My
