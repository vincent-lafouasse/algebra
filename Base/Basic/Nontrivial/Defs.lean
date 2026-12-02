/-! # Nontrivial types

Mathlib: `Mathlib/Basic/Nontrivial/Defs.lean` (until 2026-09: `Mathlib/Logic/Nontrivial/Defs.lean`).

A type is nontrivial when it has two distinct elements. A simple group is required to be
nontrivial (the trivial group has only one normal subgroup, not two), so `IsSimpleGroup`
extends this class. -/

universe u

namespace My

class Nontrivial (α : Type u) : Prop where
  exists_pair_ne : ∃ x y : α, x ≠ y

theorem exists_pair_ne (α : Type u) [Nontrivial α] : ∃ x y : α, x ≠ y :=
  Nontrivial.exists_pair_ne

-- every element has something different from it
theorem exists_ne {α : Type u} [Nontrivial α] (x : α) : ∃ y, y ≠ x :=
  let ⟨a, b, hne_ab⟩ := exists_pair_ne α
  match Classical.em (x = a) with
  | Or.inr hne_xa => by
    refine ⟨b, ?_⟩
    intro he_bx
    have hne_bx : ¬b = x := sorry
    exact hne_bx he_bx
  | Or.inl he_xa => by
    refine ⟨a, ?_⟩
    intro he_ax
    sorry

end My
