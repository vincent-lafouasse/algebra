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

namespace Set

variable {α : Type u} {s t u s₁ s₂ t₁ t₂ : Set α}

protected theorem disjoint_iff : Disjoint s t ↔ s ∩ t ⊆ ∅ :=
  sorry

theorem disjoint_iff_inter_eq_empty : Disjoint s t ↔ s ∩ t = ∅ :=
  sorry

theorem disjoint_right : Disjoint s t ↔ ∀ ⦃a⦄, a ∈ t → a ∉ s :=
  sorry

theorem not_disjoint_iff : ¬Disjoint s t ↔ ∃ x, x ∈ s ∧ x ∈ t :=
  sorry

theorem not_disjoint_iff_nonempty_inter : ¬Disjoint s t ↔ (s ∩ t).Nonempty :=
  sorry

theorem disjoint_or_nonempty_inter (s t : Set α) : Disjoint s t ∨ (s ∩ t).Nonempty :=
  sorry

theorem disjoint_iff_forall_ne : Disjoint s t ↔ ∀ ⦃a⦄, a ∈ s → ∀ ⦃b⦄, b ∈ t → a ≠ b :=
  sorry

theorem disjoint_of_subset_left (h : s ⊆ u) (d : Disjoint u t) : Disjoint s t :=
  sorry

theorem disjoint_of_subset_right (h : t ⊆ u) (d : Disjoint s u) : Disjoint s t :=
  sorry

theorem disjoint_of_subset (hs : s₁ ⊆ s₂) (ht : t₁ ⊆ t₂) (h : Disjoint s₂ t₂) :
    Disjoint s₁ t₁ :=
  sorry

theorem disjoint_union_left : Disjoint (s ∪ t) u ↔ Disjoint s u ∧ Disjoint t u :=
  sorry

theorem disjoint_union_right : Disjoint s (t ∪ u) ↔ Disjoint s t ∧ Disjoint s u :=
  sorry

theorem disjoint_empty (s : Set α) : Disjoint s ∅ :=
  sorry

theorem empty_disjoint (s : Set α) : Disjoint ∅ s :=
  sorry

theorem univ_disjoint : Disjoint univ s ↔ s = ∅ :=
  sorry

theorem disjoint_univ : Disjoint s univ ↔ s = ∅ :=
  sorry

end Set

namespace Disjoint

variable {α : Type u} {s t u : Set α}

theorem inter_eq : Disjoint s t → s ∩ t = ∅ :=
  sorry

theorem union_left (hs : Disjoint s u) (ht : Disjoint t u) : Disjoint (s ∪ t) u :=
  sorry

theorem union_right (ht : Disjoint s t) (hu : Disjoint s u) : Disjoint s (t ∪ u) :=
  sorry

theorem inter_left (u : Set α) (h : Disjoint s t) : Disjoint (s ∩ u) t :=
  sorry

theorem inter_left' (u : Set α) (h : Disjoint s t) : Disjoint (u ∩ s) t :=
  sorry

theorem inter_right (u : Set α) (h : Disjoint s t) : Disjoint s (t ∩ u) :=
  sorry

theorem inter_right' (u : Set α) (h : Disjoint s t) : Disjoint s (u ∩ t) :=
  sorry

theorem subset_left_of_subset_union (h : s ⊆ t ∪ u) (hac : Disjoint s u) : s ⊆ t :=
  sorry

theorem subset_right_of_subset_union (h : s ⊆ t ∪ u) (hab : Disjoint s t) : s ⊆ u :=
  sorry

end Disjoint

end My
