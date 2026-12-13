import Core.Topology.Basic

/-! # Interior and closure

Mathlib: [`Mathlib/Topology/Closure.lean`](https://github.com/leanprover-community/mathlib4/blob/81afe3a0946c01d15986110352287a067ed4f2e4/Mathlib/Topology/Closure.lean).

`interior s` is the largest open set inside `s` (`isOpen_interior`, `interior_subset`,
`interior_maximal`), and `closure s` the smallest closed set around it (`isClosed_closure`,
`subset_closure`, `closure_minimal`): those six are the interface. `interior_compl` and
`closure_compl` exchange the two through complements. `mem_closure_iff` is the pointwise form:
every open set around `x` meets `s`. -/

universe u

namespace My

open Set
variable {X : Type u} [TopologicalSpace X] {x : X} {s s₁ s₂ t : Set X}

/-! ### Interior -/

theorem mem_interior : x ∈ interior s ↔ ∃ t ⊆ s, IsOpen t ∧ x ∈ t :=
  sorry

theorem isOpen_interior : IsOpen (interior s) :=
  sorry

theorem interior_subset : interior s ⊆ s :=
  sorry

theorem interior_maximal (h₁ : t ⊆ s) (h₂ : IsOpen t) : t ⊆ interior s :=
  sorry

theorem IsOpen.interior_eq (h : IsOpen s) : interior s = s :=
  sorry

theorem interior_eq_iff_isOpen : interior s = s ↔ IsOpen s :=
  sorry

theorem interior_mono (h : s ⊆ t) : interior s ⊆ interior t :=
  sorry

theorem interior_empty : interior (∅ : Set X) = ∅ :=
  sorry

theorem interior_univ : interior (univ : Set X) = univ :=
  sorry

theorem interior_interior : interior (interior s) = interior s :=
  sorry

theorem interior_inter : interior (s ∩ t) = interior s ∩ interior t :=
  sorry

theorem isOpen_iff_forall_mem_open : IsOpen s ↔ ∀ x ∈ s, ∃ t, t ⊆ s ∧ IsOpen t ∧ x ∈ t :=
  sorry

/-! ### Closure -/

theorem isClosed_closure : IsClosed (closure s) :=
  sorry

theorem subset_closure : s ⊆ closure s :=
  sorry

theorem closure_minimal (h₁ : s ⊆ t) (h₂ : IsClosed t) : closure s ⊆ t :=
  sorry

theorem IsClosed.closure_eq (h : IsClosed s) : closure s = s :=
  sorry

theorem closure_eq_iff_isClosed : closure s = s ↔ IsClosed s :=
  sorry

theorem closure_mono (h : s ⊆ t) : closure s ⊆ closure t :=
  sorry

theorem closure_empty : closure (∅ : Set X) = ∅ :=
  sorry

theorem closure_univ : closure (univ : Set X) = univ :=
  sorry

theorem closure_closure : closure (closure s) = closure s :=
  sorry

theorem closure_union : closure (s ∪ t) = closure s ∪ closure t :=
  sorry

/-! ### Through complements -/

theorem interior_subset_closure : interior s ⊆ closure s :=
  sorry

theorem interior_compl : interior sᶜ = (closure s)ᶜ :=
  sorry

theorem closure_compl : closure sᶜ = (interior s)ᶜ :=
  sorry

theorem mem_closure_iff : x ∈ closure s ↔ ∀ o, IsOpen o → x ∈ o → (o ∩ s).Nonempty :=
  sorry

end My
