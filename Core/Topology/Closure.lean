import Core.Topology.Basic
import Core.Data.Set.Disjoint
import Core.Order.Monotone.Defs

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

/-! ### More on interior and closure -/

theorem subset_interior_iff_isOpen : s ⊆ interior s ↔ IsOpen s :=
  sorry

theorem IsOpen.subset_interior_iff (h₁ : IsOpen s) : s ⊆ interior t ↔ s ⊆ t :=
  sorry

theorem subset_interior_iff : t ⊆ interior s ↔ ∃ U, IsOpen U ∧ t ⊆ U ∧ U ⊆ s :=
  sorry

theorem interior_eq_univ : interior s = univ ↔ s = univ :=
  sorry

theorem notMem_of_notMem_closure {P : X} (hP : P ∉ closure s) : P ∉ s :=
  sorry

theorem IsClosed.closure_subset (hs : IsClosed s) : closure s ⊆ s :=
  sorry

theorem IsClosed.closure_subset_iff (h₁ : IsClosed t) : closure s ⊆ t ↔ s ⊆ t :=
  sorry

theorem IsClosed.mem_iff_closure_subset (hs : IsClosed s) : x ∈ s ↔ closure ({x} : Set X) ⊆ s :=
  sorry

theorem monotone_closure (X : Type u) [TopologicalSpace X] : Monotone (@closure X _) :=
  sorry

theorem closure_inter_subset_inter_closure (s t : Set X) :
    closure (s ∩ t) ⊆ closure s ∩ closure t :=
  sorry

theorem isClosed_of_closure_subset (h : closure s ⊆ s) : IsClosed s :=
  sorry

theorem closure_subset_iff_isClosed : closure s ⊆ s ↔ IsClosed s :=
  sorry

theorem closure_empty_iff (s : Set X) : closure s = ∅ ↔ s = ∅ :=
  sorry

theorem closure_nonempty_iff : (closure s).Nonempty ↔ s.Nonempty :=
  sorry

theorem closure_eq_compl_interior_compl : closure s = (interior sᶜ)ᶜ :=
  sorry

theorem interior_eq_compl_closure_compl : interior s = (closure sᶜ)ᶜ :=
  sorry

theorem closure_sdiff_interior (s : Set X) : closure s \ interior s = frontier s :=
  sorry

theorem IsOpen.subset_interior_closure (s_open : IsOpen s) : s ⊆ interior (closure s) :=
  sorry

theorem IsClosed.closure_interior_subset (s_closed : IsClosed s) : closure (interior s) ⊆ s :=
  sorry

theorem closure_interior_idem :
    closure (interior (closure (interior s))) = closure (interior s) :=
  sorry

theorem interior_closure_idem :
    interior (closure (interior (closure s))) = interior (closure s) :=
  sorry

theorem interior_union_isClosed_of_interior_empty (h₁ : IsClosed s) (h₂ : interior t = ∅) :
    interior (s ∪ t) = interior s :=
  sorry

theorem closure_inter_open_nonempty_iff (h : IsOpen t) :
    (closure s ∩ t).Nonempty ↔ (s ∩ t).Nonempty :=
  sorry

theorem Disjoint.closure_left (hd : Disjoint s t) (ht : IsOpen t) : Disjoint (closure s) t :=
  sorry

theorem Disjoint.closure_right (hd : Disjoint s t) (hs : IsOpen s) : Disjoint s (closure t) :=
  sorry

/-! ### Dense sets -/

theorem dense_iff_closure_eq : Dense s ↔ closure s = univ :=
  sorry

theorem IsClosed.dense_iff (hs : IsClosed s) : Dense s ↔ s = univ :=
  sorry

theorem interior_eq_empty_iff_dense_compl : interior s = ∅ ↔ Dense sᶜ :=
  sorry

theorem Dense.interior_compl (h : Dense s) : interior sᶜ = ∅ :=
  sorry

theorem dense_closure : Dense (closure s) ↔ Dense s :=
  sorry

theorem dense_univ : Dense (univ : Set X) :=
  sorry

theorem dense_iff_inter_open : Dense s ↔ ∀ U, IsOpen U → U.Nonempty → (U ∩ s).Nonempty :=
  sorry

theorem Dense.exists_mem_open (hs : Dense s) {U : Set X} (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ x ∈ s, x ∈ U :=
  sorry

theorem Dense.nonempty_iff (hs : Dense s) : s.Nonempty ↔ Nonempty X :=
  sorry

theorem Dense.nonempty [Nonempty X] (hs : Dense s) : s.Nonempty :=
  sorry

theorem Dense.mono (h : s₁ ⊆ s₂) (hd : Dense s₁) : Dense s₂ :=
  sorry

end My
