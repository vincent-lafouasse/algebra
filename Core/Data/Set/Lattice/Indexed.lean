import Core.Data.Set.Lattice
import Core.Order.CompleteLattice.Basic
import Core.Order.BooleanAlgebra.Set

/-! # Indexed unions and intersections of sets

Mathlib: `Mathlib/Data/Set/Lattice/Indexed.lean`.

`⋃ i, s i` and `⋂ i, s i` for a family `s : ι → Set α`: membership, inclusion, monotonicity,
complements (De Morgan) and distributivity over `∩` and `∪`.

Not here yet: the two-index forms (`mem_iUnion₂`, `iUnion₂_subset`, …), the bounded forms
`⋃ i ∈ s` (`biUnion_*`), `Prop`-indexed unions, and reindexing along sums and sigma types. -/

universe u v w

namespace My

namespace Set

variable {α : Type u} {ι : Sort v} {ι' : Sort w}

/-! ### Membership -/

theorem mem_iUnion_of_mem {s : ι → Set α} {a : α} (i : ι) (ha : a ∈ s i) : a ∈ ⋃ i, s i :=
  sorry

theorem mem_iInter_of_mem {s : ι → Set α} {a : α} (h : ∀ i, a ∈ s i) : a ∈ ⋂ i, s i :=
  sorry

/-! ### Inclusion -/

theorem iUnion_subset {s : ι → Set α} {t : Set α} (h : ∀ i, s i ⊆ t) : ⋃ i, s i ⊆ t :=
  sorry

theorem subset_iInter {t : Set α} {s : ι → Set α} (h : ∀ i, t ⊆ s i) : t ⊆ ⋂ i, s i :=
  sorry

theorem iUnion_subset_iff {s : ι → Set α} {t : Set α} : ⋃ i, s i ⊆ t ↔ ∀ i, s i ⊆ t :=
  sorry

theorem subset_iInter_iff {s : Set α} {t : ι → Set α} : (s ⊆ ⋂ i, t i) ↔ ∀ i, s ⊆ t i :=
  sorry

theorem subset_iUnion (s : ι → Set α) (i : ι) : s i ⊆ ⋃ i, s i :=
  sorry

theorem iInter_subset (s : ι → Set α) (i : ι) : ⋂ i, s i ⊆ s i :=
  sorry

/-! ### Congruence and monotonicity -/

theorem iUnion_congr {s t : ι → Set α} (h : ∀ i, s i = t i) : ⋃ i, s i = ⋃ i, t i :=
  sorry

theorem iInter_congr {s t : ι → Set α} (h : ∀ i, s i = t i) : ⋂ i, s i = ⋂ i, t i :=
  sorry

theorem iUnion_mono {s t : ι → Set α} (h : ∀ i, s i ⊆ t i) : ⋃ i, s i ⊆ ⋃ i, t i :=
  sorry

theorem iInter_mono {s t : ι → Set α} (h : ∀ i, s i ⊆ t i) : ⋂ i, s i ⊆ ⋂ i, t i :=
  sorry

/-! ### Complements and Boolean operations -/

theorem compl_iUnion (s : ι → Set α) : (⋃ i, s i)ᶜ = ⋂ i, (s i)ᶜ :=
  sorry

theorem compl_iInter (s : ι → Set α) : (⋂ i, s i)ᶜ = ⋃ i, (s i)ᶜ :=
  sorry

theorem inter_iUnion (s : Set α) (t : ι → Set α) : (s ∩ ⋃ i, t i) = ⋃ i, s ∩ t i :=
  sorry

theorem iUnion_inter (s : Set α) (t : ι → Set α) : (⋃ i, t i) ∩ s = ⋃ i, t i ∩ s :=
  sorry

theorem union_iInter (s : Set α) (t : ι → Set α) : (s ∪ ⋂ i, t i) = ⋂ i, s ∪ t i :=
  sorry

theorem iInter_union (s : ι → Set α) (t : Set α) : (⋂ i, s i) ∪ t = ⋂ i, s i ∪ t :=
  sorry

/-! ### Empty and full families -/

theorem iUnion_empty : (⋃ _ : ι, ∅ : Set α) = ∅ :=
  sorry

theorem iInter_univ : (⋂ _ : ι, univ : Set α) = univ :=
  sorry

theorem iUnion_eq_empty {s : ι → Set α} : ⋃ i, s i = ∅ ↔ ∀ i, s i = ∅ :=
  sorry

theorem iInter_eq_univ {s : ι → Set α} : ⋂ i, s i = univ ↔ ∀ i, s i = univ :=
  sorry

/-! ### Swapping indices -/

-- (Mathlib writes `⋃ (i) (i'), s i i'`; the binders here take no parentheses without a type)
theorem iUnion_comm (s : ι → ι' → Set α) : ⋃ i i', s i i' = ⋃ i' i, s i i' :=
  sorry

theorem iInter_comm (s : ι → ι' → Set α) : ⋂ i i', s i i' = ⋂ i' i, s i i' :=
  sorry

end Set

end My
