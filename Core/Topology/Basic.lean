import Core.Basic.Finite.Defs
import Core.Topology.Defs.Basic

/-! # Open and closed sets

Mathlib: [`Mathlib/Topology/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/81afe3a0946c01d15986110352287a067ed4f2e4/Mathlib/Topology/Basic.lean).

Open sets are closed under arbitrary unions and finite intersections
(`Set.Finite.isOpen_sInter`); closed sets under finite unions (`Set.Finite.isClosed_sUnion`)
and arbitrary intersections `⋂₀`.
`isOpen_compl_iff` and `isClosed_compl_iff` pass between the two. The indexed
versions (`isOpen_iUnion`, `isClosed_iInter`, the bounded `biUnion`/`biInter` forms) follow.
Not here yet: `isOpen_iInter_of_finite`, `isClosed_iUnion_of_finite` (⇒ the `Finite` class) and
the `Finset` forms.

A topology is determined by its open sets (`TopologicalSpace.ext`). -/

universe u v w

namespace My

open Set
open scoped Topology

/-- Two topologies with the same open sets are equal. -/
protected theorem TopologicalSpace.ext {X : Type u} :
    ∀ {f g : TopologicalSpace X}, IsOpen[f] = IsOpen[g] → f = g :=
  sorry

protected theorem TopologicalSpace.ext_iff {X : Type u} {t t' : TopologicalSpace X} :
    t = t' ↔ ∀ s, IsOpen[t] s ↔ IsOpen[t'] s :=
  sorry

variable {X : Type u} {α : Type w} {ι : Sort v} [TopologicalSpace X] {s s₁ s₂ t : Set X}

theorem IsOpen.union (h₁ : IsOpen s₁) (h₂ : IsOpen s₂) : IsOpen (s₁ ∪ s₂) :=
  sorry

theorem isOpen_empty : IsOpen (∅ : Set X) :=
  sorry

theorem isOpen_iUnion {f : ι → Set X} (h : ∀ i, IsOpen (f i)) : IsOpen (⋃ i, f i) :=
  sorry

-- (Mathlib writes `⋃ i ∈ s, f i`, notation for the same term)
theorem isOpen_biUnion {s : Set α} {f : α → Set X} (h : ∀ i ∈ s, IsOpen (f i)) :
    IsOpen (⋃ i, ⋃ (_ : i ∈ s), f i) :=
  sorry

theorem Set.Finite.isOpen_sInter {s : Set (Set X)} (hs : s.Finite) (h : ∀ t ∈ s, IsOpen t) :
    IsOpen (⋂₀ s) :=
  sorry

-- (Mathlib writes `⋂ i ∈ s, f i`, notation for the same term)
theorem Set.Finite.isOpen_biInter {s : Set α} {f : α → Set X} (hs : s.Finite)
    (h : ∀ i ∈ s, IsOpen (f i)) : IsOpen (⋂ i, ⋂ (_ : i ∈ s), f i) :=
  sorry

theorem isOpen_compl_iff : IsOpen sᶜ ↔ IsClosed s :=
  sorry

theorem isClosed_empty : IsClosed (∅ : Set X) :=
  sorry

theorem isClosed_univ : IsClosed (univ : Set X) :=
  sorry

theorem IsClosed.union (h₁ : IsClosed s₁) (h₂ : IsClosed s₂) : IsClosed (s₁ ∪ s₂) :=
  sorry

theorem isClosed_sInter {s : Set (Set X)} (h : ∀ t ∈ s, IsClosed t) : IsClosed (⋂₀ s) :=
  sorry

theorem isClosed_iInter {f : ι → Set X} (h : ∀ i, IsClosed (f i)) : IsClosed (⋂ i, f i) :=
  sorry

-- (Mathlib writes `⋂ i ∈ s, f i`, notation for the same term)
theorem isClosed_biInter {s : Set α} {f : α → Set X} (h : ∀ i ∈ s, IsClosed (f i)) :
    IsClosed (⋂ i, ⋂ (_ : i ∈ s), f i) :=
  sorry

-- (Mathlib writes `⋃ i ∈ s, f i`, notation for the same term)
theorem Set.Finite.isClosed_biUnion {s : Set α} {f : α → Set X} (hs : s.Finite)
    (h : ∀ i ∈ s, IsClosed (f i)) : IsClosed (⋃ i, ⋃ (_ : i ∈ s), f i) :=
  sorry

theorem Set.Finite.isClosed_sUnion {s : Set (Set X)} (hs : s.Finite) (h : ∀ t ∈ s, IsClosed t) :
    IsClosed (⋃₀ s) :=
  sorry

theorem isClosed_compl_iff : IsClosed sᶜ ↔ IsOpen s :=
  sorry

theorem IsOpen.sdiff (h₁ : IsOpen s) (h₂ : IsClosed t) : IsOpen (s \ t) :=
  sorry

theorem IsClosed.inter (h₁ : IsClosed s₁) (h₂ : IsClosed s₂) : IsClosed (s₁ ∩ s₂) :=
  sorry

theorem IsClosed.sdiff (h₁ : IsClosed s) (h₂ : IsOpen t) : IsClosed (s \ t) :=
  sorry

section Pred

variable {p₁ p₂ : X → Prop}

theorem isOpen_const {p : Prop} : IsOpen {_x : X | p} :=
  sorry

theorem IsOpen.and : IsOpen {x | p₁ x} → IsOpen {x | p₂ x} → IsOpen {x | p₁ x ∧ p₂ x} :=
  sorry

theorem isClosed_const {p : Prop} : IsClosed {_x : X | p} :=
  sorry

theorem IsClosed.and : IsClosed {x | p₁ x} → IsClosed {x | p₂ x} → IsClosed {x | p₁ x ∧ p₂ x} :=
  sorry

theorem IsClosed.not {p : X → Prop} : IsClosed {a | p a} → IsOpen {a | ¬p a} :=
  sorry

theorem isClosed_imp {p q : X → Prop} (hp : IsOpen {x | p x}) (hq : IsClosed {x | q x}) :
    IsClosed {x | p x → q x} :=
  sorry

end Pred

theorem IsOpen.isLocallyClosed (hs : IsOpen s) : IsLocallyClosed s :=
  sorry

theorem IsClosed.isLocallyClosed (hs : IsClosed s) : IsLocallyClosed s :=
  sorry

end My
