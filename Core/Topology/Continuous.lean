import Core.Topology.Basic

/-! # Continuous maps

Mathlib: [`Mathlib/Topology/Continuous.lean`](https://github.com/leanprover-community/mathlib4/blob/81afe3a0946c01d15986110352287a067ed4f2e4/Mathlib/Topology/Continuous.lean).

`continuous_def` is the interface of the `Continuous` structure. Continuity is equivalently
about closed sets (`continuous_iff_isClosed`), since preimages commute with complements. The
pointwise notion `ContinuousAt` is a statement about neighbourhood filters and waits for them;
Mathlib proves `continuous_const` through it, but its statement needs only open sets. -/

universe u v w

namespace My

open Set
variable {X : Type u} {Y : Type v} {Z : Type w}

theorem continuous_def {_ : TopologicalSpace X} {_ : TopologicalSpace Y} {f : X → Y} :
    Continuous f ↔ ∀ s, IsOpen s → IsOpen (f ⁻¹' s) :=
  sorry

variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {f : X → Y}

theorem IsOpen.preimage (hf : Continuous f) {t : Set Y} (h : IsOpen t) : IsOpen (f ⁻¹' t) :=
  sorry

theorem continuous_id : Continuous (id : X → X) :=
  sorry

theorem Continuous.comp {g : Y → Z} (hg : Continuous g) (hf : Continuous f) : Continuous (g ∘ f) :=
  sorry

theorem continuous_const {y : Y} : Continuous λ _ : X => y :=
  sorry

theorem continuous_iff_isClosed : Continuous f ↔ ∀ s, IsClosed s → IsClosed (f ⁻¹' s) :=
  sorry

theorem IsClosed.preimage (hf : Continuous f) {t : Set Y} (h : IsClosed t) : IsClosed (f ⁻¹' t) :=
  sorry

end My
