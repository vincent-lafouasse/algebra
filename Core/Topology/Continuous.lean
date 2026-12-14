import Core.Topology.Basic
import Core.Topology.Closure
import Core.Data.Set.Function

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

theorem continuous_congr {g : X → Y} (h : ∀ x, f x = g x) : Continuous f ↔ Continuous g :=
  sorry

theorem Continuous.congr {g : X → Y} (h : Continuous f) (h' : ∀ x, f x = g x) : Continuous g :=
  sorry

theorem continuous_id' : Continuous λ (x : X) => x :=
  sorry

theorem Continuous.comp' {g : Y → Z} (hg : Continuous g) (hf : Continuous f) :
    Continuous λ x => g (f x) :=
  sorry

theorem continuous_of_const (h : ∀ x y, f x = f y) : Continuous f :=
  sorry

/-! ### Continuity against interior and closure -/

section Closure

variable {s : Set X} {x : X}

theorem preimage_interior_subset_interior_preimage {t : Set Y} (hf : Continuous f) :
    f ⁻¹' interior t ⊆ interior (f ⁻¹' t) :=
  sorry

theorem continuous_iff_preimage_interior_subset_interior_preimage :
    Continuous f ↔ ∀ s, f ⁻¹' (interior s) ⊆ interior (f ⁻¹' s) :=
  sorry

theorem Continuous.closure_preimage_subset (hf : Continuous f) (t : Set Y) :
    closure (f ⁻¹' t) ⊆ f ⁻¹' closure t :=
  sorry

theorem Continuous.frontier_preimage_subset (hf : Continuous f) (t : Set Y) :
    frontier (f ⁻¹' t) ⊆ f ⁻¹' frontier t :=
  sorry

theorem image_closure_subset_closure_image (h : Continuous f) :
    f '' closure s ⊆ closure (f '' s) :=
  sorry

theorem closure_image_closure (h : Continuous f) : closure (f '' closure s) = closure (f '' s) :=
  sorry

theorem closure_subset_preimage_closure_image (h : Continuous f) :
    closure s ⊆ f ⁻¹' closure (f '' s) :=
  sorry

theorem continuous_iff_image_closure_subset_closure_image :
    Continuous f ↔ ∀ s, f '' closure s ⊆ closure (f '' s) :=
  sorry

theorem map_mem_closure {t : Set Y} (hf : Continuous f) (hx : x ∈ closure s)
    (ht : MapsTo f s t) : f x ∈ closure t :=
  sorry

protected theorem Set.MapsTo.closure {t : Set Y} (h : MapsTo f s t) (hc : Continuous f) :
    MapsTo f (closure s) (closure t) :=
  sorry

theorem Continuous.range_subset_closure_image_dense (hf : Continuous f) (hs : Dense s) :
    range f ⊆ closure (f '' s) :=
  sorry

end Closure

/-! ### Dense range -/

section DenseRange

variable {α : Type w}

theorem Function.Surjective.denseRange {f : α → Y} (hf : Function.Surjective f) : DenseRange f :=
  sorry

theorem denseRange_id : DenseRange (id : X → X) :=
  sorry

theorem denseRange_iff_closure_range {f : α → Y} : DenseRange f ↔ closure (range f) = univ :=
  sorry

theorem DenseRange.closure_range {f : α → Y} (h : DenseRange f) : closure (range f) = univ :=
  sorry

theorem DenseRange.comp {g : Y → Z} {f : α → Y} (hg : DenseRange g) (hf : DenseRange f)
    (cg : Continuous g) : DenseRange (g ∘ f) :=
  sorry

theorem DenseRange.nonempty_iff {f : α → Y} (hf : DenseRange f) : Nonempty α ↔ Nonempty Y :=
  sorry

theorem DenseRange.nonempty {f : α → Y} [Nonempty Y] (hf : DenseRange f) : Nonempty α :=
  sorry

theorem DenseRange.dense_image {s : Set X} (hf' : DenseRange f) (hf : Continuous f)
    (hs : Dense s) : Dense (f '' s) :=
  sorry

end DenseRange

theorem Equiv.continuous_symm_iff (e : X ≃ Y) : Continuous e.symm ↔ IsOpenMap e :=
  sorry

end My
