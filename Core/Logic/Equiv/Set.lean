import Core.Logic.Equiv
import Core.Data.Set.Image

/-! # Equivalences and sets

Mathlib: `Mathlib/Logic/Equiv/Set.lean`.

For an equivalence `e : α ≃ β`, taking the image under `e` is taking the preimage under
`e.symm`. -/

universe u v

namespace My

namespace Equiv

variable {α : Type u} {β : Type v}

theorem image_eq_preimage_symm (e : α ≃ β) (s : Set α) : e '' s = e.symm ⁻¹' s :=
  have h := Set.image_eq_preimage_of_inverse e.left_inv e.right_inv
  congrFun h s

theorem range_eq_univ (e : α ≃ β) : Set.range e = Set.univ :=
  sorry

theorem image_symm_eq_preimage (e : α ≃ β) (s : Set β) : e.symm '' s = e ⁻¹' s :=
  sorry

protected theorem symm_image_subset (e : α ≃ β) (s : Set α) (t : Set β) :
    e.symm '' t ⊆ s ↔ t ⊆ e '' s :=
  sorry

protected theorem subset_symm_image (e : α ≃ β) (s : Set α) (t : Set β) :
    s ⊆ e.symm '' t ↔ e '' s ⊆ t :=
  sorry

theorem symm_image_image (e : α ≃ β) (s : Set α) : e.symm '' (e '' s) = s :=
  sorry

theorem image_symm_image (e : α ≃ β) (s : Set β) : e '' (e.symm '' s) = s :=
  sorry

theorem eq_image_iff_symm_image_eq (e : α ≃ β) (s : Set α) (t : Set β) :
    t = e '' s ↔ e.symm '' t = s :=
  sorry

theorem image_preimage (e : α ≃ β) (s : Set β) : e '' (e ⁻¹' s) = s :=
  sorry

theorem preimage_image (e : α ≃ β) (s : Set α) : e ⁻¹' (e '' s) = s :=
  sorry

protected theorem image_compl (f : α ≃ β) (s : Set α) : f '' sᶜ = (f '' s)ᶜ :=
  sorry

theorem symm_preimage_preimage (e : α ≃ β) (s : Set β) : e.symm ⁻¹' (e ⁻¹' s) = s :=
  sorry

theorem preimage_symm_preimage (e : α ≃ β) (s : Set α) : e ⁻¹' (e.symm ⁻¹' s) = s :=
  sorry

theorem preimage_subset (e : α ≃ β) (s t : Set β) : e ⁻¹' s ⊆ e ⁻¹' t ↔ s ⊆ t :=
  sorry

theorem image_subset (e : α ≃ β) (s t : Set α) : e '' s ⊆ e '' t ↔ s ⊆ t :=
  sorry

theorem image_eq_iff_eq (e : α ≃ β) (s t : Set α) : e '' s = e '' t ↔ s = t :=
  sorry

theorem preimage_eq_iff_eq_image (e : α ≃ β) (s : Set β) (t : Set α) :
    e ⁻¹' s = t ↔ s = e '' t :=
  sorry

theorem eq_preimage_iff_image_eq (e : α ≃ β) (s : Set α) (t : Set β) :
    s = e ⁻¹' t ↔ e '' s = t :=
  sorry

/-! ### Equivalences onto images and ranges -/

-- `s` and its image under `e`
def image (e : α ≃ β) (s : Set α) : s ≃ e '' s :=
  sorry

-- (Mathlib generates this with `simps`)
theorem image_apply_coe (e : α ≃ β) (s : Set α) (x : s) : (e.image s x : β) = e x :=
  sorry

-- a set of `α` and a set of `β`, through `e`
def setCongr (e : α ≃ β) : Set α ≃ Set β :=
  sorry

-- (Mathlib generates this with `simps`)
theorem setCongr_apply (e : α ≃ β) (s : Set α) : e.setCongr s = e '' s :=
  sorry

-- `f` with its codomain cut down to its range, inverted by choice
noncomputable def ofInjective (f : α → β) (hf : Function.Injective f) : α ≃ Set.range f :=
  sorry

-- (Mathlib generates this with `simps!`)
theorem ofInjective_apply (f : α → β) (hf : Function.Injective f) (a : α) :
    (ofInjective f hf a : β) = f a :=
  sorry

theorem apply_ofInjective_symm {f : α → β} (hf : Function.Injective f) (b : Set.range f) :
    f ((ofInjective f hf).symm b) = b :=
  sorry

theorem ofInjective_symm_apply {f : α → β} (hf : Function.Injective f) (a : α) :
    (ofInjective f hf).symm ⟨f a, ⟨a, rfl⟩⟩ = a :=
  sorry

end Equiv

namespace Set

theorem mem_image_equiv {α : Type u} {β : Type v} {S : Set α} {f : α ≃ β} {x : β} :
    x ∈ f '' S ↔ f.symm x ∈ S :=
  sorry

end Set

end My
