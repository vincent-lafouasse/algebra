import Core.Data.Set
import Core.Order.GaloisConnection.Defs

/-! # Images, preimages, ranges

Mathlib: `Mathlib/Data/Set/Image.lean`. The definitions and their membership lemmas are in
`Data/Set` (Mathlib: `Data/Set/Defs`, `Data/Set/Operations`).

For `f : α → β`:
- `f '' s` is the image of `s : Set α`, the set of values `f x` with `x ∈ s`;
- `f ⁻¹' t` is the preimage of `t : Set β`, the set of `x` with `f x ∈ t`;
- `range f` is the image of everything.

Preimage is the well-behaved one: it commutes with `∩` and `∪` on the nose. Image commutes
with `∪` but only gets `⊆` for `∩`; equality needs `f` injective.

`image_subset_iff`: `f '' s ⊆ t ↔ s ⊆ f ⁻¹' t`. -/

universe u v w

namespace My

namespace Set

variable {α : Type u} {β : Type v} {γ : Type w}
variable {f : α → β} {g : β → γ}

/-! ### Corestriction to the range

`Set.rangeFactorization f` (in `Data/Set`): `f` with its codomain cut down to its image, same
values, now landing in `↥(range f)`. -/

theorem rangeFactorization_coe (f : α → β) (a : α) : (rangeFactorization f a : β) = f a :=
  rfl

/-! ### Monotonicity and the adjunction -/

-- the image is the smallest set whose preimage contains `s`
-- a barely concealed Galois connection
theorem image_subset_iff {s : Set α} {t : Set β} : f '' s ⊆ t ↔ s ⊆ f ⁻¹' t := by
  apply Iff.intro
  · exact λ h _ h' => h (mem_image_of_mem f h')
  · intro h y ⟨x, ⟨hxs, hfx⟩⟩
    subst hfx
    exact h hxs

theorem preimage_subset_iff {s : Set α} {t : Set β} : f ⁻¹' t ⊆ s ↔ ∀ (a : α), f a ∈ t → a ∈ s := by
  apply Iff.intro
  · exact λ h x hfx => h <| mem_preimage.mpr hfx
  · exact λ h x hx => h x hx

theorem subset_preimage_image (f : α → β) (s : Set α) : s ⊆ f ⁻¹' (f '' s) :=
  image_subset_iff.mp (Subset.refl (f '' s))

theorem image_mono {s t : Set α} (h : s ⊆ t) : f '' s ⊆ f '' t := by
  rw [image_subset_iff (s := s) (t := f '' t)]
  exact Subset.trans h (subset_preimage_image f t)

theorem image_preimage_subset (f : α → β) (t : Set β) : f '' (f ⁻¹' t) ⊆ t :=
  image_subset_iff.mpr (Subset.refl (f ⁻¹' t))

theorem preimage_mono {s t : Set β} (h : s ⊆ t) : f ⁻¹' s ⊆ f ⁻¹' t := by
  rw [← image_subset_iff (s := f ⁻¹' s) (t := t)]
  exact Subset.trans (image_preimage_subset f s) h

-- the two inclusions above become equalities under the right hypothesis on `f`.
theorem preimage_image_eq (s : Set α) (hf : Function.Injective f) : f ⁻¹' (f '' s) = s := by
  refine Subset.antisymm ?_ (subset_preimage_image f s)
  intro x ⟨x', ⟨h, he⟩⟩
  replace he := hf he
  subst he
  exact h

theorem image_preimage_eq (t : Set β) (hf : Function.Surjective f) : f '' (f ⁻¹' t) = t := by
  refine Subset.antisymm (image_preimage_subset f t) ?_
  intro y h
  obtain ⟨x, hx⟩ := hf y
  subst hx
  exact mem_image_of_mem f h

/-! ### Identity and composition -/

theorem preimage_id {s : Set α} : id ⁻¹' s = s :=
  Subset.antisymm (λ _ h => h) (λ _ h => h) -- the KI combinator

theorem image_id (s : Set α) : id '' s = s :=
  calc
    id '' s
    _ = id '' (id ⁻¹' s) := by rw [preimage_id]
    _ = s := by rw [image_preimage_eq s Function.bijective_id.surjective]

theorem image_comp (g : β → γ) (f : α → β) (s : Set α) : g ∘ f '' s = g '' (f '' s) := by
  apply Set.Subset.antisymm
  · intro y ⟨a, ⟨_, hgof⟩⟩
    rw [Function.comp_apply] at hgof
    exists f a
    refine And.intro ?_ hgof
    exists a
  · intro y ⟨b, ⟨⟨a, ⟨ha, hf⟩⟩, hg⟩⟩
    refine ⟨a, ha, ?_⟩
    rw [Function.comp_apply]
    rw [hf]
    exact hg

theorem preimage_comp {u : Set γ} : g ∘ f ⁻¹' u = f ⁻¹' (g ⁻¹' u) :=
  Set.Subset.antisymm (λ _ => mem_preimage.mp) (λ _ => mem_preimage.mp)

end Set

namespace Function

variable {α : Type u} {β : Type v} {f : α → β} {g : β → α}

-- a left inverse undoes an image
-- (Mathlib: `Function.LeftInverse.image_image`, in `Mathlib/Data/Set/Image.lean`)
theorem LeftInverse.image_image (h : Function.LeftInverse g f) (s : Set α) : g '' (f '' s) = s := by
  have hcomp : g ∘ f = id := Function.LeftInverse.id h
  rw [← @Set.image_comp, hcomp, Set.image_id]

end Function

namespace Set

variable {α : Type u} {β : Type v} {γ : Type w}
variable {f : α → β} {g : β → α}

theorem image_subset_preimage_of_inverse (h : Function.LeftInverse g f) (s : Set α) :
    f '' s ⊆ g ⁻¹' s :=
  image_subset_iff.mp <| Function.LeftInverse.image_image h s |> le_of_eq

theorem preimage_subset_image_of_inverse (h : Function.LeftInverse g f) (s : Set β) :
    f ⁻¹' s ⊆ g '' s := by
  have h' : g '' (f '' (f ⁻¹' s)) ⊆ g '' s := image_mono (f := g) <| image_preimage_subset f s
  rw [Function.LeftInverse.image_image h (f ⁻¹' s)] at h'
  exact h'

-- with a two-sided inverse `g`, taking the image under `f` is taking the preimage under `g`
-- (Mathlib: `Mathlib/Data/Set/Image.lean`)
theorem image_eq_preimage_of_inverse (h₁ : Function.LeftInverse g f)
    (h₂ : Function.RightInverse g f) : image f = preimage g := by
  funext s
  apply Subset.antisymm
  exact image_subset_preimage_of_inverse h₁ s
  exact preimage_subset_image_of_inverse h₂ s

/-! ### The adjunction, as a Galois connection

(Mathlib: `Mathlib/Data/Set/Lattice/Image.lean`.) `image_subset_iff` is exactly the
statement of `GaloisConnection (image f) (preimage f)`, `⊆` being `≤` on sets. Through it,
`subset_preimage_image` is `le_u_l`, `image_preimage_subset` is `l_u_le`, and `image_mono`,
`preimage_mono` are `monotone_l`, `monotone_u`. -/

protected theorem image_preimage : GaloisConnection (image f) (preimage f) := λ _s _t =>
  image_subset_iff

/-! ### `∩`, `∪`, `∅`, `univ`, `{a}` -/

theorem preimage_inter {s t : Set β} : f ⁻¹' (s ∩ t) = f ⁻¹' s ∩ f ⁻¹' t :=
  Set.Subset.antisymm (λ _ ⟨hs, ht⟩ => ⟨hs, ht⟩) (λ _ ⟨hs, ht⟩ => ⟨hs, ht⟩)

theorem preimage_union {s t : Set β} : f ⁻¹' (s ∪ t) = f ⁻¹' s ∪ f ⁻¹' t := by
  apply Set.Subset.antisymm
  · exact λ _ h =>
      match h with
      | Or.inl hs => Or.inl hs
      | Or.inr ht => Or.inr ht
  · exact λ _ h =>
      match h with
      | Or.inl hs => Or.inl hs
      | Or.inr ht => Or.inr ht

theorem preimage_univ : f ⁻¹' univ = univ :=
  Set.Subset.antisymm (λ _ _ => Set.mem_univ _) (λ _ _ => Set.mem_univ _)

theorem image_union (f : α → β) (s t : Set α) : f '' (s ∪ t) = f '' s ∪ f '' t := by
  apply Set.Subset.antisymm
  · exact λ y ⟨x, ⟨hx, hf⟩⟩ =>
      match hx with
      | Or.inl hs => Or.inl ⟨x, ⟨hs, hf⟩⟩
      | Or.inr ht => Or.inr ⟨x, ⟨ht, hf⟩⟩
  · exact λ y h =>
      match h with
      | Or.inl ⟨x, ⟨hs, hf⟩⟩ => Exists.intro x ⟨Or.inl hs, hf⟩
      | Or.inr ⟨x, ⟨ht, hf⟩⟩ => Exists.intro x ⟨Or.inr ht, hf⟩

-- only `⊆`: two different points of `s` and `t` can have the same image
theorem image_inter_subset (f : α → β) (s t : Set α) : f '' (s ∩ t) ⊆ f '' s ∩ f '' t :=
  λ _ ⟨x, ⟨⟨hs, ht⟩, hf⟩⟩ => ⟨⟨x, ⟨hs, hf⟩⟩, ⟨x, ⟨ht, hf⟩⟩⟩

theorem image_inter {s t : Set α} (hf : Function.Injective f) : f '' (s ∩ t) = f '' s ∩ f '' t := by
  refine Set.Subset.antisymm (image_inter_subset f s t) ?_
  intro y ⟨⟨x, ⟨hs, hfx⟩⟩, ⟨x', ⟨ht, hfx'⟩⟩⟩
  have he := hf (Eq.trans hfx hfx'.symm)
  subst he
  exists x

theorem image_empty (f : α → β) : f '' ∅ = ∅ := by
  apply Set.Subset.antisymm
  · exact λ y ⟨x, ⟨x_in_empty, hf⟩⟩ => False.elim x_in_empty
  · exact λ y y_in_empty => False.elim y_in_empty

theorem image_singleton {a : α} : f '' {a} = {f a} := by
  apply Set.Subset.antisymm
  · intro y ⟨x, ⟨hx, hf⟩⟩
    rw [mem_singleton_iff] at hx
    rw [mem_singleton_iff]
    rw [hx] at hf
    exact Eq.symm hf
  · intro y h
    exists a
    refine And.intro rfl ?_
    rw [mem_singleton_iff] at h
    exact Eq.symm h

theorem image_univ : f '' univ = range f := by
  apply Set.Subset.antisymm
  · intro y ⟨x, ⟨_, hf⟩⟩; exists x
  · intro y ⟨x, hf⟩; exists x

theorem range_eq_univ : range f = univ ↔ Function.Surjective f := by
  rw [eq_univ_iff_forall]
  exact forall_congr' λ _ => mem_range

/-! ### Preimage -/

section More

variable {s t : Set α}

theorem preimage_empty : f ⁻¹' ∅ = ∅ :=
  sorry

theorem preimage_congr {f g : α → β} {s : Set β} (h : ∀ x : α, f x = g x) : f ⁻¹' s = g ⁻¹' s :=
  sorry

theorem preimage_compl {s : Set β} : f ⁻¹' sᶜ = (f ⁻¹' s)ᶜ :=
  sorry

theorem preimage_sdiff (f : α → β) (s t : Set β) : f ⁻¹' (s \ t) = f ⁻¹' s \ f ⁻¹' t :=
  sorry

theorem preimage_ofPred_eq {p : α → Prop} {f : β → α} : f ⁻¹' {a | p a} = {a | p (f a)} :=
  sorry

theorem preimage_preimage {g : β → γ} {f : α → β} {s : Set γ} :
    f ⁻¹' (g ⁻¹' s) = (λ x => g (f x)) ⁻¹' s :=
  sorry

theorem nonempty_of_nonempty_preimage {s : Set β} {f : α → β} (hf : (f ⁻¹' s).Nonempty) :
    s.Nonempty :=
  sorry

theorem preimage_const_of_mem {b : β} {s : Set β} (h : b ∈ s) : (λ _ : α => b) ⁻¹' s = univ :=
  sorry

theorem preimage_const_of_notMem {b : β} {s : Set β} (h : b ∉ s) : (λ _ : α => b) ⁻¹' s = ∅ :=
  sorry

/-! ### Image -/

theorem forall_mem_image {f : α → β} {s : Set α} {p : β → Prop} :
    (∀ y ∈ f '' s, p y) ↔ ∀ ⦃x⦄, x ∈ s → p (f x) :=
  sorry

theorem exists_mem_image {f : α → β} {s : Set α} {p : β → Prop} :
    (∃ y ∈ f '' s, p y) ↔ ∃ x ∈ s, p (f x) :=
  sorry

theorem image_congr {f g : α → β} {s : Set α} (h : ∀ a ∈ s, f a = g a) : f '' s = g '' s :=
  sorry

theorem monotone_image : Monotone (image f) :=
  sorry

theorem image_comp_image {g : β → γ} : image g ∘ image f = image (g ∘ f) :=
  sorry

theorem image_image (g : β → γ) (f : α → β) (s : Set α) :
    g '' (f '' s) = (λ x => g (f x)) '' s :=
  sorry

theorem image_comm {β' : Type v} {f : β → γ} {g : α → β} {f' : α → β'} {g' : β' → γ}
    (h_comm : ∀ a, f (g a) = g' (f' a)) : (s.image g).image f = (s.image f').image g' :=
  sorry

theorem image_sdiff_subset (f : α → β) (s t : Set α) : f '' (s \ t) ⊆ f '' s ∩ f '' tᶜ :=
  sorry

theorem image_univ_of_surjective {ι : Type w} {f : ι → β} (H : Function.Surjective f) :
    f '' univ = univ :=
  sorry

theorem image_eq_empty {f : α → β} {s : Set α} : f '' s = ∅ ↔ s = ∅ :=
  sorry

theorem image_compl_subset {f : α → β} {s : Set α} (H : Function.Injective f) :
    f '' sᶜ ⊆ (f '' s)ᶜ :=
  sorry

theorem subset_image_compl {f : α → β} {s : Set α} (H : Function.Surjective f) :
    (f '' s)ᶜ ⊆ f '' sᶜ :=
  sorry

theorem image_compl_eq {f : α → β} {s : Set α} (H : Function.Bijective f) :
    f '' sᶜ = (f '' s)ᶜ :=
  sorry

theorem image_sdiff {f : α → β} (hf : Function.Injective f) (s t : Set α) :
    f '' (s \ t) = f '' s \ f '' t :=
  sorry

theorem Nonempty.image (f : α → β) {s : Set α} : s.Nonempty → (f '' s).Nonempty :=
  sorry

theorem Nonempty.of_image {f : α → β} {s : Set α} : (f '' s).Nonempty → s.Nonempty :=
  sorry

theorem image_nonempty {f : α → β} {s : Set α} : (f '' s).Nonempty ↔ s.Nonempty :=
  sorry

theorem Nonempty.preimage {s : Set β} (hs : s.Nonempty) {f : α → β}
    (hf : Function.Surjective f) : (f ⁻¹' s).Nonempty :=
  sorry

theorem image_inter_preimage (f : α → β) (s : Set α) (t : Set β) :
    f '' (s ∩ f ⁻¹' t) = f '' s ∩ t :=
  sorry

theorem image_preimage_inter (f : α → β) (s : Set α) (t : Set β) :
    f '' (f ⁻¹' t ∩ s) = t ∩ f '' s :=
  sorry

theorem image_sdiff_preimage {f : α → β} {s : Set α} {t : Set β} :
    f '' (s \ f ⁻¹' t) = f '' s \ t :=
  sorry

theorem subset_image_union (f : α → β) (s : Set α) (t : Set β) :
    f '' (s ∪ f ⁻¹' t) ⊆ f '' s ∪ t :=
  sorry

theorem subset_image_iff {t : Set β} : t ⊆ f '' s ↔ ∃ u, u ⊆ s ∧ f '' u = t :=
  sorry

theorem image_subset_image_iff {f : α → β} (hf : Function.Injective f) :
    f '' s ⊆ f '' t ↔ s ⊆ t :=
  sorry

theorem preimage_injective : Function.Injective (preimage f) ↔ Function.Surjective f :=
  sorry

theorem preimage_surjective : Function.Surjective (preimage f) ↔ Function.Injective f :=
  sorry

theorem image_surjective : Function.Surjective (image f) ↔ Function.Surjective f :=
  sorry

theorem image_injective : Function.Injective (image f) ↔ Function.Injective f :=
  sorry

theorem preimage_eq_iff_eq_image {f : α → β} (hf : Function.Bijective f) {s : Set β}
    {t : Set α} : f ⁻¹' s = t ↔ s = f '' t :=
  sorry

theorem eq_preimage_iff_image_eq {f : α → β} (hf : Function.Bijective f) {s : Set α}
    {t : Set β} : s = f ⁻¹' t ↔ f '' s = t :=
  sorry

/-! ### Range -/

theorem forall_mem_range {p : β → Prop} : (∀ a ∈ range f, p a) ↔ ∀ i, p (f i) :=
  sorry

theorem exists_range_iff {p : β → Prop} : (∃ a ∈ range f, p a) ↔ ∃ i, p (f i) :=
  sorry

theorem subset_range_of_surjective {f : α → β} (h : Function.Surjective f) (s : Set β) :
    s ⊆ range f :=
  sorry

theorem image_subset_range (f : α → β) (s : Set α) : f '' s ⊆ range f :=
  sorry

theorem mem_range_of_mem_image (f : α → β) (s : Set α) {x : β} (h : x ∈ f '' s) :
    x ∈ range f :=
  sorry

-- Mathlib: `ι : Sort*`, here as for `range`
theorem range_comp {ι : Type w} (g : α → β) (f : ι → α) : range (g ∘ f) = g '' range f :=
  sorry

theorem range_subset_iff {s : Set β} : range f ⊆ s ↔ ∀ y, f y ∈ s :=
  sorry

theorem range_comp_subset_range (f : α → β) (g : β → γ) : range (g ∘ f) ⊆ range g :=
  sorry

theorem range_nonempty [Nonempty α] (f : α → β) : (range f).Nonempty :=
  sorry

theorem range_nonempty_iff_nonempty : (range f).Nonempty ↔ Nonempty α :=
  sorry

theorem range_id : range (@id α) = univ :=
  sorry

theorem range_const [Nonempty α] {c : β} : (range λ _ : α => c) = {c} :=
  sorry

theorem preimage_range (f : α → β) : f ⁻¹' range f = univ :=
  sorry

theorem image_preimage_eq_range_inter {f : α → β} {t : Set β} : f '' (f ⁻¹' t) = range f ∩ t :=
  sorry

theorem image_preimage_eq_inter_range {f : α → β} {t : Set β} : f '' (f ⁻¹' t) = t ∩ range f :=
  sorry

theorem image_preimage_eq_of_subset {f : α → β} {s : Set β} (hs : s ⊆ range f) :
    f '' (f ⁻¹' s) = s :=
  sorry

theorem image_preimage_eq_iff {f : α → β} {s : Set β} : f '' (f ⁻¹' s) = s ↔ s ⊆ range f :=
  sorry

theorem preimage_subset_preimage_iff {s t : Set α} {f : β → α} (hs : s ⊆ range f) :
    f ⁻¹' s ⊆ f ⁻¹' t ↔ s ⊆ t :=
  sorry

theorem preimage_inter_range {f : α → β} {s : Set β} : f ⁻¹' (s ∩ range f) = f ⁻¹' s :=
  sorry

theorem preimage_range_inter {f : α → β} {s : Set β} : f ⁻¹' (range f ∩ s) = f ⁻¹' s :=
  sorry

theorem preimage_image_preimage {f : α → β} {s : Set β} : f ⁻¹' (f '' (f ⁻¹' s)) = f ⁻¹' s :=
  sorry

theorem preimage_singleton_nonempty {f : α → β} {y : β} : (f ⁻¹' {y}).Nonempty ↔ y ∈ range f :=
  sorry

theorem preimage_singleton_eq_empty {f : α → β} {y : β} : f ⁻¹' {y} = ∅ ↔ y ∉ range f :=
  sorry

theorem range_subset_singleton {f : α → β} {x : β} : range f ⊆ {x} ↔ f = Function.const α x :=
  sorry

theorem image_eq_range (f : α → β) (s : Set α) : f '' s = range λ x : s => f x :=
  sorry

end More

end Set

namespace Function

variable {α : Type u} {β : Type v} {f : α → β}

theorem Injective.mem_set_image (hf : Function.Injective f) {s : Set α} {a : α} :
    f a ∈ f '' s ↔ a ∈ s :=
  sorry

theorem Injective.image_injective (hf : Function.Injective f) :
    Function.Injective (Set.image f) :=
  sorry

theorem Surjective.preimage_injective (hf : Function.Surjective f) :
    Function.Injective (Set.preimage f) :=
  sorry

theorem Surjective.image_surjective (hf : Function.Surjective f) :
    Function.Surjective (Set.image f) :=
  sorry

theorem Injective.preimage_surjective (hf : Function.Injective f) :
    Function.Surjective (Set.preimage f) :=
  sorry

theorem Surjective.range_comp {ι ι' : Type w} {f : ι → ι'} (hf : Function.Surjective f)
    (g : ι' → α) : Set.range (g ∘ f) = Set.range g :=
  sorry

theorem Injective.mem_range_iff_existsUnique (hf : Function.Injective f) {b : β} :
    b ∈ Set.range f ↔ ∃! a, f a = b :=
  sorry

theorem LeftInverse.preimage_preimage {g : β → α} (h : Function.LeftInverse g f) (s : Set α) :
    f ⁻¹' (g ⁻¹' s) = s :=
  sorry

end Function

end My
