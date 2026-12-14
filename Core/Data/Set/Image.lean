import Core.Data.Set
import Core.Order.GaloisConnection.Defs

/-! # Images, preimages, ranges

Mathlib: `Mathlib/Data/Set/Defs.lean` and `Mathlib/Data/Set/Operations.lean` (the definitions),
`Mathlib/Data/Set/Image.lean` (the lemmas).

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

def image (f : α → β) (s : Set α) : Set β :=
  {b | ∃ a, a ∈ s ∧ f a = b}

def preimage (f : α → β) (t : Set β) : Set α :=
  {a | f a ∈ t}

def range (f : α → β) : Set β :=
  {b | ∃ a, f a = b}

/-- `f '' s`: the image of `s` under `f` -/
infixl:80 " '' " => image

/-- `f ⁻¹' t`: the preimage of `t` under `f` -/
infixl:80 " ⁻¹' " => preimage

/-! ### Membership: the interface -/

-- `∃ x ∈ s, P` is `∃ x, x ∈ s ∧ P`
theorem mem_image (f : α → β) (s : Set α) (y : β) : y ∈ f '' s ↔ ∃ x ∈ s, f x = y :=
  Iff.rfl

theorem mem_image_of_mem (f : α → β) {x : α} {s : Set α} (h : x ∈ s) : f x ∈ f '' s :=
  ⟨x, ⟨h, rfl⟩⟩

theorem mem_preimage {f : α → β} {t : Set β} {a : α} : a ∈ f ⁻¹' t ↔ f a ∈ t :=
  Iff.rfl

theorem mem_range {f : α → β} {y : β} : y ∈ range f ↔ ∃ x, f x = y :=
  Iff.rfl

theorem mem_range_self {f : α → β} (x : α) : f x ∈ range f :=
  ⟨x, rfl⟩

/-! ### Corestriction to the range

Mathlib: `Set.rangeFactorization` (`Data/Set/Operations.lean`), its lemmas in `Data/Set/Image.lean`.
`f` with its codomain cut down to its image: same values, now landing in `↥(range f)`, and onto. -/

def rangeFactorization (f : α → β) : α → range f := λ x => ⟨f x, ⟨x, rfl⟩⟩

theorem rangeFactorization_coe (f : α → β) (a : α) : (rangeFactorization f a : β) = f a :=
  rfl

theorem rangeFactorization_surjective (f : α → β) : Function.Surjective (rangeFactorization f) := by
  intro ⟨y, ⟨x, hx⟩⟩
  exists x
  apply Subtype.ext
  show f x = y
  exact hx

/-! ### Monotonicity and the adjunction -/

-- the image is the smallest set whose preimage contains `s`
-- a barely concealed Galois connection
theorem image_subset_iff {f : α → β} {s : Set α} {t : Set β} : f '' s ⊆ t ↔ s ⊆ f ⁻¹' t := by
  apply Iff.intro
  · exact λ h _ h' => h (mem_image_of_mem f h')
  · intro h y ⟨x, ⟨hxs, hfx⟩⟩
    subst hfx
    exact h hxs

theorem preimage_subset_iff {f : α → β} {s : Set α} {t : Set β} :
    f ⁻¹' t ⊆ s ↔ ∀ (a : α), f a ∈ t → a ∈ s := by
  apply Iff.intro
  · exact λ h x hfx => h <| mem_preimage.mpr hfx
  · exact λ h x hx => h x hx

theorem subset_preimage_image (f : α → β) (s : Set α) : s ⊆ f ⁻¹' (f '' s) :=
  image_subset_iff.mp (Subset.refl (f '' s))

theorem image_mono {f : α → β} {s t : Set α} (h : s ⊆ t) : f '' s ⊆ f '' t := by
  rw [image_subset_iff (s := s) (t := f '' t)]
  exact Subset.trans h (subset_preimage_image f t)

theorem image_preimage_subset (f : α → β) (t : Set β) : f '' (f ⁻¹' t) ⊆ t :=
  image_subset_iff.mpr (Subset.refl (f ⁻¹' t))

theorem preimage_mono {f : α → β} {s t : Set β} (h : s ⊆ t) : f ⁻¹' s ⊆ f ⁻¹' t := by
  rw [← image_subset_iff (s := f ⁻¹' s) (t := t)]
  exact Subset.trans (image_preimage_subset f s) h

-- the two inclusions above become equalities under the right hypothesis on `f`.
theorem preimage_image_eq {f : α → β} (s : Set α) (hf : Function.Injective f) :
    f ⁻¹' (f '' s) = s := by
  refine Subset.antisymm ?_ (subset_preimage_image f s)
  intro x ⟨x', ⟨h, he⟩⟩
  replace he := hf he
  subst he
  exact h

theorem image_preimage_eq {f : α → β} (t : Set β) (hf : Function.Surjective f) :
    f '' (f ⁻¹' t) = t := by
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

theorem preimage_comp {g : β → γ} {f : α → β} {u : Set γ} : g ∘ f ⁻¹' u = f ⁻¹' (g ⁻¹' u) :=
  Set.Subset.antisymm (λ _ => mem_preimage.mp) (λ _ => mem_preimage.mp)

end Set

namespace Function

variable {α : Type u} {β : Type v}

-- a left inverse undoes an image
-- (Mathlib: `Function.LeftInverse.image_image`, in `Mathlib/Data/Set/Image.lean`)
theorem LeftInverse.image_image {f : α → β} {g : β → α} (h : Function.LeftInverse g f)
    (s : Set α) : g '' (f '' s) = s :=
  sorry

end Function

namespace Set

variable {α : Type u} {β : Type v} {γ : Type w}

theorem image_subset_preimage_of_inverse {f : α → β} {g : β → α} (h : Function.LeftInverse g f)
    (s : Set α) : f '' s ⊆ g ⁻¹' s := by
  have hcomp : g ∘ f = id := Function.LeftInverse.id h
  rw [← @image_subset_iff, ← @image_comp, hcomp, image_id]
  exact le_refl s

theorem preimage_subset_image_of_inverse {f : α → β} {g : β → α} (h : Function.LeftInverse g f)
    (s : Set β) : f ⁻¹' s ⊆ g '' s := by
  have hcomp : g ∘ f = id := Function.RightInverse.id h
  replace h : f ⁻¹' s = g '' (f '' (f ⁻¹' s)) := by rw [← @image_comp, hcomp, image_id]
  have h' : g '' (f '' (f ⁻¹' s)) ⊆ g '' s := image_mono (f := g) <| image_preimage_subset f s
  rw [← h] at h'
  exact h'

-- with a two-sided inverse `g`, taking the image under `f` is taking the preimage under `g`
-- (Mathlib: `Mathlib/Data/Set/Image.lean`)
theorem image_eq_preimage_of_inverse {f : α → β} {g : β → α} (h₁ : Function.LeftInverse g f)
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

protected theorem image_preimage {f : α → β} : GaloisConnection (image f) (preimage f) := λ _s _t =>
  image_subset_iff

/-! ### `∩`, `∪`, `∅`, `univ`, `{a}` -/

theorem preimage_inter {f : α → β} {s t : Set β} : f ⁻¹' (s ∩ t) = f ⁻¹' s ∩ f ⁻¹' t :=
  Set.Subset.antisymm (λ _ ⟨hs, ht⟩ => ⟨hs, ht⟩) (λ _ ⟨hs, ht⟩ => ⟨hs, ht⟩)

theorem preimage_union {f : α → β} {s t : Set β} : f ⁻¹' (s ∪ t) = f ⁻¹' s ∪ f ⁻¹' t := by
  apply Set.Subset.antisymm
  · intro _ h
    exact
      match h with
      | Or.inl hs => Or.inl hs
      | Or.inr ht => Or.inr ht
  · intro _ h
    exact
      match h with
      | Or.inl hs => Or.inl hs
      | Or.inr ht => Or.inr ht

theorem preimage_univ {f : α → β} : f ⁻¹' univ = univ :=
  Set.Subset.antisymm (λ _ _ => Set.mem_univ _) (λ _ _ => Set.mem_univ _)

theorem image_union (f : α → β) (s t : Set α) : f '' (s ∪ t) = f '' s ∪ f '' t := by
  apply Set.Subset.antisymm
  · intro y ⟨x, ⟨hx, hf⟩⟩
    exact
      match hx with
      | Or.inl hs => Or.inl ⟨x, ⟨hs, hf⟩⟩
      | Or.inr ht => Or.inr ⟨x, ⟨ht, hf⟩⟩
  · intro y h
    match h with
    | Or.inl ⟨x, ⟨hs, hf⟩⟩ =>
      exists x; exact ⟨Or.inl hs, hf⟩
    | Or.inr ⟨x, ⟨ht, hf⟩⟩ =>
      exists x; exact ⟨Or.inr ht, hf⟩

-- only `⊆`: two different points of `s` and `t` can have the same image
theorem image_inter_subset (f : α → β) (s t : Set α) : f '' (s ∩ t) ⊆ f '' s ∩ f '' t :=
  λ _ ⟨x, ⟨⟨hs, ht⟩, hf⟩⟩ => ⟨⟨x, ⟨hs, hf⟩⟩, ⟨x, ⟨ht, hf⟩⟩⟩

theorem image_inter {f : α → β} {s t : Set α} (hf : Function.Injective f) :
    f '' (s ∩ t) = f '' s ∩ f '' t := by
  refine Set.Subset.antisymm (image_inter_subset f s t) ?_
  intro y ⟨⟨x, ⟨hs, hfx⟩⟩, ⟨x', ⟨ht, hfx'⟩⟩⟩
  have he := hf (Eq.trans hfx hfx'.symm)
  subst he
  exists x

theorem image_empty (f : α → β) : f '' ∅ = ∅ := by
  apply Set.Subset.antisymm
  · intro y ⟨x, ⟨x_in_empty, hf⟩⟩
    exact False.elim x_in_empty
  · intro y y_in_empty
    exact False.elim y_in_empty

theorem image_singleton {f : α → β} {a : α} : f '' {a} = {f a} := by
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

theorem image_univ {f : α → β} : f '' univ = range f := by
  apply Set.Subset.antisymm
  · intro y ⟨x, ⟨_, hf⟩⟩
    exists x
  · intro y ⟨x, hf⟩
    exists x

theorem range_eq_univ {f : α → β} : range f = univ ↔ Function.Surjective f := by
  rw [eq_univ_iff_forall]
  exact forall_congr' λ _ => mem_range

end Set

end My
