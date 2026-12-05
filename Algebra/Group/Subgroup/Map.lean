import Algebra.Group.Subgroup.Ker
import Algebra.Group.Equiv
import Base.Order.GaloisConnection.Defs

/-! # Image and preimage of a subgroup

Mathlib: `Mathlib/Algebra/Group/Subgroup/Map.lean`.

`map f H` is the image `f(H)`, `comap f K` the preimage `f⁻¹(K)`. Both live in the
`Subgroup` namespace and take the hom first.

Their carriers are the set image `f '' H` and preimage `f ⁻¹' K`, so the set lemmas of
`Base/Data/Set/Image.lean` apply through `coe_map` and `coe_comap`. In particular,
`map_le_iff_le_comap` is `Set.image_subset_iff` read through `coe_subset_coe`. -/

universe u v w

namespace My

variable {G : Type u} {N : Type v} {P : Type w} [Group G] [Group N] [Group P]

namespace Subgroup

def map (f : G →* N) (H : Subgroup G) : Subgroup N where
  carrier := f '' (H : Set G)
  mul_mem' := by
    intro ya yb ⟨xa, hxa, hfa⟩ ⟨xb, hxb, hfb⟩
    refine ⟨xa * xb, H.mul_mem hxa hxb, ?_⟩
    rw [← hfa, ← hfb]
    exact f.map_mul xa xb
  one_mem' := ⟨1, H.one_mem, f.map_one⟩
  inv_mem' := by
    intro y ⟨x, hx, hf⟩
    refine ⟨x⁻¹, H.inv_mem hx, ?_⟩
    rw [f.map_inv]
    rw [inv_inj]
    exact hf

theorem coe_map (f : G →* N) (K : Subgroup G) : (map f K : Set N) = f '' (K : Set G) :=
  rfl

theorem mem_map {f : G →* N} {K : Subgroup G} {y : N} : y ∈ map f K ↔ ∃ x ∈ K, f x = y :=
  Iff.rfl

-- the introduction form: `f x` is in the image of any subgroup containing `x`
theorem mem_map_of_mem (f : G →* N) {K : Subgroup G} {x : G} (hx : x ∈ K) : f x ∈ map f K :=
  Exists.intro x <| And.intro hx rfl

-- under an isomorphism, membership in the image is membership of the preimage point: no `∃`
theorem mem_map_equiv {f : G ≃* N} {K : Subgroup G} {x : N} :
    x ∈ map f.toMonoidHom K ↔ f.symm x ∈ K := by
  apply Iff.intro
  · intro ⟨g, ⟨hK, hf⟩⟩
    rw [← hf]
    rw [MulEquiv.coe_toMonoidHom]
    rw [MulEquiv.symm_apply_apply f]
    exact hK
  · intro h
    refine ⟨f.symm x, ⟨h, ?_⟩⟩
    rw [MulEquiv.coe_toMonoidHom]
    rw [MulEquiv.apply_symm_apply]

def comap (f : G →* N) (K : Subgroup N) : Subgroup G where
  carrier := f ⁻¹' (K : Set N)
  mul_mem' := by
    intro _ _ ha hb
    rw [Set.mem_preimage]
    rw [f.map_mul]
    exact K.mul_mem ha hb
  one_mem' := by
    rw [Set.mem_preimage]
    rw [f.map_one]
    exact K.one_mem
  inv_mem' := by
    intro x hx
    rw [Set.mem_preimage]
    rw [f.map_inv]
    exact K.inv_mem hx

theorem coe_comap (K : Subgroup N) (f : G →* N) : (comap f K : Set G) = f ⁻¹' (K : Set N) :=
  rfl

theorem mem_comap {K : Subgroup N} {f : G →* N} {x : G} : x ∈ comap f K ↔ f x ∈ K :=
  Iff.rfl

theorem map_id (K : Subgroup G) : map (MonoidHom.id G) K = K := by
  apply SetLike.ext' -- now prove eq of carriers; we can dip down to sets
  show id '' (K : Set G) = (K : Set G)
  rw [Set.image_id]

theorem map_map (K : Subgroup G) (g : N →* P) (f : G →* N) : map g (map f K) = map (g ∘* f) K := by
  apply SetLike.ext'
  show g '' (f '' K) = g ∘ f '' K
  rw [Set.image_comp]

theorem comap_comap (K : Subgroup P) (g : N →* P) (f : G →* N) :
    comap f (comap g K) = comap (g ∘* f) K := by
  apply SetLike.ext'
  show f ⁻¹' (g ⁻¹' K) = g ∘ f ⁻¹' K
  rw [Set.preimage_comp]

-- map and comap are adjoint: f(K) ⊆ H iff K ⊆ f⁻¹(H)
theorem map_le_iff_le_comap {f : G →* N} {K : Subgroup G} {H : Subgroup N} :
    map f K ≤ H ↔ K ≤ comap f H := by
  apply Iff.intro
  · intro h
    replace h : f ⁻¹' (f '' K) ⊆ f ⁻¹' H := Set.preimage_mono h
    have h' : (K : Set G) ⊆ f ⁻¹' (f '' K) := Set.subset_preimage_image f K
    exact Set.Subset.trans h' h
  · intro h
    replace h : f '' K ⊆ f '' (f ⁻¹' H) := Set.image_mono h
    have h' : f '' (f ⁻¹' H) ⊆ H := Set.image_preimage_subset f H
    exact Set.Subset.trans h h'

-- the same, as a Galois connection: the general lemmas then apply to `map f` and `comap f`
theorem gc_map_comap (f : G →* N) : GaloisConnection (map f) (comap f) := λ _K _H =>
  map_le_iff_le_comap

theorem map_mono {f : G →* N} {K K' : Subgroup G} : K ≤ K' → map f K ≤ map f K' :=
  λ hKK _ ⟨x, ⟨hxK, hxf⟩⟩ => Exists.intro x <| And.intro (hKK hxK) hxf

theorem comap_mono {f : G →* N} {K K' : Subgroup N} : K ≤ K' → comap f K ≤ comap f K' := by
  intro hKK _ hx
  rw [@mem_comap] at hx
  rw [@mem_comap]
  exact hKK hx

-- the unit of that connection
theorem le_comap_map (f : G →* N) (H : Subgroup G) : H ≤ comap f (map f H) :=
  Set.subset_preimage_image f H

-- the counit of that connection
theorem map_comap_le (f : G →* N) (H : Subgroup N) : map f (comap f H) ≤ H :=
  Set.image_preimage_subset f H

theorem map_comap_le_range_inf (f : G →* N) (H : Subgroup N) : map f (comap f H) ≤ f.range ⊓ H := by
  intro y ⟨x, ⟨hx, hf⟩⟩
  refine And.intro ⟨x, hf⟩ ?_
  rw [coe_comap] at hx
  rw [Set.mem_preimage] at hx
  rw [hf] at hx
  exact hx

theorem map_comap_eq (f : G →* N) (H : Subgroup N) : map f (comap f H) = f.range ⊓ H := by
  refine Subgroup.le_antisymm (map_comap_le_range_inf f H) ?_
  intro y ⟨hyf, hyH⟩
  obtain ⟨x, hx⟩ := hyf
  refine Exists.intro x <| And.intro ?_ hx
  show f x ∈ H
  rw [hx]
  exact hyH

theorem map_comap_eq_self_of_surjective {f : G →* N} (hf : Function.Surjective ⇑f)
    (H : Subgroup N) : map f (comap f H) = H := by
  rw [map_comap_eq]
  rw [MonoidHom.range_eq_top.mpr hf]
  refine Subgroup.le_antisymm Set.inter_subset_right ?_
  intro y h
  exact ⟨Subgroup.mem_top y, h⟩

-- the image of the trivial subgroup is trivial
theorem map_bot (f : G →* N) : map f ⊥ = ⊥ := by
  apply SetLike.ext'
  show f '' {1} = {1}
  rw [@Set.image_singleton]
  rw [@MonoidHom.map_one]

-- a surjective hom maps the whole group onto the whole group
theorem map_top_of_surjective (f : G →* N) (h : Function.Surjective f) : map f ⊤ = ⊤ := by
  apply SetLike.ext'
  show f '' Set.univ = Set.univ
  refine Set.Subset.antisymm (λ _ _ => Set.mem_univ _) ?_
  intro y _
  obtain ⟨x, _⟩ := h y
  exists x

theorem comap_top (f : G →* N) : comap f ⊤ = ⊤ := by
  refine Subgroup.le_antisymm Subgroup.le_top ?_
  rw [← map_le_iff_le_comap]
  exact Subgroup.le_top

/-! ### A subgroup of `K`, from a subgroup of `G`

`H.subgroupOf K` is `H ∩ K`, seen inside `↥K`: the elements of `K` that lie in `H`. It is
how `H ⧸ (H ⊓ N)` is written in the second isomorphism theorem. -/

def subgroupOf (H K : Subgroup G) : Subgroup K :=
  sorry

theorem mem_subgroupOf {H K : Subgroup G} {h : K} : h ∈ H.subgroupOf K ↔ (h : G) ∈ H :=
  sorry

end Subgroup

namespace MonoidHom

theorem comap_bot (f : G →* N) : Subgroup.comap f ⊥ = f.ker :=
  rfl

theorem range_eq_map (f : G →* N) : f.range = Subgroup.map f ⊤ := by
  apply SetLike.ext'
  show Set.range f = f '' Set.univ
  rw [Set.image_univ]

end MonoidHom

end My
