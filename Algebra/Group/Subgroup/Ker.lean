import Algebra.Group.Subgroup.Map
import Core.Data.Set.Image
import Core.Data.Set.Function
import Algebra.Group.Equiv

/-! # Kernel and range

Mathlib: `Mathlib/Algebra/Group/Subgroup/Ker.lean`.

The carrier of `f.range` is `Set.range f`, so the set lemmas (`Set.mem_range`, …) apply to it
through `coe_range`. -/

universe u v w

namespace My

namespace MonoidHom

variable {G : Type u} {H : Type v} [Group G] [Group H]

def ker (f : G →* H) : Subgroup G where
  carrier := f ⁻¹' {1}
  mul_mem' := by
    intro a b ha hb
    rw [Set.mem_preimage, Set.mem_singleton_iff]
    rw [Set.mem_preimage, Set.mem_singleton_iff] at ha
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hb
    calc
      f (a * b)
      _ = f a * f b := by rw [f.map_mul]
      _ = 1 * 1 := by rw [ha, hb]
      _ = 1 := by rw [one_mul]
  one_mem' := by
    rw [Set.mem_preimage, Set.mem_singleton_iff]
    exact f.map_one
  inv_mem' := by
    intro x hx
    rw [Set.mem_preimage, Set.mem_singleton_iff]
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hx
    rw [f.map_inv]
    exact inv_eq_one.mpr hx

theorem mem_ker {f : G →* H} {x : G} : x ∈ f.ker ↔ f x = 1 := by
  show x ∈ f ⁻¹' {1} ↔ f x = 1
  rw [Set.mem_preimage, Set.mem_singleton_iff]

def range (f : G →* H) : Subgroup H where
  carrier := Set.range f
  mul_mem' := by
    intro y₁ y₂ ⟨x₁, h₁⟩ ⟨x₂, h₂⟩
    refine Exists.intro (x₁ * x₂) ?_
    calc
      f (x₁ * x₂)
      _ = f x₁ * f x₂ := by rw [f.map_mul]
      _ = y₁ * y₂ := by rw [h₁, h₂]
  one_mem' := Exists.intro 1 f.map_one
  inv_mem' := by
    intro y ⟨x, h⟩
    refine Exists.intro x⁻¹ ?_
    rw [f.map_inv]
    exact inv_inj.mpr h

theorem coe_range (f : G →* H) : (f.range : Set H) = Set.range f :=
  rfl

theorem mem_range {f : G →* H} {y : H} : y ∈ f.range ↔ ∃ x, f x = y :=
  Iff.rfl

-- f identifies x and y exactly when they differ by an element of the kernel
theorem eq_iff (f : G →* H) {x y : G} : f x = f y ↔ y⁻¹ * x ∈ f.ker := by
  rw [mem_ker]
  rw [f.map_mul]
  rw [f.map_inv]
  rw [inv_mul_eq_one]
  rw [eq_comm]

theorem ker_eq_bot_iff (f : G →* H) : f.ker = ⊥ ↔ Function.Injective f := by
  apply Iff.intro
  · intro h _ _ he
    rw [← inv_mul_eq_one] at he
    rw [← f.map_inv, ← f.map_mul] at he
    rw [← mem_ker, h] at he
    rw [Subgroup.mem_bot] at he
    exact eq_of_inv_mul_eq_one he
  · intro h_inj
    rw [Subgroup.eq_bot_iff_forall]
    intro x hx
    rw [mem_ker] at hx
    rw [← f.map_one] at hx
    exact h_inj hx

theorem ker_eq_bot (f : G →* H) (hf : Function.Injective f) : f.ker = ⊥ :=
  (ker_eq_bot_iff f).mpr hf

theorem range_eq_top {f : G →* H} : f.range = ⊤ ↔ Function.Surjective f := by
  apply Iff.intro
  · intro h y
    have hy : y ∈ ⊤ := Subgroup.mem_top y
    rw [← h] at hy
    exact hy
  · intro h_surj
    rw [Subgroup.eq_top_iff']
    intro y
    exact h_surj y

theorem mem_range' {f : G →* H} {y : H} : y ∈ f.range ↔ y ∈ Set.range f :=
  sorry

theorem range_eq_top_of_surjective (f : G →* H) (hf : Function.Surjective f) :
    f.range = (⊤ : Subgroup H) :=
  sorry

theorem range_one : (1 : G →* H).range = ⊥ :=
  sorry

/-! ### Kernel and range of particular homs -/

theorem ker_one : (1 : G →* H).ker = ⊤ :=
  sorry

theorem ker_id : (MonoidHom.id G).ker = ⊥ :=
  sorry

-- the kernel is everything exactly for the trivial hom, and so is the range `⊥`
theorem ker_eq_top_iff {f : G →* H} : f.ker = ⊤ ↔ f = 1 :=
  sorry

theorem range_eq_bot_iff {f : G →* H} : f.range = ⊥ ↔ f = 1 :=
  sorry

-- `g ∘ f` is trivial exactly when `f` lands in the kernel of `g`
theorem range_le_ker_iff {P : Type w} [Group P] (f : G →* H) (g : H →* P) :
    f.range ≤ g.ker ↔ g.comp f = 1 :=
  sorry

-- an injective hom after `f` does not change the kernel
theorem ker_comp_of_injective {P : Type w} [Group P] (f : G →* H) (g : H →* P)
    (hg : Function.Injective g) : (g.comp f).ker = f.ker :=
  sorry

theorem ker_mulEquiv_comp {P : Type w} [Group P] (f : G →* H) (iso : H ≃* P) :
    (iso.toMonoidHom.comp f).ker = f.ker :=
  sorry

/-! ### Restricting the codomain to the range -/

def rangeRestrict (f : G →* H) : G →* f.range where
  toFun x := ⟨f x, x, rfl⟩
  map_one' := Subtype.ext f.map_one
  map_mul' := λ a b => Subtype.ext (f.map_mul a b)

theorem coe_rangeRestrict (f : G →* H) (x : G) : (f.rangeRestrict x : H) = f x :=
  rfl

theorem rangeRestrict_surjective (f : G →* H) : Function.Surjective f.rangeRestrict := by
  intro ⟨_, hy⟩
  obtain ⟨x, hx⟩ := hy
  exact Exists.intro x (Subtype.ext hx)

theorem ker_rangeRestrict (f : G →* H) : f.rangeRestrict.ker = f.ker := by
  apply le_antisymm
  · intro x h
    rw [mem_ker]
    rw [mem_ker] at h
    rw [Subtype.ext_iff] at h
    exact h
  · intro x h
    rw [mem_ker]
    rw [mem_ker] at h
    rw [← coe_rangeRestrict] at h
    exact h |> Eq.symm |> Subtype.ext |> Eq.symm

theorem subtype_comp_rangeRestrict (f : G →* H) : f.range.subtype.comp f.rangeRestrict = f :=
  sorry

theorem rangeRestrict_injective_iff {f : G →* H} :
    Function.Injective f.rangeRestrict ↔ Function.Injective f :=
  sorry

/-! ### An injective hom is an isomorphism onto its range -/

noncomputable def ofInjective {f : G →* H} (hf : Function.Injective f) : G ≃* f.range :=
  sorry

theorem ofInjective_apply {f : G →* H} (hf : Function.Injective f) {x : G} :
    (ofInjective hf x : H) = f x :=
  sorry

/-! ### Where two homs agree

`f.eqLocus g`: the subgroup on which `f` and `g` agree. Two homs that agree on `s` agree on
`closure s` (`eqOn_closure`). -/

def eqLocus (f g : G →* H) : Subgroup G :=
  sorry

-- (not in Mathlib, where the definition unfolds)
theorem mem_eqLocus {f g : G →* H} {x : G} : x ∈ f.eqLocus g ↔ f x = g x :=
  sorry

theorem eqLocus_same (f : G →* H) : f.eqLocus f = ⊤ :=
  sorry

theorem eqOn_closure {f g : G →* H} {s : Set G} (h : Set.EqOn f g s) :
    Set.EqOn f g (Subgroup.closure s) :=
  sorry

theorem eq_of_eqOn_top {f g : G →* H} (h : Set.EqOn f g (⊤ : Subgroup G)) : f = g :=
  sorry

end MonoidHom

namespace Subgroup

variable {G : Type u} [Group G]

theorem ker_subtype (H : Subgroup G) : H.subtype.ker = ⊥ :=
  sorry

theorem range_subtype (H : Subgroup G) : H.subtype.range = H :=
  sorry

end Subgroup

/-! ### Kernel, range, `map` and `comap` -/

section MapComap

variable {G : Type u} {N : Type v} [Group G] [Group N]

namespace MonoidHom

theorem comap_bot (f : G →* N) : Subgroup.comap f ⊥ = f.ker :=
  rfl

theorem range_eq_map (f : G →* N) : f.range = Subgroup.map f ⊤ := by
  apply SetLike.ext'
  show Set.range f = f '' Set.univ
  rw [Set.image_univ]

theorem comap_ker {P : Type w} [Group P] (g : N →* P) (f : G →* N) :
    g.ker.comap f = (g.comp f).ker :=
  sorry

theorem ker_comp_mulEquiv {P : Type w} [Group P] (g : N →* P) (iso : G ≃* N) :
    (g.comp iso.toMonoidHom).ker = Subgroup.map iso.symm.toMonoidHom g.ker :=
  sorry

theorem comap_range_self (f : G →* N) : f.range.comap f = ⊤ :=
  sorry

theorem map_range {P : Type w} [Group P] (g : N →* P) (f : G →* N) :
    f.range.map g = (g.comp f).range :=
  sorry

end MonoidHom

namespace Subgroup

theorem map_comap_le_range_inf (f : G →* N) (H : Subgroup N) : map f (comap f H) ≤ f.range ⊓ H := by
  intro y ⟨x, ⟨hx, hf⟩⟩
  refine And.intro ⟨x, hf⟩ ?_
  rw [coe_comap] at hx
  rw [Set.mem_preimage] at hx
  rw [hf] at hx
  exact hx

theorem map_comap_eq (f : G →* N) (H : Subgroup N) : map f (comap f H) = f.range ⊓ H := by
  refine le_antisymm (map_comap_le_range_inf f H) ?_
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
  exact top_inf_eq H

-- a surjective hom maps the whole group onto the whole group (Mathlib:
-- `Algebra/Group/Subgroup/Map.lean`, with a proof not through `MonoidHom.range_eq_map`)
theorem map_top_of_surjective (f : G →* N) (h : Function.Surjective f) : map f ⊤ = ⊤ := by
  rw [← MonoidHom.range_eq_map]
  exact MonoidHom.range_eq_top.mpr h

/-! ### The image as a function of the kernel

`map f` forgets exactly what `f.ker` cannot see: `comap f (map f H) = H ⊔ f.ker`
(`comap_map_eq`), so `map f` is injective on subgroups above the kernel, and on all of them
for an injective `f`. Dually `map f (comap f H) = f.range ⊓ H` (`map_comap_eq`). -/

theorem map_eq_bot_iff (H : Subgroup G) {f : G →* N} : H.map f = ⊥ ↔ H ≤ f.ker :=
  sorry

theorem map_eq_bot_iff_of_injective (H : Subgroup G) {f : G →* N} (hf : Function.Injective f) :
    H.map f = ⊥ ↔ H = ⊥ :=
  sorry

theorem map_ker_self (f : G →* N) : f.ker.map f = ⊥ :=
  sorry

theorem map_le_range (f : G →* N) (H : Subgroup G) : map f H ≤ f.range :=
  sorry

theorem map_subtype_le {H : Subgroup G} (K : Subgroup H) : K.map H.subtype ≤ H :=
  sorry

theorem ker_le_comap (f : G →* N) (H : Subgroup N) : f.ker ≤ comap f H :=
  sorry

theorem comap_map_eq (f : G →* N) (H : Subgroup G) : comap f (map f H) = H ⊔ f.ker :=
  sorry

theorem map_comap_eq_self {f : G →* N} {H : Subgroup N} (h : H ≤ f.range) : map f (comap f H) = H :=
  sorry

theorem comap_map_eq_self {f : G →* N} {H : Subgroup G} (h : f.ker ≤ H) : comap f (map f H) = H :=
  sorry

theorem comap_map_eq_self_of_injective {f : G →* N} (h : Function.Injective f) (H : Subgroup G) :
    comap f (map f H) = H :=
  sorry

-- the preimage is disjoint from the range exactly when it is the kernel
theorem comap_eq_ker {f : G →* N} {H : Subgroup N} : H.comap f = f.ker ↔ Disjoint H f.range :=
  sorry

theorem comap_le_comap_of_le_range {f : G →* N} {K L : Subgroup N} (hf : K ≤ f.range) :
    K.comap f ≤ L.comap f ↔ K ≤ L :=
  sorry

theorem comap_le_comap_of_surjective {f : G →* N} {K L : Subgroup N} (hf : Function.Surjective f) :
    K.comap f ≤ L.comap f ↔ K ≤ L :=
  sorry

theorem comap_injective {f : G →* N} (h : Function.Surjective f) : Function.Injective (comap f) :=
  sorry

theorem map_le_map_iff {f : G →* N} {H K : Subgroup G} : H.map f ≤ K.map f ↔ H ≤ K ⊔ f.ker :=
  sorry

theorem map_le_map_iff' {f : G →* N} {H K : Subgroup G} :
    H.map f ≤ K.map f ↔ H ⊔ f.ker ≤ K ⊔ f.ker :=
  sorry

theorem map_eq_map_iff {f : G →* N} {H K : Subgroup G} :
    H.map f = K.map f ↔ H ⊔ f.ker = K ⊔ f.ker :=
  sorry

theorem map_le_map_iff_of_injective {f : G →* N} (hf : Function.Injective f) {H K : Subgroup G} :
    H.map f ≤ K.map f ↔ H ≤ K :=
  sorry

theorem map_injective {f : G →* N} (h : Function.Injective f) : Function.Injective (map f) :=
  sorry

theorem map_injective_of_ker_le (f : G →* N) {H K : Subgroup G} (hH : f.ker ≤ H) (hK : f.ker ≤ K)
    (hf : map f H = map f K) : H = K :=
  sorry

theorem comap_sup_eq_of_le_range (f : G →* N) {H K : Subgroup N} (hH : H ≤ f.range)
    (hK : K ≤ f.range) : comap f H ⊔ comap f K = comap f (H ⊔ K) :=
  sorry

theorem comap_sup_eq (f : G →* N) (H K : Subgroup N) (hf : Function.Surjective f) :
    comap f H ⊔ comap f K = comap f (H ⊔ K) :=
  sorry

end Subgroup

end MapComap

end My
