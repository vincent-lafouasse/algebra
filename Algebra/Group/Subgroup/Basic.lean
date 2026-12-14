import Algebra.Group.Subgroup.Ker
import Algebra.Group.End
import Algebra.Group.Subgroup.ZPowers

/-! # Normal subgroups, the normal closure of a set

Mathlib: `Mathlib/Algebra/Group/Subgroup/Basic.lean`. The class `Normal` is in `Subgroup/Defs`.

`normalClosure s` is the smallest normal subgroup containing `s`. Mathlib builds it as the
`closure` of all conjugates of elements of `s` (`conjugatesOfSet s`); whatever the construction,
the interface is `subset_normalClosure`, `normalClosure_normal` and `normalClosure_le_normal`,
the same "smallest" shape as `closure`.

Presented groups are quotients of free groups by a normal closure: `⟨a, b | a² = b³ = 1⟩` is
`FreeGroup {a, b} ⧸ normalClosure {a², b³}`. -/

universe u v

namespace My

namespace Subgroup

variable {G : Type u} [Group G] {s t : Set G}

/-! ### Normal subgroups -/

section Normal

instance normal_bot : (⊥ : Subgroup G).Normal :=
  have h : ∀ n, n ∈ ⊥ → ∀ g : G, g * n * g⁻¹ ∈ ⊥ := by
    intro n hn g
    rw [Subgroup.mem_bot]
    rw [Subgroup.mem_bot] at hn
    subst hn
    rw [mul_one]
    exact mul_inv_cancel g
  Normal.mk h

instance normal_top : (⊤ : Subgroup G).Normal :=
  have h : ∀ n, n ∈ ⊤ → ∀ g : G, g * n * g⁻¹ ∈ ⊤ := λ _ _ _ => Subgroup.mem_top _
  Normal.mk h

instance normal_inf_normal (H K : Subgroup G) [H.Normal] [K.Normal] : (H ⊓ K).Normal :=
  have h : ∀ n, n ∈ H ⊓ K → ∀ g : G, g * n * g⁻¹ ∈ H ⊓ K := by
    intro n ⟨hnN, hnK⟩ g
    have hN : g * n * g⁻¹ ∈ H := Normal.conj_mem n hnN g
    have hK : g * n * g⁻¹ ∈ K := Normal.conj_mem n hnK g
    exact And.intro hN hK
  Normal.mk h

-- normal = `gHg⁻¹ ⊆ H` for every `g`: the definition, read on subgroups (not in Mathlib)
theorem normal_iff_map_conj_le {H : Subgroup G} :
    H.Normal ↔ ∀ g : G, map (MulEquiv.toMonoidHom (MulAut.conj g)) H ≤ H := by
  apply Iff.intro
  · intro h_normal g
    intro x ⟨n, hn, h⟩
    rw [SetLike.mem_coe] at hn
    rw [MulEquiv.coe_toMonoidHom] at h
    rw [MulAut.conj_apply] at h
    rw [← h]
    exact h_normal.conj_mem n hn g
  · intro h
    apply Normal.mk
    intro n hn g
    have h_le := h g
    have h' : g * n * g⁻¹ ∈ map (MulEquiv.toMonoidHom (MulAut.conj g)) H := by
      rw [mem_map]
      refine ⟨n, ⟨hn, ?_⟩⟩
      rw [MulEquiv.coe_toMonoidHom]
      rw [MulAut.conj_apply]
    exact h_le h'

-- normal = invariant under every inner automorphism
theorem normal_iff_map_conj_eq {H : Subgroup G} :
    H.Normal ↔ ∀ g : G, map (MulEquiv.toMonoidHom (MulAut.conj g)) H = H := by
  apply Iff.intro
  · intro h_normal g
    refine le_antisymm (normal_iff_map_conj_le.mp h_normal g) ?_
    intro x hx
    rw [mem_map]
    refine ⟨g⁻¹ * x * g, ?_⟩
    apply And.intro <| h_normal.conj_mem' x hx g
    rw [MulEquiv.coe_toMonoidHom]
    rw [MulAut.conj_apply]
    simp only [mul_assoc]
    rw [mul_inv_cancel, mul_one]
    rw [mul_inv_cancel_left]
  · intro h
    rw [normal_iff_map_conj_le]
    intro g
    exact le_of_eq (h g)

-- the forward direction, for an instance (`gHg⁻¹ = H`)
theorem Normal.map_conj_eq {H : Subgroup G} [H.Normal] (g : G) :
    map (MulEquiv.toMonoidHom (MulAut.conj g)) H = H :=
  normal_iff_map_conj_eq.mp ‹H.Normal› g

variable {N : Type v} [Group N]

-- the image of a normal subgroup is normal *in the range*; under a surjective hom, in N
theorem Normal.map {H : Subgroup G} (h : H.Normal) (f : G →* N) (hf : Function.Surjective f) :
    (map f H).Normal := by
  apply Normal.mk
  intro n hn g
  obtain ⟨m, ⟨hm, hfm⟩⟩ := hn
  obtain ⟨a, hfa⟩ := hf g
  have hmc := h.conj_mem m hm a
  refine ⟨a * m * a⁻¹, ⟨hmc, ?_⟩⟩
  rw [MonoidHom.map_mul]
  rw [MonoidHom.map_mul]
  rw [MonoidHom.map_inv]
  rw [hfa, hfm]

instance normal_comap {H : Subgroup N} [H.Normal] (f : G →* N) : (comap f H).Normal := by
  apply Normal.mk
  intro n hn g
  rw [mem_comap]
  rw [mem_comap] at hn
  rw [MonoidHom.map_mul]
  rw [MonoidHom.map_mul]
  rw [MonoidHom.map_inv]
  exact Normal.conj_mem (f n) hn (f g)

-- `N ∩ H` is normal in `H` when `N` is normal in `G` (a special case of `normal_comap`)
instance normal_subgroupOf {H N : Subgroup G} [N.Normal] : (N.subgroupOf H).Normal :=
  Subgroup.normal_comap _

end Normal

/-! ### The normal closure -/

def normalClosure (s : Set G) : Subgroup G :=
  sorry

theorem subset_normalClosure : s ⊆ (normalClosure s : Set G) :=
  sorry

instance normalClosure_normal : (normalClosure s).Normal :=
  sorry

-- the smallest one
theorem normalClosure_le_normal {N : Subgroup G} [N.Normal] (h : s ⊆ (N : Set G)) :
    normalClosure s ≤ N :=
  sorry

theorem normalClosure_mono (h : s ⊆ t) : normalClosure s ≤ normalClosure t :=
  sorry

theorem normalClosure_eq_self (H : Subgroup G) [H.Normal] : normalClosure (H : Set G) = H :=
  sorry

-- it contains the plain closure (Mathlib: `le_normalClosure`)
theorem le_normalClosure {H : Subgroup G} : H ≤ normalClosure (H : Set G) :=
  sorry

/-! ### Normal subgroups and the normalizer

`H` is normal exactly when its normalizer is everything, and normal in `K` exactly when
`K ≤ normalizer H`: the normalizer is the largest subgroup in which `H` is normal. -/

section Normalizer

variable {H K : Subgroup G}

theorem normalizer_eq_top_iff : normalizer (H : Set G) = ⊤ ↔ H.Normal :=
  sorry

theorem normalizer_eq_top [h : H.Normal] : normalizer (H : Set G) = ⊤ :=
  sorry

theorem normal_subgroupOf_iff_le_normalizer (h : H ≤ K) :
    (H.subgroupOf K).Normal ↔ K ≤ normalizer H :=
  sorry

theorem le_normalizer_of_normal_subgroupOf [hK : (H.subgroupOf K).Normal] (HK : H ≤ K) :
    K ≤ normalizer H :=
  sorry

theorem le_normalizer_of_normal [H.Normal] : K ≤ normalizer H :=
  sorry

end Normalizer

end Subgroup

-- (Mathlib: `Algebra/Group/Subgroup/Ker.lean`, with a direct proof; here through `normal_comap`)
instance MonoidHom.normal_ker {G : Type u} {H : Type v} [Group G] [Group H] (f : G →* H) :
    f.ker.Normal := by
  rw [← comap_bot]
  exact Subgroup.normal_comap f

end My
