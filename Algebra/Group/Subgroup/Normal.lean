import Algebra.Group.Subgroup.Map
import Algebra.Group.End

/-! # Normal subgroups

Mathlib: `Mathlib/Algebra/Group/Subgroup/Defs.lean` (the class),
`Mathlib/Algebra/Group/Subgroup/Basic.lean`, `Mathlib/Algebra/Group/Subgroup/Ker.lean`,
`Mathlib/Algebra/Group/Subgroup/Map.lean`.

`Normal` is a class, so that a quotient `G ⧸ N` can find the proof by itself. Lemmas that
*use* normality take it as an explicit argument `(nH : H.Normal)` (Mathlib's convention), so
you write `nH.mem_comm h`. -/

universe u v

namespace My

namespace Subgroup

variable {G : Type u} [Group G]

class Normal (H : Subgroup G) : Prop where
  conj_mem : ∀ n, n ∈ H → ∀ g : G, g * n * g⁻¹ ∈ H

-- conjugating the other way round also stays in H
theorem Normal.conj_mem' {H : Subgroup G} (nH : H.Normal) (n : G) (hn : n ∈ H) (g : G) :
    g⁻¹ * n * g ∈ H := by
  have h : g⁻¹ * n * g⁻¹⁻¹ ∈ H := nH.conj_mem n hn g⁻¹
  rw [inv_inv] at h
  exact h

theorem Normal.mem_comm {H : Subgroup G} (nH : H.Normal) {a b : G} (h : a * b ∈ H) : b * a ∈ H := by
  replace h := nH.conj_mem (a * b) h a⁻¹
  rw [inv_inv] at h
  rw [← mul_assoc a⁻¹ a b] at h
  rw [inv_mul_cancel] at h
  rw [one_mul] at h
  exact h

theorem Normal.mem_comm_iff {H : Subgroup G} (nH : H.Normal) {a b : G} : a * b ∈ H ↔ b * a ∈ H :=
  Iff.intro (Normal.mem_comm nH) (Normal.mem_comm nH)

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

-- in a commutative group every subgroup is normal (Mathlib: for `[IsMulCommutative G]`)
theorem normal_of_isMulCommutative {G : Type u} [CommGroup G] (H : Subgroup G) : H.Normal :=
  {
    conj_mem n hn g := by
      rw [mul_comm]
      rw [inv_mul_cancel_left]
      exact hn }

-- normal = `gHg⁻¹ ⊆ H` for every `g`: the definition, read on subgroups (not in Mathlib)
theorem normal_iff_map_conj_le {H : Subgroup G} :
    H.Normal ↔ ∀ g : G, map (MulEquiv.toMonoidHom (MulAut.conj g)) H ≤ H := by
  apply Iff.intro
  · intro h_normal g
    intro x ⟨n, hn, h⟩
    rw [mem_coe] at hn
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
    refine Subgroup.le_antisymm (normal_iff_map_conj_le.mp h_normal g) ?_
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
    replace h := h g
    rw [h]
    exact Subgroup.le_refl H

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
  sorry

end Subgroup

instance MonoidHom.normal_ker {G : Type u} {H : Type v} [Group G] [Group H] (f : G →* H) :
    f.ker.Normal := by
  rw [← comap_bot]
  exact Subgroup.normal_comap f

end My
