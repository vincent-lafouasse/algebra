import Algebra.GroupTheory.QuotientGroup.Defs
import Algebra.Group.Subgroup.ZPowers
import Core.Order.Hom.Basic
import Core.Order.Interval.Set.Defs

/-! # The first isomorphism theorem

Mathlib: `Mathlib/GroupTheory/QuotientGroup/Basic.lean`.

A hom `φ : G →* H` that kills `N` factors through `G ⧸ N` (`lift`). With `N = ker φ` the
factored map is injective (`kerLift`), and onto its range (`rangeKerLift`): so
`G ⧸ ker φ ≃* range φ`. -/

universe u v

namespace My

namespace QuotientGroup

variable {G : Type u} {H : Type v} [Group G] [Group H]

/-! ### The universal property -/

-- `φ` is constant on the cosets of any `N ≤ ker φ`: the condition for `φ` to descend to `G ⧸ N`
-- (not in Mathlib, where `lift` goes through congruence relations, `Con`).
theorem eq_of_leftRel_of_le_ker {N : Subgroup G} {φ : G →* H} (HN : N ≤ φ.ker) (a b : G)
    (h : leftRel N a b) : φ a = φ b := by
  replace h : a⁻¹ * b ∈ φ.ker := HN h
  rw [← MonoidHom.eq_iff] at h
  exact h.symm

def lift (N : Subgroup G) [N.Normal] (φ : G →* H) (HN : N ≤ φ.ker) : G ⧸ N →* H := by
  let f : G ⧸ N → H := Quotient.lift φ.toFun <| eq_of_leftRel_of_le_ker HN
  apply MonoidHom.mk' f
  intro qa qb
  induction qa using QuotientGroup.induction_on with
  | h a => ?_
  induction qb using QuotientGroup.induction_on with
  | h b => ?_
  rw [← @mk_mul]
  show
    Quotient.lift φ _ (Quotient.mk _ (a * b)) =
      Quotient.lift φ _ (Quotient.mk _ a) * Quotient.lift φ _ (Quotient.mk _ b)
  repeat rw [Quotient.lift_mk]
  exact φ.map_mul' a b

theorem lift_mk (N : Subgroup G) [N.Normal] {φ : G →* H} (HN : N ≤ φ.ker) (g : G) :
    lift N φ HN g = φ g :=
  rfl

/-! ### Through the kernel -/

variable (φ : G →* H)

def kerLift : G ⧸ φ.ker →* H :=
  lift φ.ker φ (le_refl φ.ker)

theorem kerLift_mk (g : G) : kerLift φ g = φ g :=
  rfl

theorem kerLift_injective : Function.Injective (kerLift φ) := by
  intro qa qb h
  induction qa using QuotientGroup.induction_on with
  | h a => ?_
  induction qb using QuotientGroup.induction_on with
  | h b => ?_
  rw [kerLift_mk φ a] at h
  rw [kerLift_mk φ b] at h
  rw [MonoidHom.eq_iff] at h
  rw [← QuotientGroup.eq] at h
  exact Eq.symm h

-- the same map, with its codomain cut down to the range
def rangeKerLift : G ⧸ φ.ker →* φ.range :=
  let φr : G →* φ.range := φ.rangeRestrict
  have h : φ.ker ≤ φr.ker := le_of_eq <| MonoidHom.ker_rangeRestrict φ |> Eq.symm
  let lifted : G ⧸ φ.ker →* φ.range := lift φ.ker φr h
  lifted

-- (not in Mathlib)
theorem rangeKerLift_mk (a : G) : (rangeKerLift φ (a : G ⧸ φ.ker)).val = φ a :=
  rfl

theorem rangeKerLift_injective : Function.Injective (rangeKerLift φ) := by
  intro qa qb h
  induction qa using QuotientGroup.induction_on with
  | h a => ?_
  induction qb using QuotientGroup.induction_on with
  | h b => ?_
  replace h := congrArg Subtype.val h
  rw [rangeKerLift_mk φ a] at h
  rw [rangeKerLift_mk φ b] at h
  rw [← kerLift_mk φ a] at h
  rw [← kerLift_mk φ b] at h
  exact kerLift_injective φ h

theorem rangeKerLift_surjective : Function.Surjective (rangeKerLift φ) := by
  intro ⟨y, ⟨x, hx⟩⟩
  exists x
  apply Subtype.ext
  show (rangeKerLift φ) (x : G ⧸ φ.ker) = y
  rw [rangeKerLift_mk]
  exact hx

/-! ### The theorem -/

noncomputable def quotientKerEquivRange : G ⧸ φ.ker ≃* φ.range :=
  let f : G ⧸ φ.ker →* φ.range := rangeKerLift φ
  have hi : Function.Injective f := rangeKerLift_injective φ
  have hs : Function.Surjective f := rangeKerLift_surjective φ
  have hf : Function.Bijective f := ⟨hi, hs⟩
  MulEquiv.ofBijective f hf

-- a surjective hom: G ⧸ ker φ ≃* H
noncomputable def quotientKerEquivOfSurjective (hφ : Function.Surjective φ) : G ⧸ φ.ker ≃* H :=
  have hi : Function.Injective (kerLift φ) := kerLift_injective φ
  have hs : Function.Surjective (kerLift φ) := by
    intro y
    have ⟨x, hx⟩ := hφ y
    exists x
  have hf : Function.Bijective (kerLift φ) := ⟨hi, hs⟩
  MulEquiv.ofBijective (kerLift φ) hf

-- `φ` with a right inverse: `G ⧸ ker φ ≃* H`, computably (the inverse is `mk ∘ ψ`)
def quotientKerEquivOfRightInverse (ψ : H → G) (hφ : Function.RightInverse ψ φ) : G ⧸ φ.ker ≃* H :=
  sorry

theorem quotientKerEquivOfRightInverse_apply (ψ : H → G) (hφ : Function.RightInverse ψ φ)
    (a : G ⧸ φ.ker) : quotientKerEquivOfRightInverse φ ψ hφ a = kerLift φ a :=
  sorry

theorem quotientKerEquivOfRightInverse_symm_apply (ψ : H → G) (hφ : Function.RightInverse ψ φ)
    (a : H) : (quotientKerEquivOfRightInverse φ ψ hφ).symm a = (ψ a : G ⧸ φ.ker) :=
  sorry

/-! ### Maps between quotients

(Mathlib: `Mathlib/GroupTheory/QuotientGroup/Defs.lean`.) A hom `f : G →* H` that sends `N`
into `K` induces `G ⧸ N →* H ⧸ K`: `lift` applied to `G → H → H ⧸ K`. -/

section Map

variable {G : Type u} {H : Type v} [Group G] [Group H] (N : Subgroup G) [N.Normal]

def map (K : Subgroup H) [K.Normal] (f : G →* H) (h : N ≤ K.comap f) : G ⧸ N →* H ⧸ K :=
  sorry

theorem map_mk (K : Subgroup H) [K.Normal] (f : G →* H) (h : N ≤ K.comap f) (x : G) :
    map N K f h x = (f x : H ⧸ K) :=
  sorry

end Map

/-! ### The second isomorphism theorem

`H ⧸ (H ∩ N) ≃* HN ⧸ N`, for `N` normal. `H ∩ N` and `N` are written `N.subgroupOf H` and
`N.subgroupOf (H ⊔ N)`: subgroups of `↥H` and of `↥(H ⊔ N)`, since a quotient `K ⧸ L` needs
`L` to be a subgroup of `K`. -/

section SndIsomorphismThm

variable {G : Type u} [Group G]

noncomputable def quotientInfEquivProdNormalQuotient (H N : Subgroup G) [hN : N.Normal] :
    H ⧸ N.subgroupOf H ≃* (H ⊔ N : Subgroup G) ⧸ N.subgroupOf (H ⊔ N) :=
  sorry

end SndIsomorphismThm

/-! ### The third isomorphism theorem

`(G ⧸ N) ⧸ (K ⧸ N) ≃* G ⧸ K`, for `N ≤ K` both normal. `K ⧸ N` is written
`K.map (mk' N)`: the image of `K` in `G ⧸ N`. -/

section ThirdIsoThm

variable {G : Type u} [Group G] (N : Subgroup G) [N.Normal] (K : Subgroup G) [nK : K.Normal]

-- the image of a normal subgroup under the (surjective) quotient map is normal
instance map_normal : (K.map (QuotientGroup.mk' N)).Normal :=
  sorry

-- `h : N ≤ K` is an explicit argument (Mathlib: a section `variable`)
def quotientQuotientEquivQuotient (h : N ≤ K) : (G ⧸ N) ⧸ K.map (QuotientGroup.mk' N) ≃* G ⧸ K :=
  sorry

theorem quotientQuotientEquivQuotient_apply_mk (h : N ≤ K) (x : G) :
    quotientQuotientEquivQuotient N K h ((x : G ⧸ N) : (G ⧸ N) ⧸ K.map (QuotientGroup.mk' N)) =
      (x : G ⧸ K) :=
  sorry

theorem quotientQuotientEquivQuotient_symm_mk (h : N ≤ K) (x : G) :
    MulEquiv.symm (quotientQuotientEquivQuotient N K h) (x : G ⧸ K) =
      ((x : G ⧸ N) : (G ⧸ N) ⧸ K.map (QuotientGroup.mk' N)) :=
  sorry

end ThirdIsoThm

/-! ### The correspondence theorem

Subgroups of `G ⧸ N` correspond to subgroups of `G` containing `N`, in an order-preserving
way: `comap (mk' N)` one way, `map (mk' N)` the other. `Set.Ici N` is the set of subgroups
above `N`. -/

section CorrespTheorem

variable {G : Type u} [Group G]

theorem le_comap_mk' (N : Subgroup G) [N.Normal] (H : Subgroup (G ⧸ N)) :
    N ≤ Subgroup.comap (QuotientGroup.mk' N) H :=
  sorry

-- the preimage of the image of `H` in `G ⧸ N` is `N ⊔ H`
theorem comap_map_mk' (N H : Subgroup G) [N.Normal] :
    Subgroup.comap (mk' N) (Subgroup.map (mk' N) H) = N ⊔ H :=
  sorry

def comapMk'OrderIso (N : Subgroup G) [hn : N.Normal] : Subgroup (G ⧸ N) ≃o Set.Ici N :=
  sorry

end CorrespTheorem

/-! ### Quotients by `⊥`, `⊤`, and equal subgroups -/

section Trivial

variable {G : Type u} [Group G]

-- `G ⧸ ⊥ ≃* G` (`quotientBot_symm_apply` is the interface)
def quotientBot : G ⧸ (⊥ : Subgroup G) ≃* G :=
  sorry

theorem quotientBot_symm_apply (a : G) : (quotientBot : G ⧸ (⊥ : Subgroup G) ≃* G).symm a = a :=
  sorry

-- equal subgroups, isomorphic quotients (`M = N` is not a definitional equality)
def quotientMulEquivOfEq {M N : Subgroup G} [M.Normal] [N.Normal] (h : M = N) : G ⧸ M ≃* G ⧸ N :=
  sorry

theorem quotientMulEquivOfEq_mk {M N : Subgroup G} [M.Normal] [N.Normal] (h : M = N) (x : G) :
    QuotientGroup.quotientMulEquivOfEq h (QuotientGroup.mk x) = QuotientGroup.mk x :=
  sorry

theorem subsingleton_quotient_top : Subsingleton (G ⧸ (⊤ : Subgroup G)) :=
  sorry

theorem subgroup_eq_top_of_subsingleton (H : Subgroup G) (h : Subsingleton (G ⧸ H)) : H = ⊤ :=
  sorry

end Trivial

end QuotientGroup

end My
