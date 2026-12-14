import Algebra.GroupTheory.Coset
import Core.Basic.Nontrivial.Defs

/-! # Quotient groups `G ⧸ N`

Mathlib: `Mathlib/GroupTheory/QuotientGroup/Defs.lean`.

`G ⧸ H` itself, for any subgroup, is in `Algebra/GroupTheory/Coset.lean` (as in Mathlib's
`Coset/Defs`): the set of left cosets, with `QuotientGroup.mk`, `eq` and `induction_on`. This file
adds the group structure when `N` is normal: `↑a * ↑b := ↑(a * b)` is then well defined. -/

universe u v w

namespace My

namespace QuotientGroup

/-! ### The group structure on `G ⧸ N` -/

variable {G : Type u} [Group G] (N : Subgroup G)

-- `1` needs no normality: it is the coset `N` itself, for any subgroup
instance : One (G ⧸ N) :=
  One.mk ⟦1⟧

theorem mk_one : ((1 : G) : G ⧸ N) = 1 :=
  rfl

-- the quotient is a single point exactly when `N` is everything
protected theorem subsingleton_iff : Subsingleton (G ⧸ N) ↔ N = ⊤ :=
  sorry

protected theorem nontrivial_iff : Nontrivial (G ⧸ N) ↔ N ≠ ⊤ :=
  sorry

-- from here on, `*` and `⁻¹` need `N` normal
variable [nH : N.Normal]

-- well defined because `N` is normal
instance : Mul (G ⧸ N) := by
  apply Mul.mk
  let mul : G → G → G := (· * ·)
  let r := leftRel N
  have h : ∀ ⦃a₁ a₂⦄, r a₁ a₂ → ∀ ⦃b₁ b₂⦄, r b₁ b₂ → r (mul a₁ b₁) (mul a₂ b₂) := by
    intro a₁ a₂ ha b₁ b₂ hb
    unfold mul
    rw [@leftRel_apply]
    rw [@leftRel_apply] at ha
    rw [@leftRel_apply] at hb
    rw [@mul_inv_rev]
    have h :=
      calc
        (b₁⁻¹ * a₁⁻¹) * (a₂ * b₂)
        _ = ((b₁⁻¹ * 1) * a₁⁻¹) * (a₂ * b₂) := by rw [mul_one b₁⁻¹]
        _ = ((b₁⁻¹ * (b₂ * b₂⁻¹)) * a₁⁻¹) * (a₂ * b₂) := by rw [mul_inv_cancel]
        _ = (b₁⁻¹ * b₂) * (b₂⁻¹ * (a₁⁻¹ * a₂) * b₂) := by simp only [mul_assoc]
    rw [h]
    refine N.mul_mem hb ?_
    exact Subgroup.Normal.conj_mem' nH (a₁⁻¹ * a₂) ha b₂
  exact Quotient.map₂ mul h

instance : Inv (G ⧸ N) := by
  apply Inv.mk
  let r := leftRel N
  let inv : G → G := λ x => x⁻¹
  have h : ∀ ⦃a b : G⦄, r a b → r (inv a) (inv b) := by
    intro a b he
    unfold inv
    rw [@leftRel_apply]
    rw [@leftRel_apply] at he
    apply Subgroup.Normal.mem_comm nH
    rw [← mul_inv_rev]
    rw [Subgroup.inv_mem_iff]
    exact he
  exact Quotient.map inv h

theorem mk_mul (a b : G) : ((a * b : G) : G ⧸ N) = (a : G ⧸ N) * (b : G ⧸ N) :=
  rfl

theorem mk_inv (a : G) : ((a⁻¹ : G) : G ⧸ N) = (a : G ⧸ N)⁻¹ :=
  rfl

-- the three left axioms; `Group.ofLeftAxioms` proves `mul_one` and `mul_inv_cancel`
instance Quotient.group : Group (G ⧸ N) :=
  let this_mul_assoc : ∀ qa qb qc : G ⧸ N, qa * qb * qc = qa * (qb * qc) := by
    intro qa qb qc
    obtain ⟨a, ha⟩ := mk_surjective qa
    obtain ⟨b, hb⟩ := mk_surjective qb
    obtain ⟨c, hc⟩ := mk_surjective qc
    rw [← ha, ← hb, ← hc]
    repeat rw [← mk_mul]
    rw [mul_assoc]
  let this_one_mul : ∀ qx : G ⧸ N, 1 * qx = qx := by
    intro qx
    obtain ⟨x, hx⟩ := mk_surjective qx
    rw [← hx]
    rw [← mk_one]
    rw [← mk_mul]
    rw [one_mul]
  let this_inv_mul_cancel : ∀ qx : G ⧸ N, qx⁻¹ * qx = 1 := by
    intro qx
    obtain ⟨x, hx⟩ := mk_surjective qx
    rw [← hx]
    rw [← mk_inv]
    rw [← mk_mul]
    rw [inv_mul_cancel]
    rw [mk_one]
  Group.ofLeftAxioms this_mul_assoc this_one_mul this_inv_mul_cancel

-- a quotient of a commutative group is commutative
instance Quotient.commGroup {G : Type u} [CommGroup G] (N : Subgroup G) : CommGroup (G ⧸ N) :=
  sorry

theorem mk_pow (a : G) (n : ℕ) : ((a ^ n : G) : G ⧸ N) = (a : G ⧸ N) ^ n :=
  sorry

theorem mk_zpow (a : G) (n : ℤ) : ((a ^ n : G) : G ⧸ N) = (a : G ⧸ N) ^ n :=
  sorry

theorem eq_one_iff {N : Subgroup G} (x : G) : (x : G ⧸ N) = 1 ↔ x ∈ N := by
  rw [← @mk_one]
  rw [@QuotientGroup.eq]
  rw [mul_one]
  exact Subgroup.inv_mem_iff N

-- the quotient map, as a hom
def mk' : G →* G ⧸ N :=
  let f : G → G ⧸ N := λ g => (g : G ⧸ N)
  let map_mul : ∀ a b : G, f (a * b) = f a * f b := by
    intro a b
    unfold f
    exact mk_mul N a b
  MonoidHom.mk' f map_mul

theorem mk'_apply (x : G) : mk' N x = x :=
  rfl

theorem coe_mk' : (mk' N : G → G ⧸ N) = mk :=
  sorry

theorem mk'_eq_mk' {x y : G} : mk' N x = mk' N y ↔ ∃ z ∈ N, x * z = y :=
  sorry

-- two homs out of `G ⧸ N` that agree after `mk'` are equal
theorem monoidHom_ext {M : Type v} [Monoid M] ⦃f g : G ⧸ N →* M⦄
    (h : f.comp (mk' N) = g.comp (mk' N)) : f = g :=
  sorry

theorem mk'_comp_subtype : (mk' N).comp N.subtype = 1 :=
  sorry

theorem range_mk' : (QuotientGroup.mk' N).range = ⊤ :=
  sorry

-- `N` maps to the identity of `G ⧸ N`
theorem map_mk'_self : N.map (mk' N) = ⊥ :=
  sorry

theorem mk'_surjective : Function.Surjective (mk' N) :=
  mk_surjective

theorem ker_mk' : (mk' N).ker = N := by
  apply Subgroup.ext
  intro x
  rw [MonoidHom.mem_ker]
  exact eq_one_iff x

-- exactness at `H`, said through the quotient by the range
theorem ker_le_range_iff {H : Type v} {I : Type w} [Group H] [Group I] (f : G →* H) [f.range.Normal]
    (g : H →* I) : g.ker ≤ f.range ↔ (mk' f.range).comp g.ker.subtype = 1 :=
  sorry

end QuotientGroup

end My
