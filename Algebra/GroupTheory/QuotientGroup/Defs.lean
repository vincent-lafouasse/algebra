import Algebra.GroupTheory.Coset
import Algebra.Group.Subgroup.Normal
import Algebra.Group.MinimalAxioms

/-! # Quotient groups `G ⧸ N`

Mathlib: `Mathlib/GroupTheory/QuotientGroup/Defs.lean`.

`G ⧸ H` itself, for any subgroup, is in `Algebra/GroupTheory/Coset.lean` (as in Mathlib's
`Coset/Defs`): the set of left cosets, with `QuotientGroup.mk`, `eq` and `induction_on`. This file
adds the group structure when `N` is normal: `↑a * ↑b := ↑(a * b)` is then well defined. -/

universe u v

namespace My

namespace QuotientGroup

/-! ### The group structure on `G ⧸ N` -/

variable {G : Type u} [Group G] (N : Subgroup G)

-- `1` needs no normality: it is the coset `N` itself, for any subgroup
instance : One (G ⧸ N) :=
  One.mk ⟦1⟧

theorem mk_one : ((1 : G) : G ⧸ N) = 1 :=
  rfl

-- from here on, `*` and `⁻¹` need `N` normal
variable [nH : N.Normal]

-- `Quotient.lift₂ f h` defines a function on two classes from `f` on representatives;
-- `h` says `f` doesn't depend on the choice of representatives: that is where normality is used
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

theorem eq_one_iff {N : Subgroup G} [N.Normal] (x : G) : (x : G ⧸ N) = 1 ↔ x ∈ N := by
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

theorem mk'_surjective : Function.Surjective (mk' N) :=
  mk_surjective

theorem ker_mk' : (mk' N).ker = N := by
  apply Subgroup.ext
  intro x
  rw [MonoidHom.mem_ker]
  exact eq_one_iff x

end QuotientGroup

end My
