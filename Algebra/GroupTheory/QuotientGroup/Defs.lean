import Algebra.GroupTheory.Coset
import Core.Basic.Nontrivial.Defs

/-! # Quotient groups `G ⧸ N`

Mathlib: `Mathlib/GroupTheory/QuotientGroup/Defs.lean`.

`G ⧸ H` itself, for any subgroup, is in `Algebra/GroupTheory/Coset.lean` (as in Mathlib's
`Coset/Defs`): the set of left cosets, with `QuotientGroup.mk`, `eq` and `induction_on`. This file
adds the group structure when `N` is normal: `↑a * ↑b := ↑(a * b)` is then well defined.

Then the homs out of `G ⧸ N`: a hom killing `N` factors through it (`lift`), a hom sending
`N` into `K` induces `G ⧸ N →* H ⧸ K` (`map`), and an isomorphism carrying `G'` onto `H'`
induces `G ⧸ G' ≃* H ⧸ H'` (`congr`). -/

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

/-! ### Homs out of `G ⧸ N` -/

section Lift

variable {G : Type u} {H : Type v} [Group G] [Group H]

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

theorem lift_mk' (N : Subgroup G) [N.Normal] {φ : G →* H} (HN : N ≤ φ.ker) (g : G) :
    lift N φ HN (mk g : G ⧸ N) = φ g :=
  sorry

theorem lift_comp_mk' (N : Subgroup G) [N.Normal] (φ : G →* H) (HN : N ≤ φ.ker) :
    (QuotientGroup.lift N φ HN).comp (QuotientGroup.mk' N) = φ :=
  sorry

theorem lift_surjective_of_surjective (N : Subgroup G) [N.Normal] (φ : G →* H)
    (hφ : Function.Surjective φ) (HN : N ≤ φ.ker) :
    Function.Surjective (QuotientGroup.lift N φ HN) :=
  sorry

-- the kernel of the lift is the image of `ker φ`; the lift is injective iff `N = ker φ`
theorem ker_lift (N : Subgroup G) [N.Normal] (φ : G →* H) (HN : N ≤ φ.ker) :
    (QuotientGroup.lift N φ HN).ker = Subgroup.map (QuotientGroup.mk' N) φ.ker :=
  sorry

theorem injective_lift_iff (N : Subgroup G) [N.Normal] (φ : G →* H) (HN : N ≤ φ.ker) :
    Function.Injective (QuotientGroup.lift N φ HN) ↔ N = φ.ker :=
  sorry

end Lift

/-! ### Maps between quotients

A hom `f : G →* H` that sends `N`
into `K` induces `G ⧸ N →* H ⧸ K`: `lift` applied to `G → H → H ⧸ K`. -/

section Map

variable {G : Type u} {H : Type v} [Group G] [Group H] (N : Subgroup G) [N.Normal]

def map (K : Subgroup H) [K.Normal] (f : G →* H) (h : N ≤ K.comap f) : G ⧸ N →* H ⧸ K :=
  sorry

theorem map_mk (K : Subgroup H) [K.Normal] (f : G →* H) (h : N ≤ K.comap f) (x : G) :
    map N K f h x = (f x : H ⧸ K) :=
  sorry

theorem map_mk' (M : Subgroup H) [M.Normal] (f : G →* H) (h : N ≤ M.comap f) (x : G) :
    map N M f h (mk' _ x) = (f x : H ⧸ M) :=
  sorry

theorem map_surjective_of_surjective (M : Subgroup H) [M.Normal] (f : G →* H)
    (hf : Function.Surjective (mk ∘ f : G → H ⧸ M)) (h : N ≤ M.comap f) :
    Function.Surjective (map N M f h) :=
  sorry

theorem ker_map (M : Subgroup H) [M.Normal] (f : G →* H) (h : N ≤ Subgroup.comap f M) :
    (map N M f h).ker = Subgroup.map (mk' N) (M.comap f) :=
  sorry

theorem map_injective_iff (M : Subgroup H) [M.Normal] (f : G →* H) (h : N ≤ M.comap f) :
    Function.Injective (map N M f h) ↔ M.comap f ≤ N :=
  sorry

-- (Mathlib: `h` defaults to `(Subgroup.comap_id N).le`; here it is passed)
theorem map_id_apply (h : N ≤ Subgroup.comap (MonoidHom.id _) N) (x : G ⧸ N) :
    map N N (MonoidHom.id _) h x = x :=
  sorry

theorem map_id (h : N ≤ Subgroup.comap (MonoidHom.id _) N) :
    map N N (MonoidHom.id _) h = MonoidHom.id _ :=
  sorry

-- (Mathlib: `hgf` defaults to the composite of `hf` and `hg`; here it is passed)
theorem map_map {I : Type w} [Group I] (M : Subgroup H) (O : Subgroup I) [M.Normal] [O.Normal]
    (f : G →* H) (g : H →* I) (hf : N ≤ Subgroup.comap f M) (hg : M ≤ Subgroup.comap g O)
    (hgf : N ≤ Subgroup.comap (g.comp f) O) (x : G ⧸ N) :
    map M O g hg (map N M f hf x) = map N O (g.comp f) hgf x :=
  sorry

theorem map_comp_map {I : Type w} [Group I] (M : Subgroup H) (O : Subgroup I) [M.Normal] [O.Normal]
    (f : G →* H) (g : H →* I) (hf : N ≤ Subgroup.comap f M) (hg : M ≤ Subgroup.comap g O)
    (hgf : N ≤ Subgroup.comap (g.comp f) O) :
    (map M O g hg).comp (map N M f hf) = map N O (g.comp f) hgf :=
  sorry

end Map

/-! ### Isomorphic quotients

An isomorphism `e : G ≃* H` carrying `G'` onto `H'` induces `G ⧸ G' ≃* H ⧸ H'`. -/

section congr

variable {G : Type u} {H : Type v} [Group G] [Group H]
variable (G' : Subgroup G) (H' : Subgroup H) [Subgroup.Normal G'] [Subgroup.Normal H']

def congr (e : G ≃* H) (he : G'.map e.toMonoidHom = H') : G ⧸ G' ≃* H ⧸ H' :=
  sorry

theorem congr_mk (e : G ≃* H) (he : G'.map e.toMonoidHom = H') (x : G) :
    congr G' H' e he (mk x) = (e x : H ⧸ H') :=
  sorry

theorem congr_mk' (e : G ≃* H) (he : G'.map e.toMonoidHom = H') (x : G) :
    congr G' H' e he (mk' G' x) = mk' H' (e x) :=
  sorry

theorem congr_apply (e : G ≃* H) (he : G'.map e.toMonoidHom = H') (x : G) :
    congr G' H' e he x = mk' H' (e x) :=
  sorry

-- (Mathlib: `he` defaults to `Subgroup.map_id G'`; here it is passed)
theorem congr_refl (he : G'.map (MulEquiv.refl G).toMonoidHom = G') :
    congr G' G' (MulEquiv.refl G) he = MulEquiv.refl (G ⧸ G') :=
  sorry

end congr

end QuotientGroup

end My
