import Algebra.Group.Hom
import Algebra.Group.MinimalAxioms
import Core.Basic.SetLike.Basic

/-! # Subgroups

Mathlib: `Mathlib/Algebra/Group/Subgroup/Defs.lean`.

A subgroup is a set (its `carrier`) closed under `*`, `1` and `⁻¹`. Mathlib builds it as
`Subgroup extends Submonoid extends Subsemigroup`, with the same field names as here.

`Subgroup G` is a `SetLike` with `coe := carrier`, so `x ∈ H`, `(H : Set G)` and `↥H` all come
from `SetLike`'s generic instances (as in Mathlib). The fields are primed (`mul_mem'`) and the
unprimed theorems (`H.mul_mem`) are the API.

A subgroup is also a group in its own right: `↥H`, the type of elements `⟨x, hx⟩` with
`hx : x ∈ H`. -/

universe u v

namespace My

structure Subgroup (G : Type u) [Group G] where
  carrier : Set G
  mul_mem' {a b : G} : a ∈ carrier → b ∈ carrier → a * b ∈ carrier
  one_mem' : (1 : G) ∈ carrier
  inv_mem' {x : G} : x ∈ carrier → x⁻¹ ∈ carrier

namespace Subgroup

variable {G : Type u} [Group G]

attribute [coe] Subgroup.carrier

-- the carrier is the underlying set, and it determines the subgroup (the other fields are proofs).
instance : SetLike (Subgroup G) G :=
  let coe : Subgroup G → Set G := Subgroup.carrier
  let coe_injective : Function.Injective coe := by
    intro p q (he : coe p = coe q)
    obtain ⟨carrier_p, _, _, _⟩ := p
    obtain ⟨carrier_q, _, _, _⟩ := q
    change carrier_p = carrier_q at he
    subst he
    rfl
  SetLike.mk coe coe_injective

theorem mem_carrier {H : Subgroup G} {x : G} : x ∈ H.carrier ↔ x ∈ H :=
  Iff.rfl

-- two subgroups with the same elements are equal (the closure proofs don't matter)
theorem ext {H K : Subgroup G} (h : ∀ x, x ∈ H ↔ x ∈ K) : H = K :=
  SetLike.ext h

theorem ext_iff {H K : Subgroup G} : H = K ↔ ∀ x, x ∈ H ↔ x ∈ K := by
  refine ⟨?_, ext⟩
  intro he
  intro x
  subst he
  rfl

-- `K` with its carrier replaced by an equal set (to control definitional unfolding)
protected def copy (K : Subgroup G) (s : Set G) (hs : s = K) : Subgroup G :=
  sorry

theorem coe_copy (K : Subgroup G) (s : Set G) (hs : s = K) : (K.copy s hs : Set G) = s :=
  sorry

theorem copy_eq (K : Subgroup G) (s : Set G) (hs : s = K) : K.copy s hs = K :=
  sorry

/-! ### Membership: the unprimed API -/

section Membership

variable (H : Subgroup G) {x y : G}

protected theorem one_mem : (1 : G) ∈ H :=
  H.one_mem'

protected theorem mul_mem : x ∈ H → y ∈ H → x * y ∈ H :=
  H.mul_mem'

protected theorem inv_mem : x ∈ H → x⁻¹ ∈ H :=
  H.inv_mem'

theorem inv_mem_iff : x⁻¹ ∈ H ↔ x ∈ H := by
  refine ⟨?_, H.inv_mem⟩
  intro (h : x⁻¹ ∈ H)
  replace h := H.inv_mem h
  rw [inv_inv] at h
  exact h

theorem mul_mem_cancel_left (h : x ∈ H) : x * y ∈ H ↔ y ∈ H := by
  refine ⟨?_, H.mul_mem h⟩
  intro h'
  replace h := H.inv_mem h
  replace h' := H.mul_mem h h'
  rw [inv_mul_cancel_left] at h'
  exact h'

theorem mul_mem_cancel_right (h : x ∈ H) : y * x ∈ H ↔ y ∈ H := by
  refine ⟨?_, λ h' => H.mul_mem h' h⟩
  intro h'
  replace h := H.inv_mem h
  replace h' := H.mul_mem h' h
  rw [mul_inv_cancel_right] at h'
  exact h'

-- a statement about inverses of elements of `H` is one about elements of `H`
protected theorem exists_inv_mem_iff_exists_mem (K : Subgroup G) {P : G → Prop} :
    (∃ x : G, x ∈ K ∧ P x⁻¹) ↔ ∃ x ∈ K, P x :=
  sorry

end Membership

/-! ### The one-step subgroup test

A nonempty set closed under `x * y⁻¹` is a subgroup: `1` comes from `x * x⁻¹`, then `y⁻¹` from
`1 * y⁻¹`, then `x * y` from `x * (y⁻¹)⁻¹`. One closure proof instead of three, for building a
subgroup from a bare carrier. -/

-- (Mathlib: same name and shape; `ofDiv` because `x * y⁻¹` is `x / y` there)
def ofDiv (s : Set G) (hsn : s.Nonempty) (hs : ∀ x ∈ s, ∀ y ∈ s, x * y⁻¹ ∈ s) : Subgroup G :=
  have this_one_mem : (1 : G) ∈ s := by
    let ⟨x, hx⟩ := hsn
    have h := hs x hx x hx
    rw [mul_inv_cancel] at h
    exact h
  have this_inv_mem : ∀ {x : G}, x ∈ s → x⁻¹ ∈ s := by
    intro x hx
    have h' := hs 1 this_one_mem x hx
    rw [one_mul] at h'
    exact h'
  have this_mul_mem : ∀ {a b : G}, a ∈ s → b ∈ s → a * b ∈ s := by
    intro a b ha hb
    have h' := hs a ha b⁻¹ (this_inv_mem hb)
    rw [inv_inv] at h'
    exact h'
  Subgroup.mk s this_mul_mem this_one_mem this_inv_mem

-- (not in Mathlib, where membership in `ofDiv` unfolds by `Iff.rfl`)
theorem mem_ofDiv {s : Set G} {hsn : s.Nonempty} {hs : ∀ x ∈ s, ∀ y ∈ s, x * y⁻¹ ∈ s} {x : G} :
    x ∈ ofDiv s hsn hs ↔ x ∈ s :=
  Iff.rfl

/-! ### Inclusion `H ≤ K` -/

instance : PartialOrder (Subgroup G) :=
  PartialOrder.ofSetLike (Subgroup G)

/-! ### A subgroup as a group -/

section AsGroup

variable (H : Subgroup G)

instance : Mul H :=
  Mul.mk λ ⟨x, hx⟩ ⟨y, hy⟩ => ⟨x * y, H.mul_mem hx hy⟩

instance : One H :=
  One.mk ⟨1, H.one_mem⟩

instance : Inv H :=
  Inv.mk λ ⟨x, hx⟩ => ⟨x⁻¹, H.inv_mem hx⟩

-- the three left axioms; `Group.ofLeftAxioms` proves `mul_one` and `mul_inv_cancel`
instance toGroup : Group H :=
  let this_mul_assoc : ∀ a b c : H, a * b * c = a * (b * c) := λ ⟨a, _⟩ ⟨b, _⟩ ⟨c, _⟩ =>
    Subtype.ext <| mul_assoc a b c
  let this_one_mul : ∀ x : H, 1 * x = x := λ ⟨x, _⟩ => Subtype.ext <| one_mul x
  let this_inv_mul_cancel : ∀ x : H, x⁻¹ * x = 1 := λ ⟨x, _⟩ => Subtype.ext <| inv_mul_cancel x
  Group.ofLeftAxioms this_mul_assoc this_one_mul this_inv_mul_cancel

-- the operations of `↥H` are those of `G`
theorem coe_mul (x y : H) : ((x * y : H) : G) = x * y :=
  rfl

theorem coe_inv (x : H) : ((x⁻¹ : H) : G) = (x : G)⁻¹ :=
  rfl

theorem coe_one : ((1 : H) : G) = 1 :=
  rfl

-- the inclusion `↥H → G`, as a hom
def subtype : H →* G where
  toFun := Subtype.val
  map_one' := rfl
  map_mul' := λ _ _ => rfl

theorem subtype_apply {H : Subgroup G} (x : H) : H.subtype x = x :=
  rfl

theorem subtype_injective : Function.Injective H.subtype := by
  intro ⟨av, _⟩ ⟨bv, _⟩
  intro (he : av = bv)
  exact Subtype.ext he

end AsGroup

protected theorem pow_mem (H : Subgroup G) {x : G} (hx : x ∈ H) (n : ℕ) : x ^ n ∈ H :=
  sorry

protected theorem zpow_mem (H : Subgroup G) {x : G} (hx : x ∈ H) (k : ℤ) : x ^ k ∈ H :=
  sorry

/-! ### The inclusion of a smaller subgroup -/

-- `↥H → ↥K` for `H ≤ K`, as a hom (`coe_inclusion` is the interface)
def inclusion {H K : Subgroup G} (h : H ≤ K) : H →* K :=
  sorry

theorem coe_inclusion {H K : Subgroup G} (h : H ≤ K) (a : H) : (inclusion h a : G) = a :=
  sorry

theorem inclusion_injective {H K : Subgroup G} (h : H ≤ K) : Function.Injective (inclusion h) :=
  sorry

theorem inclusion_inj {H K : Subgroup G} (h : H ≤ K) {x y : H} :
    inclusion h x = inclusion h y ↔ x = y :=
  sorry

theorem subtype_comp_inclusion {H K : Subgroup G} (hH : H ≤ K) :
    K.subtype.comp (inclusion hH) = H.subtype :=
  sorry

/-! ### Normal subgroups

`Normal` is a class, so that a quotient `G ⧸ N` can find the proof by itself. Lemmas that
*use* normality take it as an explicit argument `(nH : H.Normal)` (Mathlib's convention), as in
`nH.mem_comm h`. -/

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

-- in a commutative group every subgroup is normal (Mathlib: for `[IsMulCommutative G]`)
theorem normal_of_isMulCommutative {G : Type u} [CommGroup G] (H : Subgroup G) : H.Normal :=
  {
    conj_mem n hn g := by
      rw [mul_comm]
      rw [inv_mul_cancel_left]
      exact hn }

/-! ### The normalizer

`normalizer S`: the `g` whose conjugation `n ↦ g * n * g⁻¹` maps `S` onto itself. It is the
largest subgroup in which `H` is normal (`normal_subgroupOf_iff_le_normalizer`, in
`Subgroup/Basic`), and it is everything exactly when `H` is normal (`normalizer_eq_top_iff`). -/

def normalizer (S : Set G) : Subgroup G :=
  sorry

section Normalizer

variable {H : Subgroup G} {S : Set G} {g : G}

theorem mem_set_normalizer_iff : g ∈ normalizer S ↔ ∀ h, h ∈ S ↔ g * h * g⁻¹ ∈ S :=
  sorry

theorem mem_set_normalizer_iff'' : g ∈ normalizer S ↔ ∀ h, h ∈ S ↔ g⁻¹ * h * g ∈ S :=
  sorry

theorem mem_set_normalizer_iff' : g ∈ normalizer S ↔ ∀ h, h * g ∈ S ↔ g * h ∈ S :=
  sorry

theorem mem_normalizer_iff : g ∈ normalizer H ↔ ∀ h, h ∈ H ↔ g * h * g⁻¹ ∈ H :=
  sorry

theorem mem_normalizer_iff'' : g ∈ normalizer H ↔ ∀ h : G, h ∈ H ↔ g⁻¹ * h * g ∈ H :=
  sorry

theorem mem_normalizer_iff' : g ∈ normalizer H ↔ ∀ n, n * g ∈ H ↔ g * n ∈ H :=
  sorry

theorem le_normalizer : H ≤ normalizer H :=
  sorry

end Normalizer

end Subgroup

end My
