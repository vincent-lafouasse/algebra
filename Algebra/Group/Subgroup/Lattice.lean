import Algebra.Group.Subgroup.Defs
import Base.Order.Notation
import Base.Order.BoundedOrder

/-! # `⊥`, `⊤` and `⊓` for subgroups

Mathlib: `Mathlib/Algebra/Group/Subgroup/Lattice.lean`.

`⊥` is the trivial subgroup `{1}`, `⊤` is all of `G`, `H ⊓ K` is the intersection.
Mathlib makes `Subgroup G` a complete lattice and gets `bot_le`, `le_top`, `inf_le_left`, …
for free; here they are proved by hand. -/

universe u

namespace My

namespace Subgroup

variable {G : Type u} [Group G]

instance : Bot (Subgroup G) := by
  let carrier : Set G := {1}
  have nonempty : carrier.Nonempty := by
    refine ⟨1, ?_⟩
    rw [Set.mem_singleton_iff]
  have closed : ∀ (x : G), x ∈ carrier → ∀ (y : G), y ∈ carrier → x * y⁻¹ ∈ carrier := by
    intro x hx y hy
    rw [Set.mem_singleton_iff]
    rw [Set.mem_singleton_iff] at hx
    rw [Set.mem_singleton_iff] at hy
    subst hx
    subst hy
    exact mul_inv_cancel 1
  exact Bot.mk <| Subgroup.ofDiv carrier nonempty closed

instance : Top (Subgroup G) := by
  let carrier : Set G := Set.univ
  have this_one_mem : 1 ∈ carrier := trivial
  have this_mul_mem : ∀ {a b : G}, a ∈ carrier → b ∈ carrier → a * b ∈ carrier := λ {_ _} _ _ =>
    trivial
  have this_inv_mem : ∀ {x : G}, x ∈ carrier → x⁻¹ ∈ carrier := λ {_} _ => trivial
  refine Top.mk <| Subgroup.mk carrier this_mul_mem this_one_mem this_inv_mem

instance : Min (Subgroup G) :=
  Min.mk λ H K =>
    let carrier : Set G := H ∩ K
    have this_one_mem : 1 ∈ carrier := Set.mem_inter H.one_mem K.one_mem
    have this_mul_mem {a b : G} : a ∈ carrier → b ∈ carrier → a * b ∈ carrier := by
      intro ⟨haH, haK⟩ ⟨hbH, hbK⟩
      have hH : a * b ∈ H := H.mul_mem haH hbH
      have hK : a * b ∈ K := K.mul_mem haK hbK
      exact Set.mem_inter hH hK
    have this_inv_mul {x : G} : x ∈ carrier → x⁻¹ ∈ carrier := λ ⟨hH, hK⟩ =>
      Set.mem_inter (H.inv_mem hH) (K.inv_mem hK)
    Subgroup.mk carrier this_mul_mem this_one_mem this_inv_mul

-- no Max unless we consider closures

protected theorem mem_bot {x : G} : x ∈ (⊥ : Subgroup G) ↔ x = 1 :=
  Iff.rfl

protected theorem mem_top (x : G) : x ∈ (⊤ : Subgroup G) :=
  trivial

protected theorem mem_inf {p p' : Subgroup G} {x : G} : x ∈ p ⊓ p' ↔ x ∈ p ∧ x ∈ p' :=
  Iff.rfl

protected theorem le_top {H : Subgroup G} : H ≤ ⊤ := λ x _ => Subgroup.mem_top x

protected theorem bot_le {H : Subgroup G} : ⊥ ≤ H := by
  intro _ h
  rw [Subgroup.mem_bot] at h
  rw [h]
  exact H.one_mem

protected theorem eq_bot_iff_forall (H : Subgroup G) : H = ⊥ ↔ ∀ x, x ∈ H → x = 1 := by
  apply Iff.intro
  · intro h _ hx
    subst h
    exact Subgroup.mem_bot.mp hx
  · exact λ h => Subgroup.le_antisymm (le_def.mpr h) Subgroup.bot_le

protected theorem eq_top_iff' (H : Subgroup G) : H = ⊤ ↔ ∀ x : G, x ∈ H := by
  apply Iff.intro
  · intro h; subst h
    exact λ x => Subgroup.mem_top x
  · exact λ h => Subgroup.le_antisymm Subgroup.le_top <| le_def.mpr λ x a => h x

protected theorem inf_le_left (H K : Subgroup G) : H ⊓ K ≤ H := λ _ ⟨hH, _⟩ => hH

protected theorem inf_le_right (H K : Subgroup G) : H ⊓ K ≤ K := λ _ ⟨_, hK⟩ => hK

protected theorem le_inf {H K L : Subgroup G} (hK : L ≤ H) (hL : L ≤ K) : L ≤ H ⊓ K := λ _ h =>
  And.intro (hK h) (hL h)

protected theorem min_bot_absorbing {H : Subgroup G} : H ⊓ ⊥ = ⊥ :=
  Subgroup.le_antisymm (Subgroup.inf_le_right H ⊥) Subgroup.bot_le

protected theorem min_top_id {H : Subgroup G} : H ⊓ ⊤ = H := by
  refine Subgroup.le_antisymm (Subgroup.inf_le_left H ⊤) ?_
  refine Subgroup.le_inf (Subgroup.le_refl H) Subgroup.le_top

-- the hand-proved lemmas above, packaged: the general lemmas (`le_top`, `bot_le`, `top_le_iff`,
-- `inf_comm`, `le_inf_iff`, `inf_top_eq`, …) then apply to subgroups
instance : OrderTop (Subgroup G) where
  le_top := λ _ => Subgroup.le_top

instance : OrderBot (Subgroup G) where
  bot_le := λ _ => Subgroup.bot_le

instance : SemilatticeInf (Subgroup G) where
  inf_le_left := Subgroup.inf_le_left
  inf_le_right := Subgroup.inf_le_right
  le_inf := λ _ _ _ => Subgroup.le_inf

-- protected theorem max_bot_id {H : Subgroup G} : H ⊔ ⊥ = H := sorry
-- protected theorem max_top_absorbing {H : Subgroup G} : H ⊔ ⊤ = ⊤ := sorry

end Subgroup

end My
