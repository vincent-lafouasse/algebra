import Algebra.GroupTheory.Subgroup.Center

/-! # Centralizers

Mathlib: `Mathlib/GroupTheory/Subgroup/Centralizer.lean`.

`centralizer s` is the set of elements that commute with every element of the set `s`.
The centralizer of one element `g` is `centralizer {g}`. -/

universe u v

namespace My

namespace Subgroup

variable {G : Type u} [Group G]

def centralizer (s : Set G) : Subgroup G where
  carrier := sorry
  mul_mem' := sorry
  one_mem' := sorry
  inv_mem' := sorry

theorem mem_centralizer_iff {g : G} {s : Set G} : g ∈ centralizer s ↔ ∀ h ∈ s, h * g = g * h :=
  sorry

theorem mem_centralizer_singleton_iff {g k : G} : k ∈ centralizer {g} ↔ Commute k g :=
  sorry

theorem center_le_centralizer (s : Set G) : center G ≤ centralizer s :=
  sorry

theorem centralizer_univ : centralizer (Set.univ : Set G) = center G :=
  sorry

section More

variable {H K : Subgroup G}

theorem le_centralizer_iff : H ≤ centralizer K ↔ K ≤ centralizer H :=
  sorry

theorem centralizer_le {s t : Set G} (h : s ⊆ t) : centralizer t ≤ centralizer s :=
  sorry

theorem centralizer_eq_top_iff_subset {s : Set G} : centralizer s = ⊤ ↔ s ⊆ center G :=
  sorry

theorem centralizer_le_normalizer (s : Set G) : centralizer s ≤ normalizer s :=
  sorry

instance normal_centralizer [H.Normal] : (centralizer H : Subgroup G).Normal :=
  sorry

theorem map_centralizer_le_centralizer_image {G' : Type v} [Group G'] (s : Set G) (f : G →* G') :
    (Subgroup.centralizer s).map f ≤ Subgroup.centralizer (f '' s) :=
  sorry

end More

end Subgroup

end My
