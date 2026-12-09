import Algebra.GroupTheory.Center
import Algebra.GroupTheory.QuotientGroup.Basic

/-! # Inner and outer automorphisms

Mathlib: no named `Inn` / `Out`; it works with `MulAut.conj.range` directly (see
`Mathlib/Algebra/Group/End.lean` for `MulAut.conj`).

`Inn G` is the image of `MulAut.conj : G →* MulAut G`, the automorphisms `x ↦ g * x * g⁻¹`.
It is normal in `MulAut G`, so `Out G := MulAut G ⧸ Inn G` is a group. Since the kernel of
`conj` is the center (`MulAut.ker_conj`), the first isomorphism theorem gives
`G ⧸ center G ≃* Inn G`. -/

universe u

namespace My

variable (G : Type u) [Group G]

/-- The inner automorphisms of `G`: the image of `MulAut.conj` (not in Mathlib). -/
def Inn : Subgroup (MulAut G) :=
  (MulAut.conj : G →* MulAut G).range

variable {G}

-- the interface: read membership through this, not through `range` (not in Mathlib)
theorem mem_inn_iff {φ : MulAut G} : φ ∈ Inn G ↔ ∃ g : G, MulAut.conj g = φ :=
  sorry

theorem conj_mem_inn (g : G) : MulAut.conj g ∈ Inn G :=
  sorry

-- Mathlib states this for `MulAut.conj.range`
instance : (Inn G).Normal :=
  sorry

variable (G)

/-- The outer automorphism group `Aut(G) / Inn(G)` (not in Mathlib). -/
def Out : Type u :=
  MulAut G ⧸ Inn G

-- `Out G` is the quotient group, unfolded once (`inferInstanceAs` finds `Quotient.group`)
instance : Group (Out G) :=
  sorry

/-- `G ⧸ Z(G) ≃* Inn(G)` (not in Mathlib under this name). The first isomorphism theorem
applied to `MulAut.conj`, whose kernel is the center (`MulAut.ker_conj`). The two quotients
`G ⧸ ker conj` and `G ⧸ center G` are different types, related by the equation
`ker conj = center G`. -/
noncomputable def quotientCenterEquivInn : G ⧸ Subgroup.center G ≃* Inn G :=
  sorry

end My
