import Algebra.GroupTheory.QuotientGroup.Defs
import Algebra.Group.Action

/-! # Orbits, stabilizers

Mathlib: `Mathlib/GroupTheory/GroupAction/Defs.lean` (`orbit`, `stabilizer`, `orbitRel`),
`Mathlib/GroupTheory/GroupAction/Quotient.lean` (`orbitEquivQuotientStabilizer`). The actions
themselves are in `Algebra/Group/Action`.

- `orbit G a` is where `a` can be moved: `{g • a | g : G}`.
- `stabilizer G a` is what fixes `a`: a subgroup of `G`.
- `orbitRel G α` is "same orbit", an equivalence relation: the orbits partition `α`.

Orbit–stabilizer, as a bijection: `orbit G a ≃ G ⧸ stabilizer G a`. No finiteness is needed. -/

universe u v

namespace My

namespace MulAction

variable (G : Type u) {α : Type v} [Group G] [MulAction G α]

/-! ### Orbits -/

def orbit (a : α) : Set α :=
  {b | ∃ g : G, g • a = b}

variable {G}

theorem mem_orbit_iff {a b : α} : b ∈ orbit G a ↔ ∃ g : G, g • a = b :=
  sorry

theorem mem_orbit (a : α) (g : G) : g • a ∈ orbit G a :=
  sorry

theorem mem_orbit_self (a : α) : a ∈ orbit G a :=
  sorry

-- two orbits that meet are equal
theorem orbit_eq_iff {a b : α} : orbit G a = orbit G b ↔ a ∈ orbit G b :=
  sorry

/-! ### Being in the same orbit -/

variable (G α)

-- `a ~ b` when `a ∈ orbit G b`
def orbitRel : Setoid α where
  r a b := sorry
  iseqv := sorry

variable {G α}

-- theorem orbitRel_apply {a b : α} : (orbitRel G α).r a b ↔ a ∈ orbit G b :=
-- sorry

/-! ### Stabilizers -/

variable (G)

def stabilizer (a : α) : Subgroup G where
  carrier := sorry
  mul_mem' := sorry
  one_mem' := sorry
  inv_mem' := sorry

variable {G}

theorem mem_stabilizer_iff {a : α} {g : G} : g ∈ stabilizer G a ↔ g • a = a :=
  sorry

/-- The points that every element fixes (Mathlib: `MulAction.fixedPoints`). For conjugation
these are the central elements (`ConjAct.fixedPoints_eq_center`). -/
def fixedPoints (G : Type u) (α : Type v) [Group G] [MulAction G α] : Set α :=
  sorry

theorem mem_fixedPoints {a : α} : a ∈ fixedPoints G α ↔ ∀ g : G, g • a = a :=
  sorry

/-! ### Orbit–stabilizer

The orbit is a set, so its type is the subtype `{b // b ∈ orbit G a}` (Mathlib writes
`orbit G a`, coerced to a type). -/

variable (G)

noncomputable def orbitEquivQuotientStabilizer (a : α) :
    { b // b ∈ orbit G a } ≃ G ⧸ stabilizer G a :=
  sorry

end MulAction

/-! ### The action on itself -/

section

variable {G : Type u} [Group G]

-- one orbit, and nothing but `1` fixes anything (not in Mathlib in this form)
theorem MulAction.orbit_self_eq_univ (a : G) : MulAction.orbit G a = Set.univ :=
  sorry

-- (not in Mathlib in this form: `IsCancelSMul.stabilizer_eq_bot`)
theorem MulAction.stabilizer_self_eq_bot (a : G) : MulAction.stabilizer G a = ⊥ :=
  sorry

end

end My
