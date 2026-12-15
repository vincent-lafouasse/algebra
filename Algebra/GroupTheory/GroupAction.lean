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

theorem mem_orbit_of_mem_orbit {a₁ a₂ : α} (m : G) (h : a₂ ∈ orbit G a₁) : m • a₂ ∈ orbit G a₁ :=
  sorry

theorem nonempty_orbit (a : α) : Set.Nonempty (orbit G a) :=
  sorry

theorem orbit_smul_subset (m : G) (a : α) : orbit G (m • a) ⊆ orbit G a :=
  sorry

theorem orbit_smul (g : G) (a : α) : orbit G (g • a) = orbit G a :=
  sorry

theorem mem_orbit_smul (g : G) (a : α) : a ∈ orbit G (g • a) :=
  sorry

theorem smul_mem_orbit_smul (g h : G) (a : α) : g • a ∈ orbit G (h • a) :=
  sorry

theorem mem_orbit_symm {a₁ a₂ : α} : a₁ ∈ orbit G a₂ ↔ a₂ ∈ orbit G a₁ :=
  sorry

theorem mem_orbit_trans {a b c : α} (hab : a ∈ orbit G b) (hbc : b ∈ orbit G c) : a ∈ orbit G c :=
  sorry

/-! ### Being in the same orbit -/

variable (G α)

-- `a ~ b` when `a ∈ orbit G b`
-- (binders spelled out: a `sorry` body uses no section variable, and `Setoid α` names only `α`)
def orbitRel (G : Type u) (α : Type v) [Group G] [MulAction G α] : Setoid α where
  r a b := sorry
  iseqv := sorry

variable {G α}

theorem orbitRel_apply {a b : α} : orbitRel G α a b ↔ a ∈ orbit G b :=
  sorry

/-! ### Stabilizers -/

variable (G)

def stabilizer [MulAction G α] (a : α) : Subgroup G where
  carrier := sorry
  mul_mem' := sorry
  one_mem' := sorry
  inv_mem' := sorry

variable {G}

theorem mem_stabilizer_iff {a : α} {g : G} : g ∈ stabilizer G a ↔ g • a = a :=
  sorry

/-- The points that every element fixes (Mathlib: `MulAction.fixedPoints`). For conjugation
these are the central elements (`ConjAct.fixedPoints_eq_center`). -/
def fixedPoints (M : Type u) (α : Type v) [Monoid M] [MulAction M α] : Set α :=
  sorry

theorem mem_fixedPoints {M : Type u} [Monoid M] [MulAction M α] {a : α} :
    a ∈ fixedPoints M α ↔ ∀ m : M, m • a = a :=
  sorry

variable (α) in
-- the points that `m` fixes
def fixedBy {M : Type u} [Monoid M] [MulAction M α] (m : M) : Set α :=
  sorry

theorem mem_fixedBy {M : Type u} [Monoid M] [MulAction M α] {m : M} {a : α} :
    a ∈ fixedBy α m ↔ m • a = a :=
  sorry

/-! ### Orbit–stabilizer -/

variable (G)

noncomputable def orbitEquivQuotientStabilizer (a : α) : orbit G a ≃ G ⧸ stabilizer G a :=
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
