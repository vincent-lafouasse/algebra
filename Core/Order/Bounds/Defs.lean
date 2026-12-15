import Core.Data.Set

/-! # Upper and lower bounds

Mathlib: `Mathlib/Order/Bounds/Defs.lean` (the definitions), `Mathlib/Order/Bounds/Basic.lean`
(`mem_upperBounds`, `bddAbove_def`).

Mathlib writes each definition once and gets the dual from `@[to_dual]`; here both are spelled
out.

The `_def` lemmas are the interface (the definitions stay opaque). Some are not in Mathlib,
where these definitions unfold by `Iff.rfl`: here, `mem_lowerBounds`, `bddBelow_def`,
`isLeast_def`, `isGreatest_def`, `isLUB_def`, `isGLB_def`, and the `isCofinal`/`isCoinitial`
ones. The lemmas are in `Core/Order/Bounds/Basic.lean`. Not here: `OrderSupSet`,
`OrderInfSet`. -/

universe u

namespace My

-- the operations of a complete lattice (Mathlib: here too)
class SupSet (α : Type u) where
  sSup : Set α → α

class InfSet (α : Type u) where
  sInf : Set α → α

export SupSet (sSup)
export InfSet (sInf)
variable {α : Type u} [Preorder α] {s : Set α} {a : α}

def upperBounds (s : Set α) : Set α :=
  sorry

def lowerBounds (s : Set α) : Set α :=
  sorry

-- (Mathlib: `Order/Bounds/Basic.lean`)
theorem mem_upperBounds : a ∈ upperBounds s ↔ ∀ x ∈ s, x ≤ a :=
  sorry

-- (Mathlib: `Order/Bounds/Basic.lean`)
theorem mem_lowerBounds : a ∈ lowerBounds s ↔ ∀ x ∈ s, a ≤ x :=
  sorry

def BddAbove (s : Set α) : Prop :=
  sorry

def BddBelow (s : Set α) : Prop :=
  sorry

-- (Mathlib: `Order/Bounds/Basic.lean`)
theorem bddAbove_def : BddAbove s ↔ ∃ x, ∀ y ∈ s, y ≤ x :=
  sorry

-- (Mathlib: `Order/Bounds/Basic.lean`)
theorem bddBelow_def : BddBelow s ↔ ∃ x, ∀ y ∈ s, x ≤ y :=
  sorry

-- `a` is in `s` and below everything in `s`
def IsLeast (s : Set α) (a : α) : Prop :=
  sorry

def IsGreatest (s : Set α) (a : α) : Prop :=
  sorry

-- the least upper bound
def IsLUB (s : Set α) : α → Prop :=
  sorry

def IsGLB (s : Set α) : α → Prop :=
  sorry

-- (not in Mathlib, where the definition unfolds)
theorem isLeast_def : IsLeast s a ↔ a ∈ s ∧ a ∈ lowerBounds s :=
  sorry

-- (not in Mathlib, where the definition unfolds)
theorem isGreatest_def : IsGreatest s a ↔ a ∈ s ∧ a ∈ upperBounds s :=
  sorry

-- (not in Mathlib, where the definition unfolds)
theorem isLUB_def : IsLUB s a ↔ IsLeast (upperBounds s) a :=
  sorry

-- (not in Mathlib, where the definition unfolds)
theorem isGLB_def : IsGLB s a ↔ IsGreatest (lowerBounds s) a :=
  sorry

/-! ### Cofinal and coinitial sets -/

-- every element of `s` lies below some element of `t`
def IsCofinalFor (s t : Set α) : Prop :=
  sorry

-- every element of `s` lies above some element of `t`
def IsCoinitialFor (s t : Set α) : Prop :=
  sorry

-- `s` reaches above every element
def IsCofinal (s : Set α) : Prop :=
  sorry

-- `s` reaches below every element
def IsCoinitial (s : Set α) : Prop :=
  sorry

theorem isCofinalFor_def {t : Set α} : IsCofinalFor s t ↔ ∀ ⦃a⦄, a ∈ s → ∃ b ∈ t, a ≤ b :=
  sorry

theorem isCoinitialFor_def {t : Set α} : IsCoinitialFor s t ↔ ∀ ⦃a⦄, a ∈ s → ∃ b ∈ t, b ≤ a :=
  sorry

theorem isCofinal_def : IsCofinal s ↔ ∀ x, ∃ y ∈ s, x ≤ y :=
  sorry

theorem isCoinitial_def : IsCoinitial s ↔ ∀ x, ∃ y ∈ s, y ≤ x :=
  sorry

end My
