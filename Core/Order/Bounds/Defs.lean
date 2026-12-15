import Core.Data.Set

/-! # Upper and lower bounds

Mathlib: `Mathlib/Order/Bounds/Defs.lean` (the definitions), `Mathlib/Order/Bounds/Basic.lean`
(`mem_upperBounds`, `bddAbove_def`).

Mathlib writes each definition once and gets the dual from `@[to_dual]`; here both are spelled
out.

The `_def` lemmas are the interface (the definitions stay opaque). Some are not in Mathlib,
where these definitions unfold by `Iff.rfl`: here, `isLeast_def`, `isGreatest_def`, `isLUB_def`,
`isGLB_def`, and the `isCofinal`/`isCoinitial` ones. The lemmas are in
`Core/Order/Bounds/Basic.lean`. Not here: `OrderSupSet`, `OrderInfSet`. -/

universe u

namespace My

-- the operations of a complete lattice
class SupSet (α : Type u) where
  sSup : Set α → α

class InfSet (α : Type u) where
  sInf : Set α → α

export SupSet (sSup)
export InfSet (sInf)
variable {α : Type u} [LE α] {s : Set α} {a : α}

def upperBounds [LE α] (s : Set α) : Set α :=
  {maj : α | ∀ x ∈ s, x ≤ maj}

def lowerBounds [LE α] (s : Set α) : Set α :=
  {min : α | ∀ x ∈ s, min ≤ x}

-- (Mathlib: `Order/Bounds/Basic.lean`)
theorem mem_upperBounds : a ∈ upperBounds s ↔ ∀ x ∈ s, x ≤ a :=
  Iff.rfl

-- (Mathlib: `Order/Bounds/Basic.lean`)
theorem mem_lowerBounds : a ∈ lowerBounds s ↔ ∀ x ∈ s, a ≤ x :=
  Iff.rfl

def BddAbove [LE α] (s : Set α) : Prop :=
  (upperBounds s).Nonempty

def BddBelow [LE α] (s : Set α) : Prop :=
  (lowerBounds s).Nonempty

-- (Mathlib: `Order/Bounds/Basic.lean`)
theorem bddAbove_def : BddAbove s ↔ ∃ x, ∀ y ∈ s, y ≤ x :=
  Iff.rfl

-- (Mathlib: `Order/Bounds/Basic.lean`)
theorem bddBelow_def : BddBelow s ↔ ∃ x, ∀ y ∈ s, x ≤ y :=
  Iff.rfl

-- `a` is in `s` and below everything in `s`
def IsLeast [LE α] (s : Set α) (a : α) : Prop :=
  a ∈ s ∩ (lowerBounds s)

def IsGreatest [LE α] (s : Set α) (a : α) : Prop :=
  a ∈ s ∩ (upperBounds s)

-- (not in Mathlib, where the definition unfolds)
theorem isLeast_def : IsLeast s a ↔ a ∈ s ∧ a ∈ lowerBounds s :=
  Iff.rfl

-- (not in Mathlib, where the definition unfolds)
theorem isGreatest_def : IsGreatest s a ↔ a ∈ s ∧ a ∈ upperBounds s :=
  Iff.rfl

-- the least upper bound
def IsLUB [LE α] (s : Set α) : α → Prop :=
  IsLeast (upperBounds s)

def IsGLB [LE α] (s : Set α) : α → Prop :=
  IsGreatest (lowerBounds s)

-- (not in Mathlib, where the definition unfolds)
theorem isLUB_def : IsLUB s a ↔ IsLeast (upperBounds s) a :=
  Iff.rfl

-- (not in Mathlib, where the definition unfolds)
theorem isGLB_def : IsGLB s a ↔ IsGreatest (lowerBounds s) a :=
  Iff.rfl

/-! ### Cofinal and coinitial sets -/

-- every element of `s` lies below some element of `t`
def IsCofinalFor [LE α] (s t : Set α) : Prop :=
  ∀ x ∈ s, ∃ y ∈ t, x ≤ y

-- every element of `s` lies above some element of `t`
def IsCoinitialFor [LE α] (s t : Set α) : Prop :=
  ∀ x ∈ s, ∃ y ∈ t, y ≤ x

theorem isCofinalFor_def {t : Set α} : IsCofinalFor s t ↔ ∀ ⦃a⦄, a ∈ s → ∃ b ∈ t, a ≤ b :=
  Iff.rfl

theorem isCoinitialFor_def {t : Set α} : IsCoinitialFor s t ↔ ∀ ⦃a⦄, a ∈ s → ∃ b ∈ t, b ≤ a :=
  Iff.rfl

-- `s` reaches above every element
def IsCofinal [LE α] (s : Set α) : Prop :=
  ∀ x, ∃ y ∈ s, x ≤ y

-- `s` reaches below every element
def IsCoinitial [LE α] (s : Set α) : Prop :=
  ∀ x, ∃ y ∈ s, y ≤ x

theorem isCofinal_def : IsCofinal s ↔ ∀ x, ∃ y ∈ s, x ≤ y :=
  Iff.rfl

theorem isCoinitial_def : IsCoinitial s ↔ ∀ x, ∃ y ∈ s, y ≤ x :=
  Iff.rfl

end My
