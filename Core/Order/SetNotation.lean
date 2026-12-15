import Core.Order.Bounds.Defs

/-! # Indexed suprema and infima; `⋃₀`, `⋂₀`, `⋃ i`, `⋂ i` on sets

Mathlib: `Mathlib/Order/SetNotation.lean`.

`⨆ i, f i` (`iSup f`) and `⨅ i, f i` (`iInf f`) are the supremum and infimum of an indexed family
`f : ι → α`. A family of sets `S : Set (Set α)` has a union `⋃₀ S` (`sUnion`, equal to `sSup S`)
and an intersection `⋂₀ S` (`sInter`, equal to `sInf S`); an indexed family `s : ι → Set α` has
`⋃ i, s i` (`iUnion`) and `⋂ i, s i` (`iInter`).

The binder notations take core's `explicitBinders` (`⨆ i, f i`, `⨆ (i : ι) (j : κ), f i j`), not
Mathlib's extended binders: no bounded form `⨆ i ∈ s, f i` (write `⨆ i, ⨆ (_ : i ∈ s), f i`). No
delaborators: these print as `iSup λ i => f i`. -/

universe u v

namespace My

variable {α : Type u} {ι : Sort v}

/-- Indexed supremum -/
def iSup [SupSet α] (s : ι → α) : α :=
  sorry

/-- Indexed infimum -/
def iInf [InfSet α] (s : ι → α) : α :=
  sorry

instance (priority := 50) supSet_to_nonempty (α : Type u) [SupSet α] : Nonempty α :=
  sorry

instance (priority := 50) infSet_to_nonempty (α : Type u) [InfSet α] : Nonempty α :=
  sorry

/-- Indexed supremum. -/
macro "⨆ " xs:Lean.explicitBinders ", " b:term:60 : term => do
  return ⟨← Lean.expandExplicitBinders ``iSup xs b⟩

/-- Indexed infimum. -/
macro "⨅ " xs:Lean.explicitBinders ", " b:term:60 : term => do
  return ⟨← Lean.expandExplicitBinders ``iInf xs b⟩

namespace Set

instance : SupSet (Set α) where
  sSup S := {x | ∃ s ∈ S, x ∈ s}

instance : InfSet (Set α) where
  sInf S := {x | ∀ s ∈ S, x ∈ s}

theorem mem_sSup {S : Set (Set α)} {x : α} : x ∈ sSup S ↔ ∃ s ∈ S, x ∈ s :=
  Iff.rfl

theorem mem_sInf {S : Set (Set α)} {x : α} : x ∈ sInf S ↔ ∀ s ∈ S, x ∈ s :=
  Iff.rfl

/-! ### `⋃₀` and `⋂₀`

The names under which topology states its axioms. -/

def sUnion (S : Set (Set α)) : Set α :=
  sSup S

def sInter (S : Set (Set α)) : Set α :=
  sInf S

/-- `⋃₀ S`: the union of a family of sets -/
prefix:110 "⋃₀ " => sUnion

/-- `⋂₀ S`: the intersection of a family of sets -/
prefix:110 "⋂₀ " => sInter

theorem mem_sUnion {x : α} {S : Set (Set α)} : x ∈ ⋃₀ S ↔ ∃ t ∈ S, x ∈ t :=
  Iff.rfl

theorem mem_sInter {x : α} {S : Set (Set α)} : x ∈ ⋂₀ S ↔ ∀ t ∈ S, x ∈ t :=
  Iff.rfl

/-! ### `⋃ i` and `⋂ i` -/

/-- Indexed union of a family of sets -/
def iUnion (s : ι → Set α) : Set α :=
  sorry

/-- Indexed intersection of a family of sets -/
def iInter (s : ι → Set α) : Set α :=
  sorry

/-- Indexed union of a family of sets -/
macro "⋃ " xs:Lean.explicitBinders ", " b:term:60 : term => do
  return ⟨← Lean.expandExplicitBinders ``iUnion xs b⟩

/-- Indexed intersection of a family of sets -/
macro "⋂ " xs:Lean.explicitBinders ", " b:term:60 : term => do
  return ⟨← Lean.expandExplicitBinders ``iInter xs b⟩

theorem mem_iUnion {x : α} {s : ι → Set α} : (x ∈ ⋃ i, s i) ↔ ∃ i, x ∈ s i :=
  sorry

theorem mem_iInter {x : α} {s : ι → Set α} : (x ∈ ⋂ i, s i) ↔ ∀ i, x ∈ s i :=
  sorry

theorem sSup_eq_sUnion (S : Set (Set α)) : sSup S = ⋃₀ S :=
  rfl

theorem sInf_eq_sInter (S : Set (Set α)) : sInf S = ⋂₀ S :=
  rfl

theorem iSup_eq_iUnion (s : ι → Set α) : iSup s = iUnion s :=
  sorry

theorem iInf_eq_iInter (s : ι → Set α) : iInf s = iInter s :=
  sorry

end Set

end My
