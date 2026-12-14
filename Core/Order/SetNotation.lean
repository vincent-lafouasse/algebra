import Core.Order.Bounds.Defs

/-! # `sSup`, `sInf`, `⋃₀`, `⋂₀` on sets

Mathlib: `Mathlib/Order/SetNotation.lean`.

A family of sets `S : Set (Set α)` has a union `⋃₀ S` (`sUnion`, equal to `sSup S`) and an
intersection `⋂₀ S` (`sInter`, equal to `sInf S`). Not here yet: the indexed versions `⋃ i, s i`,
`⋂ i, s i`, `⨆ i, f i`, `⨅ i, f i`. -/

universe u

namespace My

namespace Set

variable {α : Type u}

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

theorem sSup_eq_sUnion (S : Set (Set α)) : sSup S = ⋃₀ S :=
  rfl

theorem sInf_eq_sInter (S : Set (Set α)) : sInf S = ⋂₀ S :=
  rfl

end Set

end My
