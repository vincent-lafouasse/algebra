import Core.Order.CompleteLattice.Defs
import Core.Order.Monotone.Defs

/-! # Formal concept analysis

Mathlib: `Mathlib/Order/Concept.lean`.

A relation `r : α → β → Prop` between objects and attributes. `upperPolar r s`: the attributes
shared by every object of `s`; `lowerPolar r t`: the objects having every attribute of `t`.
A concept is a pair `(s, t)` with each the polar of the other. The concepts of `r` form a
complete lattice, ordered by inclusion of extents.

`Concept.ext` and `Concept.ext'`: a concept is determined by either of its sets. -/

universe u v

namespace My

open Set

variable {α : Type u} {β : Type v} {r : α → β → Prop}

/-! ### Polars -/

def upperPolar (r : α → β → Prop) (s : Set α) : Set β :=
  sorry

def lowerPolar (r : α → β → Prop) (t : Set β) : Set α :=
  sorry

theorem mem_upperPolar_iff {s : Set α} {b : β} : b ∈ upperPolar r s ↔ ∀ ⦃a⦄, a ∈ s → r a b :=
  sorry

theorem mem_lowerPolar_iff {t : Set β} {a : α} : a ∈ lowerPolar r t ↔ ∀ ⦃b⦄, b ∈ t → r a b :=
  sorry

theorem subset_upperPolar_iff_subset_lowerPolar {s : Set α} {t : Set β} :
    t ⊆ upperPolar r s ↔ s ⊆ lowerPolar r t :=
  sorry

theorem subset_lowerPolar_upperPolar (s : Set α) : s ⊆ lowerPolar r (upperPolar r s) :=
  sorry

theorem subset_upperPolar_lowerPolar (t : Set β) : t ⊆ upperPolar r (lowerPolar r t) :=
  sorry

theorem upperPolar_lowerPolar_upperPolar (s : Set α) :
    upperPolar r (lowerPolar r (upperPolar r s)) = upperPolar r s :=
  sorry

theorem lowerPolar_upperPolar_lowerPolar (t : Set β) :
    lowerPolar r (upperPolar r (lowerPolar r t)) = lowerPolar r t :=
  sorry

theorem upperPolar_anti : Antitone (upperPolar r) :=
  sorry

theorem lowerPolar_anti : Antitone (lowerPolar r) :=
  sorry

/-! ### Concepts -/

variable (α β) in
structure Concept (r : α → β → Prop) where
  extent : Set α
  intent : Set β
  upperPolar_extent : upperPolar r extent = intent
  lowerPolar_intent : lowerPolar r intent = extent

namespace Concept

variable {c d : Concept α β r}

theorem ext (h : c.extent = d.extent) : c = d :=
  sorry

theorem ext' (h : c.intent = d.intent) : c = d :=
  sorry

theorem rel_extent_intent {x : α} {y : β} (hx : x ∈ c.extent) (hy : y ∈ c.intent) : r x y :=
  sorry

instance : CompleteLattice (Concept α β r) :=
  sorry

theorem extent_subset_extent_iff : c.extent ⊆ d.extent ↔ c ≤ d :=
  sorry

theorem intent_subset_intent_iff : c.intent ⊆ d.intent ↔ d ≤ c :=
  sorry

end Concept

end My
