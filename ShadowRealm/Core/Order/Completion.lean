import Core.Order.Bounds.Defs
import Core.Order.Hom.Basic
import Core.Order.Concept

/-! # The Dedekind–MacNeille completion

Mathlib: `Mathlib/Order/Completion.lean`.

`DedekindCut α`: the concepts of `≤` on `α`, pairs `(A.left, A.right)` with
`upperBounds A.left = A.right` and `lowerBounds A.right = A.left`. It is a complete lattice into
which `α` embeds by `principal`; for `α = ℚ`, the Dedekind cuts give ℝ extended by `±∞`.
A complete lattice is already its own completion (`principalIso`).

Not yet: `principalEmbedding`, `factorEmbedding` (the universal property) ⇒ `↪o`. -/

universe u

namespace My

variable {α : Type u}

abbrev DedekindCut (α : Type u) [Preorder α] :=
  Concept α α (· ≤ ·)

namespace DedekindCut

section Preorder

variable [Preorder α]

abbrev left (A : DedekindCut α) : Set α :=
  A.extent

abbrev right (A : DedekindCut α) : Set α :=
  A.intent

theorem ext {A B : DedekindCut α} (h : A.left = B.left) : A = B :=
  sorry

theorem ext' {A B : DedekindCut α} (h : A.right = B.right) : A = B :=
  sorry

theorem upperBounds_left (A : DedekindCut α) : upperBounds A.left = A.right :=
  sorry

theorem lowerBounds_right (A : DedekindCut α) : lowerBounds A.right = A.left :=
  sorry

def principal (a : α) : DedekindCut α :=
  sorry

theorem principal_le_principal {a b : α} : principal a ≤ principal b ↔ a ≤ b :=
  sorry

theorem principal_lt_principal {a b : α} : principal a < principal b ↔ a < b :=
  sorry

theorem principal_le_iff {a : α} {c : DedekindCut α} : principal a ≤ c ↔ a ∈ c.left :=
  sorry

end Preorder

theorem principal_inj [PartialOrder α] {a b : α} : principal a = principal b ↔ a = b :=
  sorry

section CompleteLattice

variable [CompleteLattice α]

def principalIso : α ≃o DedekindCut α :=
  sorry

theorem principalIso_symm_apply (A : DedekindCut α) : principalIso.symm A = sSup A.left :=
  sorry

end CompleteLattice

end DedekindCut

end My
