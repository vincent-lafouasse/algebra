import Core.Order.BooleanAlgebra.Defs
import Core.Order.Disjoint

/-! # Heyting algebras

Mathlib: `Mathlib/Order/Notation.lean` (`HImp`, `⇨`), `Mathlib/Order/Heyting/Basic.lean`.

A Heyting algebra is a bounded lattice with an implication `a ⇨ b`, the largest `c` with
`c ⊓ a ≤ b` (`le_himp_iff`). It is the algebra of intuitionistic logic, as Boolean algebras are
of classical logic: `aᶜ = a ⇨ ⊥`, but `aᶜᶜ = a` can fail (only `a ≤ aᶜᶜ`). The open sets of a
topological space form one. Every Boolean algebra is a Heyting algebra, with `a ⇨ b = aᶜ ⊔ b`.

Not here: co-Heyting and bi-Heyting algebras (`\`, `￢`), Mathlib's route from Boolean
algebras. -/

universe u

namespace My

class HImp (α : Type u) where
  himp : α → α → α

export HImp (himp)

infixr:60 " ⇨ " => himp

class GeneralizedHeytingAlgebra (α : Type u) extends Lattice α, OrderTop α, HImp α where
  le_himp_iff (a b c : α) : a ≤ b ⇨ c ↔ a ⊓ b ≤ c

class HeytingAlgebra (α : Type u) extends GeneralizedHeytingAlgebra α, OrderBot α, Compl α where
  himp_bot (a : α) : a ⇨ ⊥ = aᶜ

variable {α : Type u}

section GeneralizedHeytingAlgebra

variable [GeneralizedHeytingAlgebra α] {a b c d : α}

theorem le_himp_iff : a ≤ b ⇨ c ↔ a ⊓ b ≤ c :=
  sorry

theorem himp_self : a ⇨ a = ⊤ :=
  sorry

theorem himp_inf_le : (a ⇨ b) ⊓ a ≤ b :=
  sorry

theorem himp_eq_top_iff : a ⇨ b = ⊤ ↔ a ≤ b :=
  sorry

theorem himp_le_himp (hab : a ≤ b) (hcd : c ≤ d) : b ⇨ c ≤ a ⇨ d :=
  sorry

instance (priority := 100) GeneralizedHeytingAlgebra.toDistribLattice : DistribLattice α :=
  sorry

end GeneralizedHeytingAlgebra

section HeytingAlgebra

variable [HeytingAlgebra α] {a b : α}

theorem himp_bot (a : α) : a ⇨ ⊥ = aᶜ :=
  sorry

theorem le_compl_iff_disjoint_right : a ≤ bᶜ ↔ Disjoint a b :=
  sorry

theorem le_compl_compl : a ≤ aᶜᶜ :=
  sorry

theorem compl_compl_compl (a : α) : aᶜᶜᶜ = aᶜ :=
  sorry

end HeytingAlgebra

-- (not in Mathlib, which goes through `BooleanAlgebra.toBiheytingAlgebra`)
instance (priority := 100) BooleanAlgebra.toHeytingAlgebra [BooleanAlgebra α] :
    HeytingAlgebra α :=
  sorry

end My
