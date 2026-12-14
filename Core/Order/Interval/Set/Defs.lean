import Core.Order.Defs.PartialOrder
import Core.Data.Set

/-! # Intervals

Mathlib: `Mathlib/Order/Interval/Set/Defs.lean`.

`I` then two letters, one per end: `o` open, `c` closed, `i` unbounded on that side. `Set.Ici a`
is everything above `a`, `Set.Ioo a b` the open interval `(a, b)`. Not here: Mathlib's
`OrdConnected`. -/

universe u

namespace My

namespace Set

variable {α : Type u} [Preorder α]

def Ioi (a : α) : Set α :=
  sorry

theorem mem_Ioi {a x : α} : x ∈ Ioi a ↔ a < x :=
  sorry

def Ici (a : α) : Set α :=
  sorry

theorem mem_Ici {a x : α} : x ∈ Ici a ↔ a ≤ x :=
  sorry

def Iio (b : α) : Set α :=
  sorry

theorem mem_Iio {b x : α} : x ∈ Iio b ↔ x < b :=
  sorry

def Iic (b : α) : Set α :=
  sorry

theorem mem_Iic {b x : α} : x ∈ Iic b ↔ x ≤ b :=
  sorry

def Ioo (a b : α) : Set α :=
  sorry

theorem mem_Ioo {a b x : α} : x ∈ Ioo a b ↔ a < x ∧ x < b :=
  sorry

def Ico (a b : α) : Set α :=
  sorry

theorem mem_Ico {a b x : α} : x ∈ Ico a b ↔ a ≤ x ∧ x < b :=
  sorry

def Ioc (a b : α) : Set α :=
  sorry

theorem mem_Ioc {a b x : α} : x ∈ Ioc a b ↔ a < x ∧ x ≤ b :=
  sorry

-- the closed interval `[a, b]`: the diamond isomorphism (`ModularLattice.lean`) is between two
def Icc (a b : α) : Set α :=
  sorry

theorem mem_Icc {a b x : α} : x ∈ Icc a b ↔ a ≤ x ∧ x ≤ b :=
  sorry

end Set

end My
