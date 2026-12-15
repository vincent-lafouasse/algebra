import Core.Order.Defs.PartialOrder
import Core.Data.Set

/-! # Intervals

Mathlib: `Mathlib/Order/Interval/Set/Defs.lean`.

`I` then two letters, one per end: `o` open, `c` closed, `i` unbounded on that side. `Set.Ici a`
is everything above `a`, `Set.Ioo a b` the open interval `(a, b)`. `OrdConnected s`: `s`
contains every interval between two of its elements.

The `mem_` lemmas are the interface; the `_def` lemmas restate it as set-builder equalities
(Mathlib's, which unfold by `rfl` there). -/

universe u

namespace My

namespace Set

variable {α : Type u} [Preorder α]

def Ioi [Preorder α] (a : α) : Set α :=
  sorry

theorem mem_Ioi {a x : α} : x ∈ Ioi a ↔ a < x :=
  sorry

theorem Ioi_def (a : α) : {x | a < x} = Ioi a :=
  sorry

def Ici [Preorder α] (a : α) : Set α :=
  sorry

theorem mem_Ici {a x : α} : x ∈ Ici a ↔ a ≤ x :=
  sorry

theorem Ici_def (a : α) : {x | a ≤ x} = Ici a :=
  sorry

def Iio [Preorder α] (b : α) : Set α :=
  sorry

theorem mem_Iio {b x : α} : x ∈ Iio b ↔ x < b :=
  sorry

theorem Iio_def (a : α) : {x | x < a} = Iio a :=
  sorry

def Iic [Preorder α] (b : α) : Set α :=
  sorry

theorem mem_Iic {b x : α} : x ∈ Iic b ↔ x ≤ b :=
  sorry

theorem Iic_def (b : α) : {x | x ≤ b} = Iic b :=
  sorry

def Ioo [Preorder α] (a b : α) : Set α :=
  sorry

theorem mem_Ioo {a b x : α} : x ∈ Ioo a b ↔ a < x ∧ x < b :=
  sorry

theorem Ioo_def (a b : α) : {x | a < x ∧ x < b} = Ioo a b :=
  sorry

def Ico [Preorder α] (a b : α) : Set α :=
  sorry

theorem mem_Ico {a b x : α} : x ∈ Ico a b ↔ a ≤ x ∧ x < b :=
  sorry

theorem Ico_def (a b : α) : {x | a ≤ x ∧ x < b} = Ico a b :=
  sorry

def Ioc [Preorder α] (a b : α) : Set α :=
  sorry

theorem mem_Ioc {a b x : α} : x ∈ Ioc a b ↔ a < x ∧ x ≤ b :=
  sorry

theorem Ioc_def (a b : α) : {x | a < x ∧ x ≤ b} = Ioc a b :=
  sorry

-- the closed interval `[a, b]`: the diamond isomorphism (`Order/ModularLattice`) is between two
-- of these
def Icc [Preorder α] (a b : α) : Set α :=
  sorry

theorem mem_Icc {a b x : α} : x ∈ Icc a b ↔ a ≤ x ∧ x ≤ b :=
  sorry

theorem Icc_def (a b : α) : {x | a ≤ x ∧ x ≤ b} = Icc a b :=
  sorry

/-! ### Order-connected sets -/

-- `s` contains `[x, y]` whenever it contains `x` and `y` (a convex set, for an order)
class OrdConnected (s : Set α) : Prop where
  out' ⦃x : α⦄ (hx : x ∈ s) ⦃y : α⦄ (hy : y ∈ s) : Icc x y ⊆ s

end Set

end My
