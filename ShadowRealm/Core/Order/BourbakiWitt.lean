import Core.Order.FixedPoints
import Core.Order.Zorn

/-! # The Bourbaki–Witt theorem

Mathlib: `Mathlib/Order/BourbakiWitt.lean`.

A chain-complete partial order: every nonempty chain has a supremum (`cSup`). On such an order,
an inflationary map (`x ≤ f x`) has a fixed point, without the axiom of choice.

Mathlib makes `NonemptyChain α` a `SetLike` with a `PartialOrder`; here it is a plain
structure with a `carrier`. -/

universe u

namespace My

variable {α : Type u}

structure NonemptyChain (α : Type u) [LE α] where
  carrier : Set α
  Nonempty' : carrier.Nonempty
  isChain' : IsChain (· ≤ ·) carrier

class ChainCompletePartialOrder (α : Type u) extends PartialOrder α where
  cSup : NonemptyChain α → α
  le_cSup (c : NonemptyChain α) (x : α) : x ∈ c.carrier → x ≤ cSup c
  cSup_le (c : NonemptyChain α) (x : α) : (∀ y ∈ c.carrier, y ≤ x) → cSup c ≤ x

namespace ChainCompletePartialOrder

instance [CompleteLattice α] : ChainCompletePartialOrder α :=
  { toPartialOrder := sorry, cSup := sorry, le_cSup := sorry, cSup_le := sorry }

theorem nonempty_fixedPoints_of_inflationary [ChainCompletePartialOrder α] [Nonempty α]
    {f : α → α} (le_map : ∀ x, x ≤ f x) : (Function.fixedPoints f).Nonempty :=
  sorry

end ChainCompletePartialOrder

end My
