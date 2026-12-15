import Algebra.GroupTheory.QuotientGroup.Basic
import Algebra.Group.TypeTags.Basic
import Core.Data.Int.Notation

/-! # Small concrete groups (not in Mathlib as a file)

A few groups to compute with, and the whole quotient stack on one concrete case:

- the trivial group `PUnit` (Mathlib: `PUnit.commGroup`, in `Mathlib/Algebra/Group/PUnit.lean`);
- `Bool` under `xor` (not in Mathlib: there it would be `Multiplicative (ZMod 2)`). Its
  instances are `scoped`: they only exist after `open My.BoolXor`, so `Bool` gets no `*`
  anywhere else;
- `ℤ ⧸ 2ℤ`, inside `Multiplicative ℤ`: two classes, the evens and the odds, and the first
  isomorphism theorem for parity `ℤ → Bool` gives `ℤ ⧸ 2ℤ ≃* Bool`. -/

universe u

namespace My

/-! ### The trivial group -/

instance : Mul PUnit.{u + 1} :=
  sorry

instance : One PUnit.{u + 1} :=
  sorry

instance : Inv PUnit.{u + 1} :=
  sorry

instance PUnit.commGroup : CommGroup PUnit.{u + 1} :=
  sorry

/-! ### `Bool` under `xor` -/

namespace BoolXor

scoped instance : Mul Bool :=
  sorry

scoped instance : One Bool :=
  sorry

scoped instance : Inv Bool :=
  sorry

scoped instance commGroup : CommGroup Bool :=
  sorry

end BoolXor

/-! ### `ℤ ⧸ 2ℤ` -/

namespace Multiplicative

open Multiplicative

/-- `2ℤ`, the even integers, in `Multiplicative ℤ`. -/
def twoZ : Subgroup (Multiplicative ℤ) :=
  sorry

-- (Mathlib: `Int.mem_zmultiples_iff`, for `AddSubgroup.zmultiples`)
theorem mem_twoZ_iff {n : Multiplicative ℤ} : n ∈ twoZ ↔ (2 : ℤ) ∣ toAdd n :=
  sorry

instance : twoZ.Normal :=
  sorry

-- two integers have the same class mod 2 exactly when their difference is even
theorem mk_eq_mk_iff_two_dvd {a b : ℤ} :
    ((ofAdd a : Multiplicative ℤ) : Multiplicative ℤ ⧸ twoZ) = (ofAdd b : Multiplicative ℤ) ↔
      (2 : ℤ) ∣ b - a :=
  sorry

-- exactly two classes: the evens and the odds
theorem eq_zero_or_eq_one (q : Multiplicative ℤ ⧸ twoZ) :
    q = ((ofAdd 0 : Multiplicative ℤ) : Multiplicative ℤ ⧸ twoZ) ∨
      q = ((ofAdd 1 : Multiplicative ℤ) : Multiplicative ℤ ⧸ twoZ) :=
  sorry

open BoolXor

/-- Parity, `ℤ → Bool`, as a hom: `true` for odd integers. -/
def parity : Multiplicative ℤ →* Bool :=
  sorry

theorem ker_parity : parity.ker = twoZ :=
  sorry

theorem parity_surjective : Function.Surjective parity :=
  sorry

/-- `ℤ ⧸ 2ℤ` is the two-element group. -/
noncomputable def quotientTwoZEquivBool : Multiplicative ℤ ⧸ twoZ ≃* Bool :=
  sorry

end Multiplicative

end My
