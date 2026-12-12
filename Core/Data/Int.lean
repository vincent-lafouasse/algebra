import Core.Data.Int.Notation
import Core.Data.Nat.Notation

/-! # Integers

Mathlib: `Mathlib/Data/Int/Init.lean` (`Int.induction_on`).

`Int` is core's: two constructors, `Int.ofNat n` (that is `n`) and `Int.negSucc n` (that is
`-(n + 1)`). -/

namespace My

namespace Int

/-- Induction on the integers, going up from `0` through `↑i + 1` and down through
`-↑i - 1`. -/
theorem induction_on {motive : ℤ → Prop} (i : ℤ) (zero : motive 0)
    (succ : ∀ i : ℕ, motive ↑i → motive (↑i + 1))
    (pred : ∀ i : ℕ, motive (-↑i) → motive (-↑i - 1)) : motive i := by
  cases i with
  | ofNat n =>
    induction n with
    | zero => exact zero
    | succ n ih => exact succ n ih
  | negSucc n =>
    induction n with
    | zero => exact pred 0 zero
    | succ n ih => exact pred n.succ ih

-- one step up from a negative number (not in Mathlib; `Int.negSucc_sub_one` read backwards)
theorem negSucc_succ_add_one (n : ℕ) : Int.negSucc (n + 1) + 1 = Int.negSucc n := by
  rw [← Int.negSucc_sub_one]
  rw [Int.sub_add_cancel]

-- one step up from `-1` (not in Mathlib)
theorem negSucc_zero_add_one : Int.negSucc 0 + 1 = 0 := by
  rw [Int.negSucc_eq]
  rw [Int.neg_add]
  rw [Int.neg_add_cancel_right]
  rw [Int.neg_ofNat_zero]

end Int

end My
