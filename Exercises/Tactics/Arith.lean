import Core.Data.Nat.Notation

/-! # Arithmetic on `Nat`: computation, `omega`, induction -/

namespace Exercises.Arith

/-! ## Closed computations and decision procedures -/

theorem two_add_two : 2 + 2 = 4 :=
  sorry

theorem no_square_two : ∀ n, n < 10 → n * n ≠ 2 :=
  sorry

theorem omega_warmup (a b : ℕ) (h : a + 3 ≤ b) : a < b ∧ b ≠ 0 :=
  sorry

theorem succ_ne_zero' (n : ℕ) : n + 1 ≠ 0 :=
  sorry

theorem succ_inj' {m n : ℕ} (h : m + 1 = n + 1) : m = n :=
  sorry

/-! ## Induction -/

def double : ℕ → ℕ
  | 0 => 0
  | n + 1 => double n + 2

theorem double_eq (n : ℕ) : double n = 2 * n :=
  sorry

def sumTo : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumTo n + (n + 1)

-- Gauss
theorem gauss (n : ℕ) : 2 * sumTo n = n * (n + 1) :=
  sorry

-- tail-recursive version with an accumulator
def sumAcc : ℕ → ℕ → ℕ
  | 0, acc => acc
  | n + 1, acc => sumAcc n (acc + (n + 1))

theorem sumAcc_eq (n acc : ℕ) : sumAcc n acc = acc + sumTo n :=
  sorry

def fib : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

theorem fib_le_pow (n : ℕ) : fib n ≤ 2 ^ n :=
  sorry

/-! ## Definitions with an `∃` -/

def Even (n : ℕ) : Prop :=
  ∃ k, n = 2 * k

theorem even_add {a b : ℕ} (ha : Even a) (hb : Even b) : Even (a + b) :=
  sorry

theorem not_even_one : ¬Even 1 :=
  sorry

theorem even_or_even_succ (n : ℕ) : Even n ∨ Even (n + 1) :=
  sorry

end Exercises.Arith
