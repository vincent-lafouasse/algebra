import Algebra.Group.Commute
import Base.Data.Int

/-! # Powers

Mathlib: `Mathlib/Algebra/Group/Defs.lean` (`npowRec`, `zpowRec`, `pow_succ`, …),
`Mathlib/Algebra/Group/Basic.lean`, `Mathlib/Algebra/Group/Commute/Defs.lean`.

`g ^ n` for `n : Nat` by recursion, `g ^ n * g` at each step (Mathlib's `npowRec`, which
makes `pow_succ` true by `rfl`). Then `g ^ k` for `k : Int` by cases (`zpowRec`):
`Int.ofNat n` (k ≥ 0) and `Int.negSucc n` (k = -(n+1)).

In Mathlib the power is a field of `Monoid` with `npowRec` as its default; here it is just
this definition, for any monoid. The `Nat` laws are monoid lemmas, except `pow_sub` and
`inv_pow`; the `Int` powers need `⁻¹`, so they are group lemmas. -/

universe u

namespace My

section Monoid

variable {M : Type u} [Monoid M]

/-! ### Natural powers -/

def npowRec : Nat → M → M :=
  sorry

instance : Pow M Nat :=
  sorry

-- the two defining equations (`rfl`)
theorem pow_zero (g : M) : g ^ (0 : Nat) = 1 :=
  sorry

theorem pow_succ (g : M) (n : Nat) : g ^ (n + 1) = g ^ n * g :=
  sorry

theorem pow_one (g : M) : g ^ (1 : Nat) = g :=
  sorry

theorem one_pow (n : Nat) : (1 : M) ^ n = 1 :=
  sorry

theorem pow_add (g : M) (m n : Nat) : g ^ (m + n) = g ^ m * g ^ n :=
  sorry

theorem pow_succ' (g : M) (n : Nat) : g ^ (n + 1) = g * g ^ n :=
  sorry

theorem pow_two (g : M) : g ^ 2 = g * g :=
  sorry

theorem pow_three' (g : M) : g ^ 3 = g * g * g :=
  sorry

theorem pow_three (g : M) : g ^ 3 = g * (g * g) :=
  sorry

theorem pow_mul (g : M) (m n : Nat) : g ^ (m * n) = (g ^ m) ^ n :=
  sorry

theorem pow_mul' (g : M) (m n : Nat) : g ^ (m * n) = (g ^ n) ^ m :=
  sorry

-- powers of the same element commute
theorem pow_mul_comm (g : M) (m n : Nat) : g ^ m * g ^ n = g ^ n * g ^ m :=
  sorry

-- the case `n = 1` of the above, on one side
theorem pow_mul_comm' (g : M) (n : Nat) : g ^ n * g = g * g ^ n :=
  sorry

-- (ab)ⁿa = a(ba)ⁿ: slide the extra `a` through, no commutativity needed
theorem mul_pow_mul (a b : M) (n : Nat) : (a * b) ^ n * a = a * (b * a) ^ n :=
  sorry

theorem pow_right_comm (g : M) (m n : Nat) : (g ^ m) ^ n = (g ^ n) ^ m :=
  sorry

/-! ### Commuting with powers -/

namespace Commute

variable {a b : M}

theorem pow_left (h : Commute a b) (n : Nat) : Commute (a ^ n) b :=
  sorry

theorem pow_right (h : Commute a b) (n : Nat) : Commute a (b ^ n) :=
  sorry

theorem pow_pow (h : Commute a b) (m n : Nat) : Commute (a ^ m) (b ^ n) :=
  sorry

theorem self_pow (g : M) (n : Nat) : Commute g (g ^ n) :=
  sorry

theorem pow_self (g : M) (n : Nat) : Commute (g ^ n) g :=
  sorry

theorem pow_pow_self (g : M) (m n : Nat) : Commute (g ^ m) (g ^ n) :=
  sorry

-- (ab)^n = a^n b^n needs a and b to commute: false in general (try n = 2)
protected theorem mul_pow (h : Commute a b) (n : Nat) : (a * b) ^ n = a ^ n * b ^ n :=
  sorry

end Commute

theorem mul_pow {M : Type u} [CommMonoid M] (a b : M) (n : Nat) : (a * b) ^ n = a ^ n * b ^ n :=
  sorry

end Monoid

section Group

variable {G : Type u} [Group G]

/-! ### Natural powers in a group -/

-- `m - n` is truncated subtraction on `Nat`, hence `h`
theorem pow_sub (g : G) {m n : Nat} (h : n ≤ m) : g ^ (m - n) = g ^ m * (g ^ n)⁻¹ :=
  sorry

theorem inv_pow (g : G) (n : Nat) : g⁻¹ ^ n = (g ^ n)⁻¹ :=
  sorry

/-! ### Integer powers -/

-- k ≥ 0: g ^ n; k = -(n+1): (g ^ (n+1))⁻¹
def zpowRec : Int → G → G :=
  sorry

instance : Pow G Int :=
  sorry

-- the defining equations (`rfl`)
theorem zpow_natCast (g : G) (n : Nat) : g ^ (n : Int) = g ^ n :=
  sorry

theorem zpow_negSucc (g : G) (n : Nat) : g ^ (Int.negSucc n) = (g ^ (n + 1))⁻¹ :=
  sorry

theorem zpow_zero (g : G) : g ^ (0 : Int) = 1 :=
  sorry

theorem zpow_one (g : G) : g ^ (1 : Int) = g :=
  sorry

theorem zpow_two (g : G) : g ^ (2 : Int) = g * g :=
  sorry

theorem one_zpow (k : Int) : (1 : G) ^ k = 1 :=
  sorry

-- split on k; `-(ofNat (n+1)) = negSucc n` is the Int fact you need
theorem zpow_neg (g : G) (k : Int) : g ^ (-k) = (g ^ k)⁻¹ :=
  sorry

theorem zpow_neg_one (g : G) : g ^ (-1 : Int) = g⁻¹ :=
  sorry

theorem inv_zpow (g : G) (k : Int) : g⁻¹ ^ k = (g ^ k)⁻¹ :=
  sorry

-- stepping stones for `zpow_add`: one more / one less
theorem zpow_add_one (g : G) (k : Int) : g ^ (k + 1) = g ^ k * g :=
  sorry

theorem zpow_sub_one (g : G) (k : Int) : g ^ (k - 1) = g ^ k * g⁻¹ :=
  sorry

-- the hard one: induction on `l` (`Int.induction_on`, up and down from `0`), moving one factor
-- at a time with the two lemmas above
theorem zpow_add (g : G) (k l : Int) : g ^ (k + l) = g ^ k * g ^ l :=
  sorry

-- `k - l` is `k + -l` (`Int.sub_eq_add_neg`), then the two laws above
theorem zpow_sub (g : G) (k l : Int) : g ^ (k - l) = g ^ k * (g ^ l)⁻¹ :=
  sorry

theorem zpow_mul (g : G) (k l : Int) : g ^ (k * l) = (g ^ k) ^ l :=
  sorry

/-! ### More integer-power laws: the `Nat` ones, again over `Int` -/

theorem zpow_mul' (g : G) (k l : Int) : g ^ (k * l) = (g ^ l) ^ k :=
  sorry

theorem zpow_comm (g : G) (k l : Int) : (g ^ k) ^ l = (g ^ l) ^ k :=
  sorry

theorem zpow_one_add (g : G) (k : Int) : g ^ (1 + k) = g * g ^ k :=
  sorry

theorem mul_self_zpow (g : G) (k : Int) : g * g ^ k = g ^ (k + 1) :=
  sorry

theorem mul_zpow_self (g : G) (k : Int) : g ^ k * g = g ^ (k + 1) :=
  sorry

-- powers of the same element commute
theorem zpow_mul_comm (g : G) (k l : Int) : g ^ k * g ^ l = g ^ l * g ^ k :=
  sorry

theorem mul_zpow_mul (a b : G) (k : Int) : (a * b) ^ k * a = a * (b * a) ^ k :=
  sorry

namespace Commute

variable {a b : G}

theorem zpow_right (h : Commute a b) (k : Int) : Commute a (b ^ k) :=
  sorry

theorem zpow_left (h : Commute a b) (k : Int) : Commute (a ^ k) b :=
  sorry

theorem zpow_zpow (h : Commute a b) (k l : Int) : Commute (a ^ k) (b ^ l) :=
  sorry

protected theorem mul_zpow (h : Commute a b) (k : Int) : (a * b) ^ k = a ^ k * b ^ k :=
  sorry

end Commute

theorem mul_zpow {G : Type u} [CommGroup G] (a b : G) (k : Int) : (a * b) ^ k = a ^ k * b ^ k :=
  sorry

end Group

end My
