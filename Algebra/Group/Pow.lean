import Algebra.Group.Commute
import Core.Data.Int

set_option pp.numericTypes true

/-! # Powers

Mathlib has no such file: the lemmas are spread over `Algebra/Group/Monoid.lean`,
`Algebra/Group/DivInvMonoid.lean`, `Algebra/Group/Basic.lean`, `Algebra/Group/Commute/Defs.lean`
and `Algebra/Group/Commute/Basic.lean`. Each declaration's comment names its file. The file is
split along those lines once `DivInvMonoid` exists (after `to_additive`).

`g ^ n` for `n : Nat` (Mathlib's `npowRec`), then `g ^ k` for `k : Int` (`zpowRec`).

In Mathlib the power is a field of `Monoid` with `npowRec` as its default; here it is just
this definition, for any monoid. The `Nat` laws are monoid lemmas, except `pow_sub` and
`inv_pow`; the `Int` powers need `⁻¹`, so they are group lemmas. -/

universe u

namespace My

section Monoid

variable {M : Type u} [Monoid M]

/-! ### Natural powers -/

-- Core already defines `npowRec` (`Init/Data/Zero.lean`) with the same equations; Mathlib uses
-- that one as the default `Monoid.npow`. This copy shadows it inside `My`. When `npow` becomes a
-- field of `Monoid`, it may give way to core's.
def npowRec : ℕ → M → M
  | Nat.zero, _ => 1
  | Nat.succ n, g => npowRec n g * g

instance : Pow M ℕ :=
  Pow.mk λ g n => npowRec n g

-- the two defining equations
-- Mathlib: `Algebra/Group/Monoid.lean`
theorem pow_zero (g : M) : g ^ (0 : ℕ) = 1 :=
  rfl

-- Mathlib: `Algebra/Group/Monoid.lean`
theorem pow_one (g : M) : g ^ (1 : ℕ) = g := by
  show 1 * g = g
  rw [one_mul]

-- Mathlib: `Algebra/Group/Monoid.lean`
theorem pow_succ (g : M) (n : ℕ) : g ^ (n + 1) = g ^ n * g :=
  rfl

/-! ### Commuting with powers -/

namespace Commute

variable {a b : M}

-- Mathlib: `Algebra/Group/Commute/Defs.lean`
theorem pow_left (h : Commute a b) (n : ℕ) : Commute (a ^ n) b := by
  induction n with
  | zero => exact Commute.one_left b
  | succ n ih => exact Commute.mul_left ih h

-- Mathlib: `Algebra/Group/Commute/Defs.lean`
theorem pow_right (h : Commute a b) (n : ℕ) : Commute a (b ^ n) :=
  Commute.symm <| pow_left h.symm n

-- Mathlib: `Algebra/Group/Commute/Defs.lean`
theorem pow_pow (h : Commute a b) (m n : ℕ) : Commute (a ^ m) (b ^ n) :=
  pow_right (pow_left h m) n

-- Mathlib: `Algebra/Group/Commute/Defs.lean`
theorem self_pow (g : M) (n : ℕ) : Commute g (g ^ n) :=
  pow_right (Commute.refl g) n

-- Mathlib: `Algebra/Group/Commute/Defs.lean`
theorem pow_self (g : M) (n : ℕ) : Commute (g ^ n) g :=
  Commute.symm <| self_pow g n

-- Mathlib: `Algebra/Group/Commute/Defs.lean`
theorem pow_pow_self (g : M) (m n : ℕ) : Commute (g ^ m) (g ^ n) :=
  pow_pow (Commute.refl g) m n

-- (ab)^n = a^n b^n needs a and b to commute: false in general
-- Mathlib: `Algebra/Group/Commute/Defs.lean`
protected theorem mul_pow (h : Commute a b) (n : ℕ) : (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, pow_zero, one_mul]
  | succ n ih =>
    calc
      (a * b) ^ (n + 1)
      _ = (a * b) ^ n * (a * b) := pow_succ (a * b) n
      _ = a ^ n * b ^ n * (a * b) := by rw [ih]
      _ = (a ^ n * a) * (b ^ n * b) := Commute.mul_mul_mul_comm (pow_right h n).symm (a ^ n) b
      _ = a ^ (n + 1) * b ^ (n + 1) := by rw [← pow_succ, ← pow_succ]

end Commute

-- Mathlib: `Algebra/Group/Monoid.lean`
theorem one_pow (n : ℕ) : (1 : M) ^ n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ih, one_mul]

-- Mathlib: `Algebra/Group/Monoid.lean`
theorem pow_add (g : M) (m n : ℕ) : g ^ (m + n) = g ^ m * g ^ n := by
  induction n with
  | zero =>
    show g ^ m = g ^ m * 1; rw [mul_one]
  | succ n ih =>
    show g ^ (m + n) * g = g ^ m * g ^ (n + 1)
    calc
      g ^ (m + n) * g
      _ = g ^ m * g ^ n * g := by rw [ih]
      _ = g ^ m * (g ^ n * g) := by rw [mul_assoc]
      _ = g ^ m * g ^ (n + 1) := by rw [pow_succ]

-- Mathlib: `Algebra/Group/Monoid.lean`
theorem pow_succ' (g : M) (n : ℕ) : g ^ (n + 1) = g * g ^ n :=
  calc
    g ^ (n + 1)
    _ = g ^ n * g := by rw [pow_succ]
    _ = g * g ^ n := by rw [Commute.eq <| Commute.pow_self g n]

-- Mathlib: `Algebra/Group/Monoid.lean`
theorem pow_two (g : M) : g ^ 2 = g * g :=
  calc
    g ^ 2
    _ = g ^ 1 * g := pow_succ g 1
    _ = g * g := by rw [pow_one]

-- Mathlib: `Algebra/Group/Monoid.lean`
theorem pow_three' (g : M) : g ^ 3 = g * g * g :=
  calc
    g ^ 3
    _ = g ^ 2 * g := pow_succ g 2
    _ = g * g * g := by rw [pow_two]

-- Mathlib: `Algebra/Group/Monoid.lean`
theorem pow_three (g : M) : g ^ 3 = g * (g * g) := by
  rw [pow_three']
  exact mul_assoc g g g

-- Mathlib: `Algebra/Group/Monoid.lean`
theorem pow_mul (g : M) (m n : ℕ) : g ^ (m * n) = (g ^ m) ^ n := by
  induction n with
  | zero => exact pow_zero (g ^ m)
  | succ n ih =>
    calc
      g ^ (m * (n + 1))
      _ = g ^ (m * n + m) := by rw [Nat.mul_add_one]
      _ = g ^ (m * n) * g ^ m := by rw [pow_add]
      _ = (g ^ m) ^ n * g ^ m := by rw [ih]
      _ = (g ^ m) ^ (n + 1) := by rw [pow_succ]

-- Mathlib: `Algebra/Group/Monoid.lean`
theorem pow_mul' (g : M) (m n : ℕ) : g ^ (m * n) = (g ^ n) ^ m := by
  rw [Nat.mul_comm]
  exact pow_mul g n m

-- (ab)ⁿa = a(ba)ⁿ: no commutativity needed
-- Mathlib: `Algebra/Group/Monoid.lean`
theorem mul_pow_mul (a b : M) (n : ℕ) : (a * b) ^ n * a = a * (b * a) ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, one_mul, mul_one]
  | succ n ih =>
    calc
      (a * b) ^ (n + 1) * a
      _ = (a * b) * (a * b) ^ n * a := by rw [@pow_succ']
      _ = (a * b) * ((a * b) ^ n * a) := by ac_rfl
      _ = (a * b) * (a * (b * a) ^ n) := by rw [ih]
      _ = a * ((b * a) * (b * a) ^ n) := by ac_rfl
      _ = a * (b * a) ^ (n + 1) := by rw [@pow_succ']

-- Mathlib: `Algebra/Group/Monoid.lean`
theorem pow_right_comm (g : M) (m n : ℕ) : (g ^ m) ^ n = (g ^ n) ^ m :=
  Eq.trans (pow_mul g m n).symm (pow_mul' g m n)

-- monoid versions of `pow_sub`: no inverse, so the subtraction stays on the exponent side
-- Mathlib: `Algebra/Group/Basic.lean`
theorem pow_mul_pow_sub (g : M) {m n : ℕ} (h : m ≤ n) : g ^ m * g ^ (n - m) = g ^ n := by
  rw [← @pow_add]
  rw [Nat.add_sub_cancel' h]

-- Mathlib: `Algebra/Group/Basic.lean`
theorem pow_sub_mul_pow (g : M) {m n : ℕ} (h : m ≤ n) : g ^ (n - m) * g ^ m = g ^ n := by
  rw [← @pow_add]
  rw [Nat.sub_add_cancel h]

-- powers of the same element commute
-- Mathlib: `Algebra/Group/Monoid.lean`
theorem pow_mul_comm (g : M) (m n : ℕ) : g ^ m * g ^ n = g ^ n * g ^ m :=
  Commute.eq <| Commute.pow_pow_self g m n

-- the case `n = 1` of the above, on one side
-- Mathlib: `Algebra/Group/Monoid.lean`
theorem pow_mul_comm' (g : M) (n : ℕ) : g ^ n * g = g * g ^ n :=
  Commute.eq <| Commute.pow_self g n

-- Mathlib: `Algebra/Group/Basic.lean`
theorem mul_pow {M : Type u} [CommMonoid M] (a b : M) (n : ℕ) : (a * b) ^ n = a ^ n * b ^ n :=
  Commute.mul_pow (Commute.all a b) n

-- Mathlib: `Algebra/Group/Basic.lean`
theorem mul_pow_sub_one {n : ℕ} (hn : n ≠ 0) (a : M) : a * a ^ (n - 1) = a ^ n :=
  sorry

-- Mathlib: `Algebra/Group/Basic.lean`
theorem pow_sub_one_mul {n : ℕ} (hn : n ≠ 0) (a : M) : a ^ (n - 1) * a = a ^ n :=
  sorry

-- Mathlib: `Algebra/Group/Basic.lean`
theorem pow_eq_pow_mod {a : M} {n : ℕ} (m : ℕ) (ha : a ^ n = 1) : a ^ m = a ^ (m % n) :=
  sorry

-- Mathlib: `Algebra/Group/Basic.lean`
theorem pow_mul_pow_eq_one {a b : M} : ∀ n : ℕ, a * b = 1 → a ^ n * b ^ n = 1 :=
  sorry

end Monoid

section Group

variable {G : Type u} [Group G]

/-! ### Natural powers in a group -/

-- `m - n` is truncated subtraction on `Nat`, hence `h`
-- Mathlib: `Algebra/Group/Basic.lean`
theorem pow_sub (g : G) {m n : ℕ} (h : n ≤ m) : g ^ (m - n) = g ^ m * (g ^ n)⁻¹ := by
  rw [@eq_mul_inv_iff_mul_eq]
  rw [pow_sub_mul_pow g h]

-- Mathlib: `Algebra/Group/Basic.lean`
theorem inv_pow (g : G) (n : ℕ) : g⁻¹ ^ n = (g ^ n)⁻¹ := by
  have h : g⁻¹ ^ n * g ^ n = 1 :=
    calc
      g⁻¹ ^ n * g ^ n
      _ = (g⁻¹ * g) ^ n := by
        rw [Commute.mul_pow]
        exact Commute.inv_left_self g
      _ = 1 ^ n := by rw [inv_mul_cancel]
      _ = 1 := by rw [one_pow]
  exact eq_inv_iff_mul_eq_one.mpr h

-- Mathlib: `Algebra/Group/Basic.lean`
theorem inv_pow_sub (g : G) {m n : ℕ} (h : n ≤ m) : g⁻¹ ^ (m - n) = (g ^ m)⁻¹ * g ^ n := by
  rw [pow_sub g⁻¹ h]
  rw [inv_pow, inv_pow]
  rw [@inv_inv]

-- Mathlib: `Algebra/Group/Commute/Basic.lean`
theorem pow_inv_comm (g : G) (m n : ℕ) : g⁻¹ ^ m * g ^ n = g ^ n * g⁻¹ ^ m := by
  have h : Commute (g⁻¹ ^ m) (g ^ n) := by
    refine Commute.pow_pow ?_ m n
    exact Commute.inv_left_self g
  rw [Commute.eq h]

/-! ### Integer powers -/

-- Mathlib: `Algebra/Group/DivInvMonoid.lean`
def zpowRec : ℤ → G → G
  | Int.ofNat n, g => g ^ n
  | Int.negSucc n, g => (g ^ (n + 1))⁻¹

instance : Pow G ℤ :=
  Pow.mk λ g i => zpowRec i g

-- the defining equations
-- Mathlib: `Algebra/Group/DivInvMonoid.lean`
theorem zpow_natCast (g : G) (n : ℕ) : g ^ (n : ℤ) = g ^ n :=
  rfl

-- Mathlib: `Algebra/Group/DivInvMonoid.lean`
theorem zpow_negSucc (g : G) (n : ℕ) : g ^ (Int.negSucc n) = (g ^ (n + 1))⁻¹ :=
  rfl

-- Mathlib: `Algebra/Group/DivInvMonoid.lean`
theorem zpow_zero (g : G) : g ^ (0 : ℤ) = 1 :=
  pow_zero g

-- Mathlib: `Algebra/Group/DivInvMonoid.lean`
theorem zpow_one (g : G) : g ^ (1 : ℤ) = g :=
  pow_one g

-- Mathlib: `Algebra/Group/DivInvMonoid.lean`
theorem zpow_two (g : G) : g ^ (2 : ℤ) = g * g :=
  pow_two g

-- Mathlib: `Algebra/Group/Basic.lean`
theorem one_zpow (k : ℤ) : (1 : G) ^ k = 1 := by
  cases k with
  | ofNat n => exact one_pow n
  | negSucc n =>
    rw [zpow_negSucc]
    rw [@one_pow]
    exact inv_one

-- Mathlib: `Algebra/Group/Basic.lean`
theorem zpow_neg (g : G) (k : ℤ) : g ^ (-k) = (g ^ k)⁻¹ :=
  have h : g ^ (-k) * g ^ k = 1 := by
    match k with
    | .ofNat 0 =>
      show g ^ (0 : ℕ) * g ^ (0 : ℕ) = (1 : G)
      rw [pow_zero]
      exact Monoid.one_mul (1 : G)
    | .ofNat (n + 1) =>
      show g ^ (Int.negSucc (n : ℕ)) * g ^ (n + 1 : ℕ) = (1 : G)
      rw [zpow_negSucc]
      show (g ^ (n + 1 : ℕ))⁻¹ * g ^ (n + (1 : ℕ)) = (1 : G)
      exact inv_mul_cancel (g ^ (n + (1 : ℕ)))
    | .negSucc n =>
      show g ^ (n + 1 : ℕ) * g ^ Int.negSucc n = (1 : G)
      rw [zpow_negSucc]
      exact mul_inv_cancel (g ^ (n + (1 : ℕ)))
  by exact eq_inv_iff_mul_eq_one.mpr h

-- Mathlib: `Algebra/Group/DivInvMonoid.lean`
theorem zpow_neg_one (g : G) : g ^ (-1 : ℤ) = g⁻¹ := by
  rw [zpow_neg]
  rw [@zpow_one]

-- Mathlib: `Algebra/Group/Basic.lean`
theorem inv_zpow (g : G) (k : ℤ) : g⁻¹ ^ k = (g ^ k)⁻¹ := by
  match k with
  | .ofNat 0 =>
    show g⁻¹ ^ (0 : ℕ) = (g ^ (0 : ℕ))⁻¹
    exact inv_pow g 0
  | .ofNat (n + 1) =>
    show g⁻¹ ^ (n + 1 : ℕ) = (g ^ (n + 1 : ℕ))⁻¹
    exact inv_pow g (n + (1 : ℕ))
  | .negSucc n =>
    show g⁻¹ ^ Int.negSucc n = (g ^ Int.negSucc n)⁻¹
    rw [zpow_negSucc, zpow_negSucc, inv_inv]
    rw [@inv_pow, inv_inv]

-- Mathlib: `Algebra/Group/Basic.lean`
theorem inv_zpow' (g : G) (k : ℤ) : g⁻¹ ^ k = g ^ (-k) :=
  Eq.trans (inv_zpow g k) (zpow_neg g k).symm

-- Mathlib: `Algebra/Group/Basic.lean`
theorem zpow_add_one (g : G) (k : ℤ) : g ^ (k + 1) = g ^ k * g := by
  match k with
  | .ofNat n =>
    show g ^ (n + 1 : ℕ) = g ^ n * g
    exact pow_succ g n
  | .negSucc 0 =>
    show g ^ (Int.negSucc (0 : ℕ) + (1 : ℤ)) = g ^ (-1 : ℤ) * g
    rw [Int.negSucc_zero_add_one]
    rw [@zpow_neg_one]
    rw [@Group.inv_mul_cancel]
    exact zpow_zero g
  | .negSucc (n + 1) =>
    show g ^ (Int.negSucc n) = g ^ Int.negSucc (n + 1 : ℕ) * g
    rw [zpow_negSucc, zpow_negSucc]
    show (g ^ (n + 1 : ℕ))⁻¹ = (g ^ (n + 1 + 1 : ℕ))⁻¹ * g
    rw [@pow_succ, @pow_succ', pow_add, pow_one]
    rw [@eq_inv_mul_iff_mul_eq, @mul_inv_eq_iff_eq_mul]

-- Mathlib: `Algebra/Group/Basic.lean`
theorem zpow_sub_one (g : G) (k : ℤ) : g ^ (k - 1) = g ^ k * g⁻¹ :=
  calc
    g ^ (k - 1)
    _ = g ^ (k - 1) * g * g⁻¹ := mul_inv_cancel_right (g ^ (k - 1)) g |> Eq.symm
    _ = g ^ (k - 1 + 1) * g⁻¹ := by rw [zpow_add_one]
    _ = g ^ k * g⁻¹ := by rw [Int.sub_add_cancel]

-- Mathlib: `Algebra/Group/Basic.lean`
theorem zpow_add (g : G) (k l : ℤ) : g ^ (k + l) = g ^ k * g ^ l := by
  induction l using Int.induction_on with
  | zero =>
    show g ^ (k + (0 : ℤ)) = g ^ k * g ^ (0 : ℤ)
    rw [Int.add_zero]
    rw [@zpow_zero]
    rw [@left_eq_mul]
  | succ n ih =>
    show g ^ (k + (n + 1 : ℤ)) = g ^ k * g ^ (n + 1 : ℤ)
    rw [← Int.add_assoc k n 1]
    rw [@zpow_add_one, @zpow_add_one]
    rw [ih]
    exact mul_assoc (g ^ k) (g ^ ↑n) g
  | pred n ih =>
    show g ^ (k + (-↑n - (1 : ℤ))) = g ^ k * g ^ (-↑n - (1 : ℤ))
    rw [← Int.add_sub_assoc]
    rw [@zpow_sub_one, @zpow_sub_one]
    rw [ih]
    rw [mul_assoc]

-- Mathlib: `Algebra/Group/Basic.lean`
theorem zpow_sub (g : G) (k l : ℤ) : g ^ (k - l) = g ^ k * (g ^ l)⁻¹ := by
  show g ^ (k + -l) = g ^ k * (g ^ l)⁻¹
  rw [zpow_add]
  rw [@zpow_neg]

-- Mathlib: `Algebra/Group/Basic.lean`
theorem zpow_mul (g : G) (k l : ℤ) : g ^ (k * l) = (g ^ k) ^ l := by
  induction l using Int.induction_on with
  | zero =>
    rw [Int.mul_zero]
    rw [@zpow_zero]
    rw [@zpow_zero]
  | succ n ih =>
    rw [Int.mul_add]
    rw [Int.mul_one]
    rw [zpow_add]
    rw [ih]
    rw [@zpow_add_one]
  | pred n ih =>
    show g ^ (k * (-↑n + -(1 : ℤ))) = (g ^ k) ^ (-↑n + -(1 : ℤ))
    rw [Int.mul_add]
    rw [Int.mul_neg_one]
    rw [@zpow_add, @zpow_add]
    rw [ih]
    rw [@zpow_neg_one]
    rw [← @zpow_neg]

/-! ### More integer-power laws: the `Nat` ones, again over `Int` -/

-- Mathlib: `Algebra/Group/Basic.lean`
theorem zpow_mul' (g : G) (k l : ℤ) : g ^ (k * l) = (g ^ l) ^ k := by
  rw [Int.mul_comm]
  exact zpow_mul g l k

-- Mathlib: `Algebra/Group/Basic.lean`
theorem zpow_comm (g : G) (k l : ℤ) : (g ^ k) ^ l = (g ^ l) ^ k :=
  Eq.trans (zpow_mul g k l).symm (zpow_mul' g k l)

-- Mathlib: `Algebra/Group/Basic.lean`
theorem zpow_one_add (g : G) (k : ℤ) : g ^ (1 + k) = g * g ^ k := by
  rw [zpow_add]
  rw [@zpow_one]

-- Mathlib: `Algebra/Group/Basic.lean`
theorem mul_self_zpow (g : G) (k : ℤ) : g * g ^ k = g ^ (k + 1) := by
  rw [Int.add_comm]
  exact Eq.symm <| zpow_one_add g k

-- Mathlib: `Algebra/Group/Basic.lean`
theorem mul_zpow_self (g : G) (k : ℤ) : g ^ k * g = g ^ (k + 1) := by rw [@zpow_add_one]

-- powers of the same element commute
-- Mathlib: `Algebra/Group/Basic.lean`
theorem zpow_mul_comm (g : G) (k l : ℤ) : g ^ k * g ^ l = g ^ l * g ^ k :=
  calc
    g ^ k * g ^ l
    _ = g ^ (k + l) := Eq.symm (zpow_add g k l)
    _ = g ^ (l + k) := by rw [Int.add_comm]
    _ = g ^ l * g ^ k := zpow_add g l k

-- Mathlib: `Algebra/Group/Basic.lean`
theorem mul_zpow_mul (a b : G) (k : ℤ) : (a * b) ^ k * a = a * (b * a) ^ k :=
  match k with
  | .ofNat n => mul_pow_mul a b n
  | .negSucc n => by
    rw [@zpow_negSucc, @zpow_negSucc]
    let m : ℕ := n + 1
    show ((a * b) ^ m)⁻¹ * a = a * ((b * a) ^ m)⁻¹
    rw [@eq_mul_inv_iff_mul_eq]
    show ((a * b) ^ m)⁻¹ * a * (b * a) ^ m = a
    rw [mul_assoc, inv_mul_eq_iff_eq_mul]
    exact Eq.symm (mul_pow_mul a b m)

namespace Commute

variable {a b : G}

-- Mathlib: `Algebra/Group/Commute/Basic.lean`
theorem zpow_right (h : Commute a b) (k : ℤ) : Commute a (b ^ k) := by
  induction k using Int.induction_on with
  | zero =>
    rw [zpow_zero]
    exact one_right a
  | succ n ih =>
    rw [@zpow_add_one]
    exact mul_right ih h
  | pred n ih =>
    rw [@zpow_sub_one]
    replace h : Commute a b⁻¹ := inv_right h
    exact mul_right ih h

-- Mathlib: `Algebra/Group/Commute/Basic.lean`
theorem zpow_left (h : Commute a b) (k : ℤ) : Commute (a ^ k) b := by
  rw [@Commute.symm_iff]
  exact zpow_right h.symm k

-- Mathlib: `Algebra/Group/Commute/Basic.lean`
theorem zpow_zpow (h : Commute a b) (k l : ℤ) : Commute (a ^ k) (b ^ l) :=
  zpow_right (zpow_left h k) l

-- Mathlib: `Algebra/Group/Commute/Basic.lean`
theorem self_zpow (g : G) (k : ℤ) : Commute g (g ^ k) :=
  zpow_right (Commute.refl g) k

-- Mathlib: `Algebra/Group/Commute/Basic.lean`
theorem zpow_self (g : G) (k : ℤ) : Commute (g ^ k) g :=
  Commute.symm <| self_zpow g k

-- Mathlib: `Algebra/Group/Commute/Basic.lean`
theorem zpow_zpow_self (g : G) (k l : ℤ) : Commute (g ^ k) (g ^ l) :=
  zpow_zpow (Commute.refl g) k l

-- Mathlib: `Algebra/Group/Commute/Defs.lean`
protected theorem mul_zpow (h : Commute a b) (k : ℤ) : (a * b) ^ k = a ^ k * b ^ k := by
  induction k using Int.induction_on with
  | zero =>
    simp only [@zpow_zero]
    exact right_eq_mul.mpr rfl
  | succ n ih =>
    rw [@zpow_add_one]
    rw [ih]
    rw [@zpow_add_one, @zpow_add_one]
    exact Commute.mul_mul_mul_comm (zpow_right h n).symm (a ^ (n : ℤ)) b
  | pred n ih =>
    repeat rw [@zpow_sub_one]
    rw [ih]
    rw [@mul_inv_rev]
    calc
      a ^ (-↑n) * b ^ (-↑n) * (b⁻¹ * a⁻¹)
      _ = a ^ (-↑n) * b ^ (-↑n) * (a⁻¹ * b⁻¹) := by rw [Commute.eq <| inv_inv h]
      _ = a ^ (-↑n) * a⁻¹ * (b ^ (-↑n) * b⁻¹) :=
        Commute.mul_mul_mul_comm (zpow_right (inv_left h) (-↑n)).symm (a ^ (-↑n : ℤ)) b⁻¹

end Commute

-- Mathlib: `Algebra/Group/Basic.lean`
theorem mul_zpow {G : Type u} [CommGroup G] (a b : G) (k : ℤ) : (a * b) ^ k = a ^ k * b ^ k :=
  Commute.mul_zpow (Commute.all a b) k

-- Mathlib: `Algebra/Group/Basic.lean` (Mathlib: `[DivisionMonoid α]` here)
theorem mul_zpow_neg_one (a b : G) : (a * b) ^ (-1 : ℤ) = b ^ (-1 : ℤ) * a ^ (-1 : ℤ) :=
  sorry

-- Mathlib: `Algebra/Group/Basic.lean`
theorem zpow_eq_zpow_emod {x : G} (m : ℤ) {n : ℤ} (h : x ^ n = 1) : x ^ m = x ^ (m % n) :=
  sorry

-- Mathlib: `Algebra/Group/Basic.lean`
theorem zpow_induction_left {g : G} {P : G → Prop} (h_one : P (1 : G))
    (h_mul : ∀ a, P a → P (g * a)) (h_inv : ∀ a, P a → P (g⁻¹ * a)) (n : ℤ) : P (g ^ n) :=
  sorry

-- Mathlib: `Algebra/Group/Basic.lean`
theorem zpow_induction_right {g : G} {P : G → Prop} (h_one : P (1 : G))
    (h_mul : ∀ a, P a → P (a * g)) (h_inv : ∀ a, P a → P (a * g⁻¹)) (n : ℤ) : P (g ^ n) :=
  sorry

end Group

end My
