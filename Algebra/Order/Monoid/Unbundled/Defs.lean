import Core.Data.Nat.Basic
import Core.Logic.Function
import Core.Data.Int.Notation
import Core.Order.Defs.PartialOrder
import Algebra.Group.Monoid

/-! # Monotonicity of multiplication and addition, unbundled

Mathlib: `Mathlib/Algebra/Order/Monoid/Unbundled/Defs.lean`,
`Mathlib/Algebra/Order/Monoid/Unbundled/Basic.lean`.

Classes over a bare `Mul` (or `Add`) and `LE` (or `LT`): left and right monotonicity (`…Mono`),
strict monotonicity (`…StrictMono`), and their converses (`…ReflectLE`, `…ReflectLT`). The
`Mono` and `ReflectLT` forms are `CovariantClass`/`ContravariantClass` instances; the
`ReflectLE` forms are classes of their own.

The additive copies are written out by hand until `to_additive`. -/

universe u v

namespace My

open My.Function

section Variance

variable (M : Type u) (N : Type v) (μ : M → N → N) (r : N → N → Prop)

def Covariant (M : Type u) (N : Type v) (μ : M → N → N) (r : N → N → Prop) : Prop :=
  ∀ m n₁ n₂, r n₁ n₂ → r (μ m n₁) (μ m n₂)

theorem covariant_def : Covariant M N μ r ↔ ∀ (m) {n₁ n₂}, r n₁ n₂ → r (μ m n₁) (μ m n₂) :=
  Eq.to_iff rfl

def Contravariant (M : Type u) (N : Type v) (μ : M → N → N) (r : N → N → Prop) : Prop :=
  ∀ m n₁ n₂, r (μ m n₁) (μ m n₂) → r n₁ n₂

theorem contravariant_def : Contravariant M N μ r ↔ ∀ (m) {n₁ n₂}, r (μ m n₁) (μ m n₂) → r n₁ n₂ :=
  Eq.to_iff rfl

class CovariantClass : Prop where
  protected elim : Covariant M N μ r

class ContravariantClass : Prop where
  protected elim : Contravariant M N μ r

end Variance

section Classes

variable (M : Type u)

abbrev MulLeftMono [Mul M] [LE M] : Prop :=
  CovariantClass M M (· * ·) (· ≤ ·)

abbrev MulRightMono [Mul M] [LE M] : Prop :=
  CovariantClass M M (swap (· * ·)) (· ≤ ·)

abbrev AddLeftMono [Add M] [LE M] : Prop :=
  CovariantClass M M (· + ·) (· ≤ ·)

abbrev AddRightMono [Add M] [LE M] : Prop :=
  CovariantClass M M (swap (· + ·)) (· ≤ ·)

abbrev MulLeftStrictMono [Mul M] [LT M] : Prop :=
  CovariantClass M M (· * ·) (· < ·)

abbrev MulRightStrictMono [Mul M] [LT M] : Prop :=
  CovariantClass M M (swap (· * ·)) (· < ·)

abbrev AddLeftStrictMono [Add M] [LT M] : Prop :=
  CovariantClass M M (· + ·) (· < ·)

abbrev AddRightStrictMono [Add M] [LT M] : Prop :=
  CovariantClass M M (swap (· + ·)) (· < ·)

abbrev MulLeftReflectLT [Mul M] [LT M] : Prop :=
  ContravariantClass M M (· * ·) (· < ·)

abbrev MulRightReflectLT [Mul M] [LT M] : Prop :=
  ContravariantClass M M (swap (· * ·)) (· < ·)

abbrev AddLeftReflectLT [Add M] [LT M] : Prop :=
  ContravariantClass M M (· + ·) (· < ·)

abbrev AddRightReflectLT [Add M] [LT M] : Prop :=
  ContravariantClass M M (swap (· + ·)) (· < ·)

class MulLeftReflectLE [Mul M] [LE M] : Prop where
  protected le_of_mul_le_mul_left' {a b₁ b₂ : M} : a * b₁ ≤ a * b₂ → b₁ ≤ b₂

class MulRightReflectLE [Mul M] [LE M] : Prop where
  protected le_of_mul_le_mul_right' {b a₁ a₂ : M} : a₁ * b ≤ a₂ * b → a₁ ≤ a₂

class AddLeftReflectLE [Add M] [LE M] : Prop where
  protected le_of_add_le_add_left {a b₁ b₂ : M} : a + b₁ ≤ a + b₂ → b₁ ≤ b₂

class AddRightReflectLE [Add M] [LE M] : Prop where
  protected le_of_add_le_add_right {b a₁ a₂ : M} : a₁ + b ≤ a₂ + b → a₁ ≤ a₂

end Classes

section Lemmas

variable {α : Type u} {a b c : α}

section Mul

variable [Mul α] [LE α]

theorem mul_le_mul_right [MulLeftMono α] (bc : b ≤ c) (a : α) : a * b ≤ a * c :=
  sorry

theorem mul_le_mul_left [MulRightMono α] (bc : b ≤ c) (a : α) : b * a ≤ c * a :=
  sorry

theorem le_of_mul_le_mul_left' [MulLeftReflectLE α] (bc : a * b ≤ a * c) : b ≤ c :=
  sorry

theorem le_of_mul_le_mul_right' [MulRightReflectLE α] (bc : b * a ≤ c * a) : b ≤ c :=
  sorry

theorem mul_le_mul_iff_left [MulLeftMono α] [MulLeftReflectLE α] (a : α) {b c : α} :
    a * b ≤ a * c ↔ b ≤ c :=
  sorry

theorem mul_le_mul_iff_right [MulRightMono α] [MulRightReflectLE α] (a : α) :
    b * a ≤ c * a ↔ b ≤ c :=
  sorry

end Mul

section Add

variable [Add α] [LE α]

theorem add_le_add_right [AddLeftMono α] (bc : b ≤ c) (a : α) : a + b ≤ a + c :=
  sorry

theorem add_le_add_left [AddRightMono α] (bc : b ≤ c) (a : α) : b + a ≤ c + a :=
  sorry

theorem le_of_add_le_add_left [AddLeftReflectLE α] (bc : a + b ≤ a + c) : b ≤ c :=
  sorry

theorem le_of_add_le_add_right [AddRightReflectLE α] (bc : b + a ≤ c + a) : b ≤ c :=
  sorry

theorem add_le_add_iff_left [AddLeftMono α] [AddLeftReflectLE α] (a : α) {b c : α} :
    a + b ≤ a + c ↔ b ≤ c :=
  sorry

theorem add_le_add_iff_right [AddRightMono α] [AddRightReflectLE α] (a : α) :
    b + a ≤ c + a ↔ b ≤ c :=
  sorry

end Add

/-! ### Mathlib: `Algebra/Order/Monoid/Unbundled/Basic.lean` -/

section LT

variable [Mul α] [LT α]

theorem mul_lt_mul_iff_left [MulLeftStrictMono α] [MulLeftReflectLT α] (a : α) {b c : α} :
    a * b < a * c ↔ b < c :=
  sorry

theorem mul_lt_mul_iff_right [MulRightStrictMono α] [MulRightReflectLT α] (a : α) {b c : α} :
    b * a < c * a ↔ b < c :=
  sorry

end LT

section MulPreorder

variable [Mul α] [Preorder α] {d e f : α}

theorem mul_le_mul' [MulLeftMono α] [MulRightMono α] (h₁ : a ≤ b) (h₂ : c ≤ d) :
    a * c ≤ b * d :=
  sorry

theorem mul_le_mul_three [MulLeftMono α] [MulRightMono α] (h₁ : a ≤ d) (h₂ : b ≤ e)
    (h₃ : c ≤ f) : a * b * c ≤ d * e * f :=
  sorry

end MulPreorder

section OneLE

variable [MulOneClass α] [LE α]

theorem le_mul_of_one_le_right' [MulLeftMono α] (h : 1 ≤ b) : a ≤ a * b :=
  sorry

theorem mul_le_of_le_one_right' [MulLeftMono α] (h : b ≤ 1) : a * b ≤ a :=
  sorry

theorem le_mul_of_one_le_left' [MulRightMono α] (h : 1 ≤ b) : a ≤ b * a :=
  sorry

theorem mul_le_of_le_one_left' [MulRightMono α] (h : b ≤ 1) : b * a ≤ a :=
  sorry

theorem one_le_of_le_mul_right [MulLeftReflectLE α] (h : a ≤ a * b) : 1 ≤ b :=
  sorry

theorem le_one_of_mul_le_right [MulLeftReflectLE α] (h : a * b ≤ a) : b ≤ 1 :=
  sorry

theorem le_mul_iff_one_le_right' [MulLeftMono α] [MulLeftReflectLE α] (a : α) {b : α} :
    a ≤ a * b ↔ 1 ≤ b :=
  sorry

theorem le_mul_iff_one_le_left' [MulRightMono α] [MulRightReflectLE α] (a : α) {b : α} :
    a ≤ b * a ↔ 1 ≤ b :=
  sorry

theorem mul_le_iff_le_one_right' [MulLeftMono α] [MulLeftReflectLE α] (a : α) {b : α} :
    a * b ≤ a ↔ b ≤ 1 :=
  sorry

theorem mul_le_iff_le_one_left' [MulRightMono α] [MulRightReflectLE α] : a * b ≤ b ↔ a ≤ 1 :=
  sorry

end OneLE

section OnePreorder

variable [MulOneClass α] [Preorder α]

theorem Left.one_le_mul [MulLeftMono α] (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ a * b :=
  sorry

theorem mul_le_of_le_of_le_one [MulLeftMono α] (hbc : b ≤ c) (ha : a ≤ 1) : b * a ≤ c :=
  sorry

theorem le_mul_of_le_of_one_le [MulLeftMono α] (hbc : b ≤ c) (ha : 1 ≤ a) : b ≤ c * a :=
  sorry

theorem mul_le_of_le_one_of_le [MulRightMono α] (ha : a ≤ 1) (hbc : b ≤ c) : a * b ≤ c :=
  sorry

theorem le_mul_of_one_le_of_le [MulRightMono α] (ha : 1 ≤ a) (hbc : b ≤ c) : b ≤ a * c :=
  sorry

end OnePreorder

end Lemmas

/-! ### ℕ and ℤ

Mathlib gets most of these from `IsOrderedCancelAddMonoid ℕ` and `IsOrderedAddMonoid ℤ`; here
they are direct (not in Mathlib in this form, except `Nat.instMulLeftMono` and
`Int.instAddLeftMono`). -/

instance Nat.instMulLeftMono : MulLeftMono ℕ :=
  sorry

instance Nat.instAddLeftMono : AddLeftMono ℕ :=
  sorry

instance Nat.instAddRightMono : AddRightMono ℕ :=
  sorry

instance Nat.instAddLeftReflectLE : AddLeftReflectLE ℕ :=
  sorry

instance Nat.instAddRightReflectLE : AddRightReflectLE ℕ :=
  sorry

instance Int.instAddLeftMono : AddLeftMono ℤ :=
  sorry

instance Int.instAddRightMono : AddRightMono ℤ :=
  sorry

instance Int.instAddLeftReflectLE : AddLeftReflectLE ℤ :=
  sorry

instance Int.instAddRightReflectLE : AddRightReflectLE ℤ :=
  sorry

end My
