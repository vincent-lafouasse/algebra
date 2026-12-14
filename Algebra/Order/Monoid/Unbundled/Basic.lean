import Algebra.Order.Monoid.Unbundled.Defs
import Core.Data.Nat.Basic
import Core.Data.Int.Notation
import Algebra.Group.Monoid
import Algebra.Regular.Defs
import Core.Order.Defs.LinearOrder
import Core.Order.Monotone.Defs

/-! # Monotonicity of multiplication, unbundled: lemmas

Mathlib: `Mathlib/Algebra/Order/Monoid/Unbundled/Basic.lean`.

Strict, mixed and one-sided forms of `a * c ≤ b * d`; products against `1`; `min`/`max`;
monotone families under `*`; `MulLECancellable`. Mathlib's `[IsMulCommutative α]` is
`CommMagma` (or `CommMonoid` over `MulOneClass`) here. The additive copies wait for
`to_additive`, except those of the first six lemmas, written out by hand; ℕ and ℤ get their
instances here.

Not here: the `IsBotOneClass` lemmas (`Left.one_lt_mul_of_right`, …) and `cmp_mul_left`,
`cmp_mul_right` (no `cmp`). -/

universe u

namespace My

open My.Function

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

variable {α β : Type u} {a b c d e f : α}

section Mul

variable [Mul α]

section LE

variable [LE α]

theorem mul_le_mul_right [MulLeftMono α] (bc : b ≤ c) (a : α) : a * b ≤ a * c :=
  sorry

theorem le_of_mul_le_mul_left' [MulLeftReflectLE α] (bc : a * b ≤ a * c) : b ≤ c :=
  sorry

theorem mul_le_mul_left [MulRightMono α] (bc : b ≤ c) (a : α) : b * a ≤ c * a :=
  sorry

theorem le_of_mul_le_mul_right' [MulRightReflectLE α] (bc : b * a ≤ c * a) : b ≤ c :=
  sorry

theorem mul_le_mul_iff_left [MulLeftMono α] [MulLeftReflectLE α] (a : α) {b c : α} :
    a * b ≤ a * c ↔ b ≤ c :=
  sorry

theorem mul_le_mul_iff_right [MulRightMono α] [MulRightReflectLE α] (a : α) :
    b * a ≤ c * a ↔ b ≤ c :=
  sorry

end LE

section LT

variable [LT α]

theorem mul_lt_mul_iff_left [MulLeftStrictMono α] [MulLeftReflectLT α] (a : α) :
    a * b < a * c ↔ b < c :=
  sorry

theorem mul_lt_mul_iff_right [MulRightStrictMono α] [MulRightReflectLT α] (a : α) :
    b * a < c * a ↔ b < c :=
  sorry

theorem mul_lt_mul_right [MulLeftStrictMono α] (bc : b < c) (a : α) :
    a * b < a * c :=
  sorry

theorem lt_of_mul_lt_mul_left' [MulLeftReflectLT α] (bc : a * b < a * c) : b < c :=
  sorry

theorem mul_lt_mul_left [i : MulRightStrictMono α] (bc : b < c) (a : α) : b * a < c * a :=
  sorry

theorem lt_of_mul_lt_mul_right' [i : MulRightReflectLT α] (bc : b * a < c * a) : b < c :=
  sorry

end LT

section Preorder

variable [Preorder α]

theorem mul_right_mono [MulLeftMono α] : Monotone (a * ·) :=
  sorry

theorem mul_left_mono [MulRightMono α] : Monotone (· * a) :=
  sorry

theorem mul_right_strictMono [MulLeftStrictMono α] : StrictMono (a * ·) :=
  sorry

theorem mul_left_strictMono [MulRightStrictMono α] : StrictMono (· * a) :=
  sorry

theorem mul_lt_mul_of_lt_of_lt [MulLeftStrictMono α] [MulRightStrictMono α]
    (h₁ : a < b) (h₂ : c < d) : a * c < b * d :=
  sorry

theorem mul_lt_mul_of_le_of_lt [MulLeftStrictMono α] [MulRightMono α]
    (h₁ : a ≤ b) (h₂ : c < d) : a * c < b * d :=
  sorry

theorem mul_lt_mul_of_lt_of_le [MulLeftMono α] [MulRightStrictMono α]
    (h₁ : a < b) (h₂ : c ≤ d) : a * c < b * d :=
  sorry

theorem Left.mul_lt_mul [MulLeftStrictMono α] [MulRightMono α]
    (h₁ : a < b) (h₂ : c < d) : a * c < b * d :=
  sorry

theorem Right.mul_lt_mul [MulLeftMono α] [MulRightStrictMono α]
    (h₁ : a < b) (h₂ : c < d) : a * c < b * d :=
  sorry

theorem mul_le_mul' [MulLeftMono α] [MulRightMono α]
    (h₁ : a ≤ b) (h₂ : c ≤ d) : a * c ≤ b * d :=
  sorry

theorem mul_le_mul_three [MulLeftMono α] [MulRightMono α]
    (h₁ : a ≤ d) (h₂ : b ≤ e) (h₃ : c ≤ f) : a * b * c ≤ d * e * f :=
  sorry

theorem mul_lt_of_mul_lt_left [MulLeftMono α] (h : a * b < c) (hle : d ≤ b) : a * d < c :=
  sorry

theorem mul_le_of_mul_le_left [MulLeftMono α] (h : a * b ≤ c) (hle : d ≤ b) : a * d ≤ c :=
  sorry

theorem mul_lt_of_mul_lt_right [MulRightMono α] (h : a * b < c) (hle : d ≤ a) : d * b < c :=
  sorry

theorem mul_le_of_mul_le_right [MulRightMono α] (h : a * b ≤ c) (hle : d ≤ a) : d * b ≤ c :=
  sorry

theorem lt_mul_of_lt_mul_left [MulLeftMono α] (h : a < b * c) (hle : c ≤ d) : a < b * d :=
  sorry

theorem le_mul_of_le_mul_left [MulLeftMono α] (h : a ≤ b * c) (hle : c ≤ d) : a ≤ b * d :=
  sorry

theorem lt_mul_of_lt_mul_right [MulRightMono α] (h : a < b * c) (hle : b ≤ d) : a < d * c :=
  sorry

theorem le_mul_of_le_mul_right [MulRightMono α] (h : a ≤ b * c) (hle : b ≤ d) : a ≤ d * c :=
  sorry

end Preorder

section PartialOrder

variable [PartialOrder α]

instance [MulLeftReflectLE α] : IsLeftCancelMul α :=
  sorry

instance [MulRightReflectLE α] : IsRightCancelMul α :=
  sorry

theorem mul_le_mul_iff_of_ge [MulLeftStrictMono α]
    [MulRightStrictMono α] {a₁ a₂ b₁ b₂ : α} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    a₂ * b₂ ≤ a₁ * b₁ ↔ a₁ = a₂ ∧ b₁ = b₂ :=
  sorry

theorem mul_eq_mul_iff_eq_and_eq [MulLeftStrictMono α]
    [MulRightStrictMono α] (hac : a ≤ c) (hbd : b ≤ d) :
    a * b = c * d ↔ a = c ∧ b = d :=
  sorry

theorem mul_left_inj_of_comparable [MulRightStrictMono α] (h : b ≤ c ∨ c ≤ b) :
    c * a = b * a ↔ c = b :=
  sorry

theorem mul_right_inj_of_comparable [MulLeftStrictMono α] (h : b ≤ c ∨ c ≤ b) :
    a * c = a * b ↔ c = b :=
  sorry

end PartialOrder

section LinearOrder

variable [LinearOrder α]

theorem trichotomy_of_mul_eq_mul [MulLeftStrictMono α] [MulRightStrictMono α]
    (h : a * b = c * d) : (a = c ∧ b = d) ∨ a < c ∨ b < d :=
  sorry

theorem mul_max [MulLeftMono α] (a b c : α) : a * max b c = max (a * b) (a * c) :=
  sorry

theorem max_mul [MulRightMono α] (a b c : α) : max a b * c = max (a * c) (b * c) :=
  sorry

theorem mul_min [MulLeftMono α] (a b c : α) : a * min b c = min (a * b) (a * c) :=
  sorry

theorem min_mul [MulRightMono α] (a b c : α) : min a b * c = min (a * c) (b * c) :=
  sorry

theorem min_lt_max_of_mul_lt_mul [MulLeftMono α] [MulRightMono α]
    (h : a * b < c * d) : min a b < max c d :=
  sorry

theorem Left.min_le_max_of_mul_le_mul [MulLeftStrictMono α] [MulRightMono α]
    (h : a * b ≤ c * d) : min a b ≤ max c d :=
  sorry

theorem Right.min_le_max_of_mul_le_mul [MulLeftMono α] [MulRightStrictMono α]
    (h : a * b ≤ c * d) : min a b ≤ max c d :=
  sorry

theorem min_le_max_of_mul_le_mul [MulLeftStrictMono α] [MulRightStrictMono α]
    (h : a * b ≤ c * d) : min a b ≤ max c d :=
  sorry

theorem MulLeftStrictMono.toIsLeftCancelMul [MulLeftStrictMono α] : IsLeftCancelMul α :=
  sorry

theorem MulRightStrictMono.toIsRightCancelMul [MulRightStrictMono α] : IsRightCancelMul α :=
  sorry

theorem mulLeftStrictMono_iff_mulLeftMono_and_isLeftCancelMul :
    MulLeftStrictMono α ↔ MulLeftMono α ∧ IsLeftCancelMul α :=
  sorry

theorem mulRightStrictMono_iff_mulRightMono_and_isRightCancelMul :
    MulRightStrictMono α ↔ MulRightMono α ∧ IsRightCancelMul α :=
  sorry

end LinearOrder

section LinearOrder

variable [LinearOrder α] [MulLeftMono α] [MulRightMono α]

theorem max_mul_mul_le_max_mul_max' : max (a * b) (c * d) ≤ max a c * max b d :=
  sorry

theorem min_mul_min_le_min_mul_mul : min a c * min b d ≤ min (a * b) (c * d) :=
  sorry

end LinearOrder

end Mul

section Add

variable [Add α] [LE α]

theorem add_le_add_right [AddLeftMono α] (bc : b ≤ c) (a : α) : a + b ≤ a + c :=
  sorry

theorem le_of_add_le_add_left [AddLeftReflectLE α] (bc : a + b ≤ a + c) : b ≤ c :=
  sorry

theorem add_le_add_left [AddRightMono α] (bc : b ≤ c) (a : α) : b + a ≤ c + a :=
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

section MulOneClass

variable [MulOneClass α]

section LE

variable [LE α]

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

theorem one_le_of_le_mul_left [MulRightReflectLE α] (h : b ≤ a * b) : 1 ≤ a :=
  sorry

theorem le_one_of_mul_le_left [MulRightReflectLE α] (h : a * b ≤ b) : a ≤ 1 :=
  sorry

theorem le_mul_iff_one_le_right' [MulLeftMono α] [MulLeftReflectLE α] (a : α) :
    a ≤ a * b ↔ 1 ≤ b :=
  sorry

theorem le_mul_iff_one_le_left' [MulRightMono α] [MulRightReflectLE α] (a : α) :
    a ≤ b * a ↔ 1 ≤ b :=
  sorry

theorem mul_le_iff_le_one_right' [MulLeftMono α] [MulLeftReflectLE α] (a : α) :
    a * b ≤ a ↔ b ≤ 1 :=
  sorry

theorem mul_le_iff_le_one_left' [MulRightMono α] [MulRightReflectLE α] :
    a * b ≤ b ↔ a ≤ 1 :=
  sorry

end LE

section LT

variable [LT α]

theorem lt_mul_of_one_lt_right' [MulLeftStrictMono α] (a : α) (h : 1 < b) : a < a * b :=
  sorry

theorem mul_lt_of_lt_one_right' [MulLeftStrictMono α] (a : α) (h : b < 1) : a * b < a :=
  sorry

theorem lt_mul_of_one_lt_left' [MulRightStrictMono α] (a : α) (h : 1 < b) : a < b * a :=
  sorry

theorem mul_lt_of_lt_one_left' [MulRightStrictMono α] (a : α) (h : b < 1) : b * a < a :=
  sorry

theorem one_lt_of_lt_mul_right [MulLeftReflectLT α] (h : a < a * b) : 1 < b :=
  sorry

theorem lt_one_of_mul_lt_right [MulLeftReflectLT α] (h : a * b < a) : b < 1 :=
  sorry

theorem one_lt_of_lt_mul_left [MulRightReflectLT α] (h : b < a * b) : 1 < a :=
  sorry

theorem lt_one_of_mul_lt_left [MulRightReflectLT α] (h : a * b < b) : a < 1 :=
  sorry

theorem lt_mul_iff_one_lt_right' [MulLeftStrictMono α] [MulLeftReflectLT α] (a : α) :
    a < a * b ↔ 1 < b :=
  sorry

theorem lt_mul_iff_one_lt_left' [MulRightStrictMono α] [MulRightReflectLT α] (a : α) :
    a < b * a ↔ 1 < b :=
  sorry

theorem mul_lt_iff_lt_one_left' [MulLeftStrictMono α] [MulLeftReflectLT α] (a : α) :
    a * b < a ↔ b < 1 :=
  sorry

theorem mul_lt_iff_lt_one_right' [MulRightStrictMono α] [MulRightReflectLT α] (b : α) :
    a * b < b ↔ a < 1 :=
  sorry

end LT

section Preorder

variable [Preorder α]

theorem mul_le_of_le_of_le_one [MulLeftMono α] (hbc : b ≤ c) (ha : a ≤ 1) : b * a ≤ c :=
  sorry

theorem mul_lt_of_le_of_lt_one [MulLeftStrictMono α] (hbc : b ≤ c) (ha : a < 1) : b * a < c :=
  sorry

theorem mul_lt_of_lt_of_le_one [MulLeftMono α] (hbc : b < c) (ha : a ≤ 1) : b * a < c :=
  sorry

theorem mul_lt_of_lt_of_lt_one [MulLeftStrictMono α] (hbc : b < c) (ha : a < 1) : b * a < c :=
  sorry

theorem mul_lt_of_lt_of_lt_one' [MulLeftMono α] (hbc : b < c) (ha : a < 1) : b * a < c :=
  sorry

-- (Mathlib: `alias` of `mul_le_of_le_of_le_one`)
theorem Left.mul_le_one [MulLeftMono α] (hbc : b ≤ c) (ha : a ≤ 1) : b * a ≤ c :=
  sorry

-- (Mathlib: `alias` of `mul_lt_of_le_of_lt_one`)
theorem Left.mul_lt_one_of_le_of_lt [MulLeftStrictMono α] (hbc : b ≤ c) (ha : a < 1) : b * a < c :=
  sorry

-- (Mathlib: `alias` of `mul_lt_of_lt_of_le_one`)
theorem Left.mul_lt_one_of_lt_of_le [MulLeftMono α] (hbc : b < c) (ha : a ≤ 1) : b * a < c :=
  sorry

-- (Mathlib: `alias` of `mul_lt_of_lt_of_lt_one`)
theorem Left.mul_lt_one [MulLeftStrictMono α] (hbc : b < c) (ha : a < 1) : b * a < c :=
  sorry

-- (Mathlib: `alias` of `mul_lt_of_lt_of_lt_one'`)
theorem Left.mul_lt_one' [MulLeftMono α] (hbc : b < c) (ha : a < 1) : b * a < c :=
  sorry

theorem le_mul_of_le_of_one_le [MulLeftMono α] (hbc : b ≤ c) (ha : 1 ≤ a) : b ≤ c * a :=
  sorry

theorem lt_mul_of_le_of_one_lt [MulLeftStrictMono α] (hbc : b ≤ c) (ha : 1 < a) : b < c * a :=
  sorry

theorem lt_mul_of_lt_of_one_le [MulLeftMono α] (hbc : b < c) (ha : 1 ≤ a) : b < c * a :=
  sorry

theorem lt_mul_of_lt_of_one_lt [MulLeftStrictMono α] (hbc : b < c) (ha : 1 < a) : b < c * a :=
  sorry

theorem lt_mul_of_lt_of_one_lt' [MulLeftMono α] (hbc : b < c) (ha : 1 < a) : b < c * a :=
  sorry

theorem Left.one_le_mul [MulLeftMono α] (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ a * b :=
  sorry

-- (Mathlib: `alias` of `lt_mul_of_le_of_one_lt`)
theorem Left.one_lt_mul_of_le_of_lt [MulLeftStrictMono α] (hbc : b ≤ c) (ha : 1 < a) : b < c * a :=
  sorry

-- (Mathlib: `alias` of `lt_mul_of_lt_of_one_le`)
theorem Left.one_lt_mul_of_lt_of_le [MulLeftMono α] (hbc : b < c) (ha : 1 ≤ a) : b < c * a :=
  sorry

-- (Mathlib: `alias` of `lt_mul_of_lt_of_one_lt`)
theorem Left.one_lt_mul [MulLeftStrictMono α] (hbc : b < c) (ha : 1 < a) : b < c * a :=
  sorry

-- (Mathlib: `alias` of `lt_mul_of_lt_of_one_lt'`)
theorem Left.one_lt_mul' [MulLeftMono α] (hbc : b < c) (ha : 1 < a) : b < c * a :=
  sorry

theorem mul_le_of_le_one_of_le [MulRightMono α] (ha : a ≤ 1) (hbc : b ≤ c) : a * b ≤ c :=
  sorry

theorem mul_lt_of_lt_one_of_le [MulRightStrictMono α] (ha : a < 1) (hbc : b ≤ c) : a * b < c :=
  sorry

theorem mul_lt_of_le_one_of_lt [MulRightMono α] (ha : a ≤ 1) (hbc : b < c) : a * b < c :=
  sorry

theorem mul_lt_of_lt_one_of_lt [MulRightStrictMono α] (ha : a < 1) (hbc : b < c) : a * b < c :=
  sorry

theorem mul_lt_of_lt_one_of_lt' [MulRightMono α] (ha : a < 1) (hbc : b < c) : a * b < c :=
  sorry

-- (Mathlib: `alias` of `mul_le_of_le_one_of_le`)
theorem Right.mul_le_one [MulRightMono α] (ha : a ≤ 1) (hbc : b ≤ c) : a * b ≤ c :=
  sorry

-- (Mathlib: `alias` of `mul_lt_of_lt_one_of_le`)
theorem Right.mul_lt_one_of_lt_of_le [MulRightStrictMono α] (ha : a < 1) (hbc : b ≤ c) : a * b < c :=
  sorry

-- (Mathlib: `alias` of `mul_lt_of_le_one_of_lt`)
theorem Right.mul_lt_one_of_le_of_lt [MulRightMono α] (ha : a ≤ 1) (hbc : b < c) : a * b < c :=
  sorry

-- (Mathlib: `alias` of `mul_lt_of_lt_one_of_lt`)
theorem Right.mul_lt_one [MulRightStrictMono α] (ha : a < 1) (hbc : b < c) : a * b < c :=
  sorry

-- (Mathlib: `alias` of `mul_lt_of_lt_one_of_lt'`)
theorem Right.mul_lt_one' [MulRightMono α] (ha : a < 1) (hbc : b < c) : a * b < c :=
  sorry

theorem le_mul_of_one_le_of_le [MulRightMono α] (ha : 1 ≤ a) (hbc : b ≤ c) : b ≤ a * c :=
  sorry

theorem lt_mul_of_one_lt_of_le [MulRightStrictMono α] (ha : 1 < a) (hbc : b ≤ c) : b < a * c :=
  sorry

theorem lt_mul_of_one_le_of_lt [MulRightMono α] (ha : 1 ≤ a) (hbc : b < c) : b < a * c :=
  sorry

theorem lt_mul_of_one_lt_of_lt [MulRightStrictMono α] (ha : 1 < a) (hbc : b < c) : b < a * c :=
  sorry

theorem lt_mul_of_one_lt_of_lt' [MulRightMono α] (ha : 1 < a) (hbc : b < c) : b < a * c :=
  sorry

-- (Mathlib: `alias` of `le_mul_of_one_le_of_le`)
theorem Right.one_le_mul [MulRightMono α] (ha : 1 ≤ a) (hbc : b ≤ c) : b ≤ a * c :=
  sorry

-- (Mathlib: `alias` of `lt_mul_of_one_lt_of_le`)
theorem Right.one_lt_mul_of_lt_of_le [MulRightStrictMono α] (ha : 1 < a) (hbc : b ≤ c) : b < a * c :=
  sorry

-- (Mathlib: `alias` of `lt_mul_of_one_le_of_lt`)
theorem Right.one_lt_mul_of_le_of_lt [MulRightMono α] (ha : 1 ≤ a) (hbc : b < c) : b < a * c :=
  sorry

-- (Mathlib: `alias` of `lt_mul_of_one_lt_of_lt`)
theorem Right.one_lt_mul [MulRightStrictMono α] (ha : 1 < a) (hbc : b < c) : b < a * c :=
  sorry

-- (Mathlib: `alias` of `lt_mul_of_one_lt_of_lt'`)
theorem Right.one_lt_mul' [MulRightMono α] (ha : 1 < a) (hbc : b < c) : b < a * c :=
  sorry

-- (Mathlib: `alias` of `Left.mul_le_one`)
theorem mul_le_one [MulLeftMono α] (hbc : b ≤ c) (ha : a ≤ 1) : b * a ≤ c :=
  sorry

-- (Mathlib: `alias` of `Left.mul_lt_one_of_le_of_lt`)
theorem mul_lt_one_of_le_of_lt [MulLeftStrictMono α] (hbc : b ≤ c) (ha : a < 1) : b * a < c :=
  sorry

-- (Mathlib: `alias` of `Left.mul_lt_one_of_lt_of_le`)
theorem mul_lt_one_of_lt_of_le [MulLeftMono α] (hbc : b < c) (ha : a ≤ 1) : b * a < c :=
  sorry

-- (Mathlib: `alias` of `Left.mul_lt_one`)
theorem mul_lt_one [MulLeftStrictMono α] (hbc : b < c) (ha : a < 1) : b * a < c :=
  sorry

-- (Mathlib: `alias` of `Left.mul_lt_one'`)
theorem mul_lt_one' [MulLeftMono α] (hbc : b < c) (ha : a < 1) : b * a < c :=
  sorry

-- (Mathlib: `alias` of `Left.one_le_mul`)
theorem one_le_mul [MulLeftMono α] (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ a * b :=
  sorry

-- (Mathlib: `alias` of `Left.one_lt_mul_of_le_of_lt`)
theorem one_lt_mul_of_le_of_lt' [MulLeftStrictMono α] (hbc : b ≤ c) (ha : 1 < a) : b < c * a :=
  sorry

-- (Mathlib: `alias` of `Left.one_lt_mul_of_lt_of_le`)
theorem one_lt_mul_of_lt_of_le' [MulLeftMono α] (hbc : b < c) (ha : 1 ≤ a) : b < c * a :=
  sorry

-- (Mathlib: `alias` of `Left.one_lt_mul`)
theorem one_lt_mul' [MulLeftStrictMono α] (hbc : b < c) (ha : 1 < a) : b < c * a :=
  sorry

-- (Mathlib: `alias` of `Left.one_lt_mul'`)
theorem one_lt_mul'' [MulLeftMono α] (hbc : b < c) (ha : 1 < a) : b < c * a :=
  sorry

theorem lt_of_mul_lt_of_one_le_left [MulLeftMono α] (h : a * b < c) (hle : 1 ≤ b) : a < c :=
  sorry

theorem le_of_mul_le_of_one_le_left [MulLeftMono α] (h : a * b ≤ c) (hle : 1 ≤ b) : a ≤ c :=
  sorry

theorem lt_of_lt_mul_of_le_one_left [MulLeftMono α] (h : a < b * c) (hle : c ≤ 1) : a < b :=
  sorry

theorem le_of_le_mul_of_le_one_left [MulLeftMono α] (h : a ≤ b * c) (hle : c ≤ 1) : a ≤ b :=
  sorry

theorem lt_of_mul_lt_of_one_le_right [MulRightMono α] (h : a * b < c) (hle : 1 ≤ a) : b < c :=
  sorry

theorem le_of_mul_le_of_one_le_right [MulRightMono α] (h : a * b ≤ c) (hle : 1 ≤ a) : b ≤ c :=
  sorry

theorem lt_of_lt_mul_of_le_one_right [MulRightMono α] (h : a < b * c) (hle : b ≤ 1) : a < c :=
  sorry

theorem le_of_le_mul_of_le_one_right [MulRightMono α] (h : a ≤ b * c) (hle : b ≤ 1) : a ≤ c :=
  sorry

end Preorder

section PartialOrder

variable [PartialOrder α]

theorem mul_eq_one_iff_of_one_le [MulLeftMono α] [MulRightMono α] (ha : 1 ≤ a) (hb : 1 ≤ b) :
    a * b = 1 ↔ a = 1 ∧ b = 1 :=
  sorry

section Left

variable [MulLeftMono α]

theorem eq_one_of_one_le_mul_left (ha : a ≤ 1) (hb : b ≤ 1) (hab : 1 ≤ a * b) : a = 1 :=
  sorry

theorem eq_one_of_mul_le_one_left (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a * b ≤ 1) : a = 1 :=
  sorry

end Left

section Right

variable [MulRightMono α]

theorem eq_one_of_one_le_mul_right (ha : a ≤ 1) (hb : b ≤ 1) (hab : 1 ≤ a * b) : b = 1 :=
  sorry

theorem eq_one_of_mul_le_one_right (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a * b ≤ 1) : b = 1 :=
  sorry

end Right

end PartialOrder

section LinearOrder

variable [LinearOrder α]

theorem exists_square_le [MulLeftStrictMono α] (a : α) : ∃ b : α, b * b ≤ a :=
  sorry

end LinearOrder

end MulOneClass

section Semigroup

variable [Semigroup α]

section PartialOrder

variable [PartialOrder α]

@[instance_reducible]
def Contravariant.toLeftCancelSemigroup [MulLeftReflectLE α] : LeftCancelSemigroup α :=
  sorry

@[instance_reducible]
def Contravariant.toRightCancelSemigroup [MulRightReflectLE α] : RightCancelSemigroup α :=
  sorry

end PartialOrder

end Semigroup

section Mono

variable [Mul α] [Preorder α] [Preorder β] {f g : β → α} {s : Set β}

theorem Monotone.const_mul' [MulLeftMono α] (hf : Monotone f) (a : α) : Monotone λ x ↦ a * f x :=
  sorry

theorem MonotoneOn.const_mul [MulLeftMono α] (hf : MonotoneOn f s) (a : α) :
    MonotoneOn (λ x => a * f x) s :=
  sorry

theorem Antitone.const_mul' [MulLeftMono α] (hf : Antitone f) (a : α) : Antitone λ x ↦ a * f x :=
  sorry

theorem AntitoneOn.const_mul [MulLeftMono α] (hf : AntitoneOn f s) (a : α) :
    AntitoneOn (λ x => a * f x) s :=
  sorry

theorem Monotone.mul_const' [MulRightMono α] (hf : Monotone f) (a : α) :
    Monotone λ x => f x * a :=
  sorry

theorem MonotoneOn.mul_const [MulRightMono α] (hf : MonotoneOn f s) (a : α) :
    MonotoneOn (λ x => f x * a) s :=
  sorry

theorem Antitone.mul_const' [MulRightMono α] (hf : Antitone f) (a : α) : Antitone λ x ↦ f x * a :=
  sorry

theorem AntitoneOn.mul_const [MulRightMono α] (hf : AntitoneOn f s) (a : α) :
    AntitoneOn (λ x => f x * a) s :=
  sorry

theorem Monotone.mul' [MulLeftMono α]
    [MulRightMono α] (hf : Monotone f) (hg : Monotone g) :
    Monotone λ x => f x * g x :=
  sorry

theorem MonotoneOn.mul' [MulLeftMono α]
    [MulRightMono α] (hf : MonotoneOn f s) (hg : MonotoneOn g s) :
    MonotoneOn (λ x => f x * g x) s :=
  sorry

theorem Antitone.mul' [MulLeftMono α]
    [MulRightMono α] (hf : Antitone f) (hg : Antitone g) :
    Antitone λ x => f x * g x :=
  sorry

protected theorem AntitoneOn.mul [MulLeftMono α]
    [MulRightMono α] (hf : AntitoneOn f s) (hg : AntitoneOn g s) :
    AntitoneOn (λ x => f x * g x) s :=
  sorry

section Left

variable [MulLeftStrictMono α]

theorem StrictMono.const_mul' (hf : StrictMono f) (c : α) : StrictMono λ x => c * f x :=
  sorry

theorem StrictMonoOn.const_mul (hf : StrictMonoOn f s) (c : α) :
    StrictMonoOn (λ x => c * f x) s :=
  sorry

theorem StrictAnti.const_mul' (hf : StrictAnti f) (c : α) : StrictAnti λ x => c * f x :=
  sorry

theorem StrictAntiOn.const_mul (hf : StrictAntiOn f s) (c : α) :
    StrictAntiOn (λ x => c * f x) s :=
  sorry

end Left

section Right

variable [MulRightStrictMono α]

theorem StrictMono.mul_const' (hf : StrictMono f) (c : α) : StrictMono λ x => f x * c :=
  sorry

theorem StrictMonoOn.mul_const (hf : StrictMonoOn f s) (c : α) :
    StrictMonoOn (λ x => f x * c) s :=
  sorry

theorem StrictAnti.mul_const' (hf : StrictAnti f) (c : α) : StrictAnti λ x => f x * c :=
  sorry

theorem StrictAntiOn.mul_const (hf : StrictAntiOn f s) (c : α) :
    StrictAntiOn (λ x => f x * c) s :=
  sorry

end Right
theorem StrictMono.mul' [MulLeftStrictMono α]
    [MulRightStrictMono α] (hf : StrictMono f) (hg : StrictMono g) :
    StrictMono λ x => f x * g x :=
  sorry

protected theorem StrictMonoOn.mul [MulLeftStrictMono α]
    [MulRightStrictMono α] (hf : StrictMonoOn f s) (hg : StrictMonoOn g s) :
    StrictMonoOn (λ x => f x * g x) s :=
  sorry

protected theorem StrictAnti.mul [MulLeftStrictMono α]
    [MulRightStrictMono α] (hf : StrictAnti f) (hg : StrictAnti g) :
    StrictAnti λ x => f x * g x :=
  sorry

protected theorem StrictAntiOn.mul [MulLeftStrictMono α]
    [MulRightStrictMono α] (hf : StrictAntiOn f s) (hg : StrictAntiOn g s) :
    StrictAntiOn (λ x => f x * g x) s :=
  sorry

theorem Monotone.mul_strictMono' [MulLeftStrictMono α]
    [MulRightMono α] {f g : β → α} (hf : Monotone f)
    (hg : StrictMono g) :
    StrictMono λ x => f x * g x :=
  sorry

theorem MonotoneOn.mul_strictMono [MulLeftStrictMono α]
    [MulRightMono α] {f g : β → α} (hf : MonotoneOn f s)
    (hg : StrictMonoOn g s) : StrictMonoOn (λ x => f x * g x) s :=
  sorry

theorem Antitone.mul_strictAnti [MulLeftStrictMono α]
    [MulRightMono α] {f g : β → α} (hf : Antitone f)
    (hg : StrictAnti g) :
    StrictAnti λ x => f x * g x :=
  sorry

theorem AntitoneOn.mul_strictAnti [MulLeftStrictMono α]
    [MulRightMono α] {f g : β → α} (hf : AntitoneOn f s)
    (hg : StrictAntiOn g s) :
    StrictAntiOn (λ x => f x * g x) s :=
  sorry

variable [MulLeftMono α] [MulRightStrictMono α]

theorem StrictMono.mul_monotone' (hf : StrictMono f) (hg : Monotone g) :
    StrictMono λ x => f x * g x :=
  sorry

theorem StrictMonoOn.mul_monotone (hf : StrictMonoOn f s) (hg : MonotoneOn g s) :
    StrictMonoOn (λ x => f x * g x) s :=
  sorry

theorem StrictAnti.mul_antitone (hf : StrictAnti f) (hg : Antitone g) :
    StrictAnti λ x => f x * g x :=
  sorry

theorem StrictAntiOn.mul_antitone (hf : StrictAntiOn f s) (hg : AntitoneOn g s) :
    StrictAntiOn (λ x => f x * g x) s :=
  sorry

end Mono
-- `a * ·` reflects `≤`
def MulLECancellable [Mul α] [LE α] (a : α) : Prop :=
  sorry

-- (not in Mathlib, where the definition unfolds)
theorem mulLECancellable_def [Mul α] [LE α] {a : α} :
    MulLECancellable a ↔ ∀ ⦃b c⦄, a * b ≤ a * c → b ≤ c :=
  sorry

theorem Contravariant.MulLECancellable [Mul α] [LE α] [MulLeftReflectLE α] :
    MulLECancellable a :=
  sorry

theorem mulLECancellable_one [MulOneClass α] [LE α] : MulLECancellable (1 : α) :=
  sorry

namespace MulLECancellable
protected theorem injective_right [Mul α] [PartialOrder α] (ha : MulLECancellable a) :
    Function.Injective (a * ·) :=
  sorry

protected theorem isLeftRegular [Mul α] [PartialOrder α] {a : α}
    (ha : MulLECancellable a) : IsLeftRegular a :=
  sorry

protected theorem inj_right [Mul α] [PartialOrder α] {a b c : α} (ha : MulLECancellable a) :
    a * b = a * c ↔ b = c :=
  sorry

protected theorem injective_left [CommMagma α] [PartialOrder α]
    (ha : MulLECancellable a) : Function.Injective (· * a) :=
  sorry

protected theorem isRightRegular [CommMagma α] [PartialOrder α] {a : α}
    (ha : MulLECancellable a) : IsRightRegular a :=
  sorry

protected theorem inj_left [CommMagma α] [PartialOrder α]
    (hc : MulLECancellable c) : a * c = b * c ↔ a = b :=
  sorry

variable [LE α]

protected theorem mul_le_mul_iff_left [Mul α] [MulLeftMono α]
    (ha : MulLECancellable a) : a * b ≤ a * c ↔ b ≤ c :=
  sorry

protected theorem mul_le_mul_iff_right [CommMagma α] [MulLeftMono α]
    (ha : MulLECancellable a) : b * a ≤ c * a ↔ b ≤ c :=
  sorry

protected theorem le_mul_iff_one_le_right [MulOneClass α] [MulLeftMono α]
    (ha : MulLECancellable a) :
    a ≤ a * b ↔ 1 ≤ b :=
  sorry

protected theorem mul_le_iff_le_one_right [MulOneClass α] [MulLeftMono α]
    (ha : MulLECancellable a) :
    a * b ≤ a ↔ b ≤ 1 :=
  sorry

protected theorem le_mul_iff_one_le_left [CommMonoid α] [MulLeftMono α]
    (ha : MulLECancellable a) : a ≤ b * a ↔ 1 ≤ b :=
  sorry

protected theorem mul_le_iff_le_one_left [CommMonoid α] [MulLeftMono α]
    (ha : MulLECancellable a) : b * a ≤ a ↔ b ≤ 1 :=
  sorry

theorem mul [Semigroup α] (ha : MulLECancellable a) (hb : MulLECancellable b) :
    MulLECancellable (a * b) :=
  sorry

theorem of_mul_right [Semigroup α] [MulLeftMono α]
    (h : MulLECancellable (a * b)) : MulLECancellable b :=
  sorry

theorem of_mul_left [CommSemigroup α] [MulLeftMono α]
    (h : MulLECancellable (a * b)) : MulLECancellable a :=
  sorry

end MulLECancellable
theorem mulLECancellable_mul [LE α] [CommSemigroup α] [MulLeftMono α] :
    MulLECancellable (a * b) ↔ MulLECancellable a ∧ MulLECancellable b :=
  sorry

end My
