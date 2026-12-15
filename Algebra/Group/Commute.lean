import Algebra.Group.Basic
import Core.Logic.Function.Conjugate

/-! # Commuting elements

Mathlib: `Mathlib/Algebra/Group/Commute/Defs.lean`, `Mathlib/Algebra/Group/Commute/Basic.lean`.

`Commute a b` says `a * b = b * a`: it is `SemiconjBy a b b`, as in Mathlib. The definition is
irreducible; `commute_iff_eq` is the way in and out, and `Commute.semiconjBy` relates the two. -/

universe u v

namespace My

-- (Mathlib: `Algebra/Group/Semigroup.lean`)
@[irreducible]
def Commute {S : Type u} [Mul S] (a b : S) : Prop :=
  SemiconjBy a b b

-- (Mathlib: `Algebra/Group/Semigroup.lean`)
theorem commute_iff_eq {S : Type u} [Mul S] (a b : S) : Commute a b ↔ a * b = b * a := by
  unfold Commute
  rfl

namespace Commute

section Mul

variable {S : Type u} [Mul S] {a b : S}

-- (Mathlib: `Algebra/Group/Semigroup.lean`)
protected theorem eq (h : Commute a b) : a * b = b * a :=
  (commute_iff_eq a b).1 h

-- (not in Mathlib: there `Commute` is transparent, so `h` itself proves `Commute a b`)
protected theorem of_eq (h : a * b = b * a) : Commute a b :=
  (commute_iff_eq a b).2 h

protected theorem refl (a : S) : Commute a a :=
  Commute.of_eq rfl

protected theorem symm (h : Commute a b) : Commute b a :=
  h |> Commute.eq |> Eq.symm |> Commute.of_eq

protected theorem symm_iff : Commute a b ↔ Commute b a :=
  ⟨Commute.symm, Commute.symm⟩

protected theorem semiconjBy (h : Commute a b) : SemiconjBy a b b :=
  sorry

-- `Commute` through any map is reflexive
instance on_refl {G : Type v} {f : G → S} : Std.Refl λ a b => Commute (f a) (f b) :=
  sorry

end Mul

section Monoid

variable {M : Type u} [Monoid M] {a b c : M}

theorem one_left (a : M) : Commute 1 a :=
  have h : 1 * a = a * 1 := by rw [mul_one, one_mul]
  Commute.of_eq h

theorem one_right (a : M) : Commute a 1 :=
  Commute.symm (one_left a)

theorem mul_right (hab : Commute a b) (hac : Commute a c) : Commute a (b * c) := by
  apply Commute.of_eq
  calc
    a * (b * c)
    _ = (a * b) * c := by rw [mul_assoc]
    _ = (b * a) * c := by rw [hab.eq]
    _ = b * (a * c) := by rw [← mul_assoc]
    _ = b * (c * a) := by rw [hac.eq]
    _ = b * c * a := by rw [← mul_assoc]

theorem mul_left (hac : Commute a c) (hbc : Commute b c) : Commute (a * b) c :=
  Commute.symm (mul_right hac.symm hbc.symm)

-- swapping two neighbours that commute, inside a longer product
protected theorem right_comm (h : Commute b c) (a : M) : a * b * c = a * c * b := by
  rw [mul_assoc, mul_assoc]
  rw [Commute.eq h]

protected theorem left_comm (h : Commute a b) (c : M) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc, ← mul_assoc]
  rw [Commute.eq h]

protected theorem mul_mul_mul_comm (hbc : Commute b c) (a d : M) :
    a * b * (c * d) = a * c * (b * d) :=
  calc
    a * b * (c * d)
    _ = a * (b * c) * d := by simp only [mul_assoc]
    _ = a * (c * b) * d := by rw [Commute.eq hbc]
    _ = a * c * (b * d) := by simp only [mul_assoc]

-- commuting elements give commuting translations (Mathlib: `Algebra/Group/Commute/Basic.lean`)
theorem function_commute_mul_left (h : Commute a b) : Function.Commute (a * ·) (b * ·) := by
  intro x
  calc
    a * (b * x)
    _ = (a * b) * x := by rw [← mul_assoc]
    _ = (b * a) * x := by rw [Commute.eq h]
    _ = b * (a * x) := by rw [mul_assoc]

theorem function_commute_mul_right (h : Commute a b) : Function.Commute (· * a) (· * b) := by
  intro x
  calc
    (x * b) * a
    _ = x * (b * a) := by rw [mul_assoc]
    _ = x * (a * b) := by rw [Commute.eq h]
    _ = (x * a) * b := by rw [← mul_assoc]

end Monoid

section Group

variable {G : Type u} [Group G] {a b c : G}

theorem inv_right (h : Commute a b) : Commute a b⁻¹ := by
  apply Commute.of_eq
  rw [eq_inv_mul_iff_mul_eq]
  rw [← mul_assoc]
  rw [mul_inv_eq_iff_eq_mul]
  exact h |> Commute.symm |> Commute.eq

theorem inv_left (h : Commute a b) : Commute a⁻¹ b :=
  h |> Commute.symm |> inv_right |> Commute.symm

theorem inv_right_iff : Commute a b⁻¹ ↔ Commute a b := by
  refine ⟨?_, inv_right⟩
  intro h
  replace h := inv_right h
  rw [My.inv_inv] at h
  exact h

theorem inv_left_iff : Commute a⁻¹ b ↔ Commute a b := by
  rw [Commute.symm_iff]
  rw [inv_right_iff]
  rw [Commute.symm_iff]

theorem inv_left_self (a : G) : Commute a⁻¹ a :=
  inv_left (Commute.refl a)

theorem inv_right_self (a : G) : Commute a a⁻¹ :=
  inv_right (Commute.refl a)

theorem inv_inv (h : Commute a b) : Commute a⁻¹ b⁻¹ :=
  h |> inv_left |> inv_right

-- oriented like Mathlib's: the inverses on the left
theorem inv_inv_iff : Commute a⁻¹ b⁻¹ ↔ Commute a b := by rw [inv_left_iff, inv_right_iff]

-- conjugating b by an element it commutes with does nothing
protected theorem inv_mul_cancel (h : Commute a b) : a⁻¹ * b * a = b :=
  calc
    a⁻¹ * b * a
    _ = b * a⁻¹ * a := by rw [Commute.eq (inv_left h)]
    _ = b := by rw [inv_mul_cancel_right]

protected theorem mul_inv_cancel (h : Commute a b) : a * b * a⁻¹ = b := by
  rw [mul_inv_eq_iff_eq_mul]
  exact h |> Commute.eq

-- the same two, bracketed the other way
theorem inv_mul_cancel_assoc (h : Commute a b) : a⁻¹ * (b * a) = b := by
  rw [← mul_assoc]
  rw [Commute.inv_mul_cancel h]

theorem mul_inv_cancel_assoc (h : Commute a b) : a * (b * a⁻¹) = b := by
  rw [← mul_assoc]
  rw [Commute.mul_inv_cancel h]

-- `(ab)⁻¹ = b⁻¹a⁻¹` always; `a⁻¹b⁻¹` when they commute (Mathlib also calls it `Commute.inv`)
protected theorem mul_inv (hab : Commute a b) : (a * b)⁻¹ = a⁻¹ * b⁻¹ := by
  rw [← mul_inv_rev]
  rw [inv_inj]
  exact Commute.eq hab

-- (Mathlib has both this and `mul_inv`, with the same statement)
protected theorem inv (hab : Commute a b) : (a * b)⁻¹ = a⁻¹ * b⁻¹ :=
  sorry

protected theorem conj_iff (h : G) : Commute (h * a * h⁻¹) (h * b * h⁻¹) ↔ Commute a b := by
  rw [commute_iff_eq, commute_iff_eq]
  rw [conj_mul, conj_mul]
  apply Iff.intro (λ he => conj_injective he)
  intro heq
  rw [heq]

protected theorem conj (comm : Commute a b) (h : G) : Commute (h * a * h⁻¹) (h * b * h⁻¹) :=
  (Commute.conj_iff h).mpr comm

end Group

end Commute

theorem Commute.all {M : Type u} [CommMagma M] (a b : M) : Commute a b :=
  mul_comm a b |> Commute.of_eq

/-! ### Through regular elements and left/right multiplication -/

section Semigroup

variable {S : Type u} [Semigroup S] {a b c : S}

protected theorem IsLeftRegular.commute_mul_left_iff (reg : IsLeftRegular a) :
    Commute (a * b) a ↔ Commute a b :=
  sorry

protected theorem IsRightRegular.commute_mul_right_iff (reg : IsRightRegular a) :
    Commute (b * a) a ↔ Commute a b :=
  sorry

-- `SemiconjBy` for elements gives `Function.Semiconj` for the multiplication maps
theorem SemiconjBy.function_semiconj_mul_left (h : SemiconjBy a b c) :
    Function.Semiconj (a * ·) (b * ·) (c * ·) :=
  sorry

theorem SemiconjBy.function_semiconj_mul_right_swap (h : SemiconjBy a b c) :
    Function.Semiconj (· * a) (· * c) (· * b) :=
  sorry

end Semigroup

end My
