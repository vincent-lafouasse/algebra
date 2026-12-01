import Algebra.Group.Defs
import Algebra.Group.Basic
import Algebra.Group.MinimalAxioms

/-! # Quasigroups and loops

Not in Mathlib (`Mathlib/Algebra/HierarchyDesign.lean` names them as classes it does not have):
names and definitions are this library's own.

A *quasigroup* is a magma where `a * x = b` and `y * a = b` always have exactly one solution:
its multiplication table is a Latin square. Here the two solutions are operations, fields of the
class: `ldiv a b` (the `x`, "a under b", `a \ b` on paper) and `rdiv b a` (the `y`, `b / a`).
That is the *equational* definition, the same choice as `⁻¹` being a field of `Group` rather
than an `∃`: a subquasigroup is then a subset closed under `*`, `ldiv` and `rdiv` (closure
under `*` alone is not enough: `ℕ` in `(ℤ, +)`), and a map preserving `*` preserves both
divisions. No notation yet: `/` waits for `to_additive` (division is deferred) and `\` is
core's set difference.

A *loop* is a quasigroup with a `1`. Groups are exactly the associative loops: every group is a
loop (`Group.toLoop`), and an associative loop is a group (`Group.ofLoop`). In a loop that is
not associative, an element can have a left inverse and a different right inverse.

This file is a leaf: nothing in the library imports it, so `Group.toLoop` is only in scope where
asked for. -/

universe u

namespace My

/-! ### Quasigroups -/

class Quasigroup (Q : Type u) extends Mul Q where
  ldiv : Q → Q → Q
  rdiv : Q → Q → Q
  protected mul_ldiv_cancel : ∀ a b : Q, a * ldiv a b = b
  protected ldiv_mul_cancel : ∀ a b : Q, ldiv a (a * b) = b
  protected rdiv_mul_cancel : ∀ a b : Q, rdiv a b * b = a
  protected mul_rdiv_cancel : ∀ a b : Q, rdiv (a * b) b = a

open Quasigroup (ldiv rdiv)

section Quasigroup

variable {Q : Type u} [Quasigroup Q]

-- the axioms, as theorems outside the class namespace
theorem mul_ldiv_cancel (a b : Q) : a * ldiv a b = b :=
  Quasigroup.mul_ldiv_cancel a b

theorem ldiv_mul_cancel (a b : Q) : ldiv a (a * b) = b :=
  Quasigroup.ldiv_mul_cancel a b

theorem rdiv_mul_cancel (a b : Q) : rdiv a b * b = a :=
  Quasigroup.rdiv_mul_cancel a b

theorem mul_rdiv_cancel (a b : Q) : rdiv (a * b) b = a :=
  Quasigroup.mul_rdiv_cancel a b

-- the solutions are unique
theorem eq_ldiv_of_mul_eq {a b x : Q} (h : a * x = b) : x = ldiv a b := by
  replace h := congrArg (ldiv a ·) h
  rw [ldiv_mul_cancel] at h
  exact h

theorem eq_rdiv_of_mul_eq {a b y : Q} (h : y * a = b) : y = rdiv b a := by
  replace h := congrArg (rdiv · a) h
  rw [mul_rdiv_cancel] at h
  exact h

instance (priority := 100) Quasigroup.toIsCancelMul : IsCancelMul Q := by
  refine { toIsLeftCancelMul := ?_, toIsRightCancelMul := ?_ }
  · refine { mul_left_cancel a : IsLeftRegular a := ?_ }
    intro x y (h : a * x = a * y)
    replace h := congrArg (ldiv a ·) h
    rw [ldiv_mul_cancel, ldiv_mul_cancel] at h
    exact h
  · refine { mul_right_cancel a : IsRightRegular a := ?_ }
    intro x y (h : x * a = y * a)
    replace h := congrArg (rdiv · a) h
    rw [mul_rdiv_cancel, mul_rdiv_cancel] at h
    exact h

end Quasigroup

/-! ### Loops -/

class Loop (L : Type u) extends Quasigroup L, MulOneClass L

section Loop

variable {L : Type u} [Loop L]

theorem ldiv_self (a : L) : ldiv a a = 1 :=
  calc
    ldiv a a
    _ = ldiv a (a * 1) := by rw [mul_one]
    _ = 1 := by rw [ldiv_mul_cancel]

theorem rdiv_self (a : L) : rdiv a a = 1 :=
  calc
    rdiv a a
    _ = rdiv (1 * a) a := by rw [one_mul]
    _ = 1 := by rw [mul_rdiv_cancel]

theorem one_ldiv (a : L) : ldiv 1 a = a :=
  calc
    ldiv 1 a
    _ = ldiv 1 (1 * a) := by rw [one_mul]
    _ = a := by rw [ldiv_mul_cancel]

theorem rdiv_one (a : L) : rdiv a 1 = a :=
  calc
    rdiv a 1
    _ = rdiv (a * 1) 1 := by rw [mul_one]
    _ = a := by rw [mul_rdiv_cancel]

end Loop

/-! ### Groups are the associative loops -/

-- `*` and `1` are the group's own; the two divisions and their laws are to fill in
instance (priority := 100) Group.toLoop {G : Type u} [Group G] : Loop G where
  ldiv a b := a⁻¹ * b
  rdiv a b := a * b⁻¹
  mul_ldiv_cancel := mul_inv_cancel_left
  ldiv_mul_cancel := inv_mul_cancel_left
  rdiv_mul_cancel := inv_mul_cancel_right
  mul_rdiv_cancel := mul_inv_cancel_right

@[instance_reducible]
def Group.ofLoop {L : Type u} [Loop L] (assoc : ∀ a b c : L, a * b * c = a * (b * c)) : Group L :=
  let instMul : Mul L := ‹Loop L›.toMul
  let this_inv (x : L) := rdiv 1 x
  let instInv : Inv L := Inv.mk this_inv
  let instOne : One L := ‹Loop L›.toOne
  have this_one_mul x : (1 : L) * x = x := by rw [one_mul]
  have this_inv_mul_cancel (x : L) : (this_inv x) * x = 1 := by
    show rdiv 1 x * x = 1; rw [@rdiv_mul_cancel]
  Group.ofLeftAxioms assoc this_one_mul this_inv_mul_cancel

end My
