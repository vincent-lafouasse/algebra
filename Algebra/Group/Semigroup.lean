import Algebra.Regular.Defs

/-! # Magmas, semigroups, cancellation

Mathlib: `Mathlib/Algebra/Group/Semigroup.lean`.

The bottom of the hierarchy. A *magma* is a type with a multiplication and nothing else: core's
`Mul` class, with no class of its own (as in Mathlib). On top of it, one axiom at a time:
- `Semigroup`: `*` is associative;
- `CommMagma`: `*` is commutative; `CommSemigroup`: both;
- the cancellation mixins `IsLeftCancelMul`, `IsRightCancelMul`, `IsCancelMul` (`Prop`-valued,
  over a bare `[Mul G]`), and `LeftCancelSemigroup`, `RightCancelSemigroup`.

Identities come one floor up (`MulOneClass`, `Monoid`: `Algebra/Group/Monoid.lean`), and
divisions on a separate branch (`Quasigroup`, `Loop`: `Algebra/Group/Quasigroup.lean`). -/

universe u

namespace My

/-! ### Cancellation mixins -/

class IsLeftCancelMul (G : Type u) [Mul G] : Prop where
  protected mul_left_cancel (a : G) : IsLeftRegular a

class IsRightCancelMul (G : Type u) [Mul G] : Prop where
  protected mul_right_cancel (a : G) : IsRightRegular a

class IsCancelMul (G : Type u) [Mul G] : Prop extends IsLeftCancelMul G, IsRightCancelMul G

/-! ### Cancellation, element by element

A magma is cancellative when every element is regular (`Algebra/Regular/Defs`). -/

section Regular

variable {R : Type u}

theorem isCancelMul_iff_forall_isRegular [Mul R] : IsCancelMul R ↔ ∀ r : R, IsRegular r :=
  sorry

theorem IsLeftRegular.all [Mul R] [IsLeftCancelMul R] (g : R) : IsLeftRegular g :=
  sorry

theorem IsRightRegular.all [Mul R] [IsRightCancelMul R] (g : R) : IsRightRegular g :=
  sorry

theorem IsRegular.all [Mul R] [IsCancelMul R] (g : R) : IsRegular g :=
  sorry

end Regular

/-! ### Semigroups -/

class Semigroup (G : Type u) extends Mul G where
  protected mul_assoc : ∀ a b c : G, a * b * c = a * (b * c)

-- the axiom, as a theorem outside the class namespace (as in Mathlib)
theorem mul_assoc {G : Type u} [Semigroup G] (a b c : G) : a * b * c = a * (b * c) :=
  Semigroup.mul_assoc a b c

-- commutativity as a mixin on `Mul`, for structures that are not bundled as `CommMagma`
class IsMulCommutative (M : Type u) [Mul M] : Prop where
  is_comm : Std.Commutative (α := M) (· * ·)

attribute [instance] IsMulCommutative.is_comm

theorem isMulCommutative_iff {M : Type u} [Mul M] : IsMulCommutative M ↔ ∀ a b : M, a * b = b * a :=
  sorry

-- `mul_comm` for `IsMulCommutative` (Mathlib: prefer `mul_comm` when a `CommMagma` is around)
theorem mul_comm' {M : Type u} [Mul M] [IsMulCommutative M] (a b : M) : a * b = b * a :=
  sorry

/-! ### Semiconjugate elements

`SemiconjBy a x y`: `a * x = y * a`. `Commute a b` is `SemiconjBy a b b`
(`Algebra/Group/Commute`). `semiconjBy_def` is the interface (not in Mathlib, where the
definition unfolds). -/

section Semiconj

variable {M : Type u} [Mul M]

def SemiconjBy (a x y : M) : Prop :=
  a * x = y * a

theorem semiconjBy_def {a x y : M} : SemiconjBy a x y ↔ a * x = y * a :=
  Iff.rfl

protected theorem SemiconjBy.eq {a x y : M} (h : SemiconjBy a x y) : a * x = y * a :=
  h

end Semiconj

/-! ### Commutativity -/

class CommMagma (G : Type u) extends Mul G where
  protected mul_comm : ∀ a b : G, a * b = b * a

class CommSemigroup (G : Type u) extends Semigroup G, CommMagma G

theorem mul_comm {G : Type u} [CommMagma G] (a b : G) : a * b = b * a :=
  CommMagma.mul_comm a b

-- (not in Mathlib) left and right multiplication by `a` are the same map
theorem CommMagma.left_mul_eq_right_mul (G : Type u) [CommMagma G] (a : G) : (a * ·) = (· * a) := by
  funext x
  rw [mul_comm]

instance CommMagma.to_isCommutative {G : Type u} [CommMagma G] : IsMulCommutative G where
  is_comm := { comm := mul_comm }

-- in a commutative magma one side of regularity gives the other
theorem isLeftRegular_iff_isRegular {G : Type u} [CommMagma G] {a : G} :
    IsLeftRegular a ↔ IsRegular a :=
  sorry

theorem isRightRegular_iff_isRegular {G : Type u} [CommMagma G] {a : G} :
    IsRightRegular a ↔ IsRegular a :=
  sorry

-- in a commutative magma, cancelling on one side is cancelling on the other
theorem CommMagma.IsLeftCancelMul.toIsRightCancelMul (G : Type u) [CommMagma G]
    [IsLeftCancelMul G] : IsRightCancelMul G := by
  apply IsRightCancelMul.mk
  intro a
  have inj : Function.Injective _ := IsLeftCancelMul.mul_left_cancel a
  rw [left_mul_eq_right_mul G a] at inj
  intro _ _ h
  exact inj h

theorem CommMagma.IsRightCancelMul.toIsLeftCancelMul (G : Type u) [CommMagma G]
    [IsRightCancelMul G] : IsLeftCancelMul G := by
  apply IsLeftCancelMul.mk
  intro a
  have inj : Function.Injective _ := IsRightCancelMul.mul_right_cancel a
  rw [← left_mul_eq_right_mul G a] at inj
  intro _ _ h
  exact inj h

theorem CommMagma.IsLeftCancelMul.toIsCancelMul (G : Type u) [CommMagma G] [IsLeftCancelMul G] :
    IsCancelMul G :=
  sorry

theorem CommMagma.IsRightCancelMul.toIsCancelMul (G : Type u) [CommMagma G] [IsRightCancelMul G] :
    IsCancelMul G :=
  sorry

/-! ### Cancellative semigroups -/

class LeftCancelSemigroup (G : Type u) extends Semigroup G, IsLeftCancelMul G

class RightCancelSemigroup (G : Type u) extends Semigroup G, IsRightCancelMul G

end My
