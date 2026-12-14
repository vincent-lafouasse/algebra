import Algebra.Group.Opposite

/-! # Group actions

Mathlib: `Mathlib/Algebra/Group/Action/Defs.lean` (`MulAction`, `smul_smul`, …), with
`…/Action/Basic.lean`, `…/Action/End.lean`, `…/Action/Faithful.lean`, `…/Action/Opposite.lean`
flattened in.

An action of `G` on a type `α` is an operation `g • a : α` (core's `SMul`) with
`1 • a = a` and `(g * h) • a = g • (h • a)`. Mathlib asks only for a monoid; here `G` is a
group, so every `g • ·` is a bijection (`inv_smul_smul`). Orbits and stabilizers are in
`GroupTheory/GroupAction`.

Conjugation (`g • x = g * x * g⁻¹`, orbits are conjugacy classes, stabilizers are
centralizers) is also an action of `G` on `G`, which clashes with left multiplication below.
Mathlib separates them with a type synonym, `ConjAct G`. -/

universe u v w

namespace My

class MulAction (G : Type u) (α : Type v) [Group G] extends SMul G α where
  protected one_smul : ∀ a : α, (1 : G) • a = a
  protected mul_smul : ∀ (g h : G) (a : α), (g * h) • a = g • h • a

section

variable {G : Type u} {α : Type v} [Group G] [MulAction G α]

-- the axioms, as theorems outside the `MulAction` namespace (as in Mathlib)
-- `G` explicit (as in Mathlib): `one_smul G a`
variable (G) in
theorem one_smul (a : α) : (1 : G) • a = a :=
  sorry

theorem mul_smul (g h : G) (a : α) : (g * h) • a = g • h • a :=
  sorry

-- `mul_smul` read backwards
theorem smul_smul (g h : G) (a : α) : g • h • a = (g * h) • a :=
  sorry

theorem inv_smul_smul (g : G) (a : α) : g⁻¹ • g • a = a :=
  sorry

theorem smul_inv_smul (g : G) (a : α) : g • g⁻¹ • a = a :=
  sorry

-- `g • ·` is injective
theorem smul_left_cancel_iff (g : G) {a b : α} : g • a = g • b ↔ a = b :=
  sorry

theorem inv_smul_eq_iff {g : G} {a b : α} : g⁻¹ • a = b ↔ a = g • b :=
  sorry

theorem eq_inv_smul_iff {g : G} {a b : α} : a = g⁻¹ • b ↔ g • a = b :=
  sorry

variable (α) in
theorem one_smul_eq_id : (((1 : G) • ·) : α → α) = id :=
  sorry

variable (α) in
theorem comp_smul_left (a₁ a₂ : G) : (a₁ • ·) ∘ (a₂ • ·) = (((a₁ * a₂) • ·) : α → α) :=
  sorry

end

/-! ### Commuting actions and towers

Mathlib: same file. -/

-- the actions of `M` and `N` on `α` commute
class SMulCommClass (M : Type u) (N : Type v) (α : Type w) [SMul M α] [SMul N α] : Prop where
  smul_comm : ∀ (m : M) (n : N) (a : α), m • n • a = n • m • a

export SMulCommClass (smul_comm)

theorem SMulCommClass.symm (M : Type u) (N : Type v) (α : Type w) [SMul M α] [SMul N α]
    [SMulCommClass M N α] : SMulCommClass N M α :=
  sorry

-- acting by `x • y` is acting by `y`, then by `x`
class IsScalarTower (M : Type u) (N : Type v) (α : Type w) [SMul M N] [SMul N α] [SMul M α] :
    Prop where
  smul_assoc : ∀ (x : M) (y : N) (z : α), (x • y) • z = x • y • z

theorem smul_assoc {M : Type u} {N : Type v} {α : Type w} [SMul M N] [SMul N α] [SMul M α]
    [IsScalarTower M N α] (x : M) (y : N) (z : α) : (x • y) • z = x • y • z :=
  sorry

/-! ### Each `g` as a permutation; Cayley's theorem

Mathlib: `…/Action/Basic.lean` (`toPerm`), `…/Action/End.lean` (`toPermHom`),
`…/Action/Faithful.lean` (`FaithfulSMul`). Cayley's theorem is in `GroupTheory/Perm/Subgroup`.

`g • ·` is a bijection of `α` (inverse `g⁻¹ • ·`): `toPerm g`. The axioms `one_smul`, `mul_smul`
say exactly that `g ↦ toPerm g` is a hom `G →* Perm α`. It is injective when the action is
*faithful*: different elements act differently. Then `G` is isomorphic to its image, a group
of permutations: Cayley's theorem, for `G` acting on itself by left multiplication. -/

/-- Different elements act differently. -/
class FaithfulSMul (M : Type u) (α : Type v) [SMul M α] : Prop where
  eq_of_smul_eq_smul : ∀ {m₁ m₂ : M}, (∀ a : α, m₁ • a = m₂ • a) → m₁ = m₂

namespace MulAction

variable {G : Type u} {α : Type v} [Group G] [MulAction G α]

/-- `g`, seen as a permutation of `α`. -/
def toPerm (g : G) : Equiv.Perm α :=
  sorry

theorem toPerm_injective [FaithfulSMul G α] :
    Function.Injective (MulAction.toPerm : G → Equiv.Perm α) :=
  sorry

variable (G α)

/-- `toPerm` as a hom: `one_smul` and `mul_smul`, read as equations of permutations. -/
def toPermHom : G →* Equiv.Perm α :=
  sorry

theorem coe_toPermHom : (MulAction.toPermHom G α : G → Equiv.Perm α) = MulAction.toPerm :=
  sorry

end MulAction

/-! ### Examples -/

section Examples

variable {G : Type u} [Group G]

-- `G` acts on itself by left multiplication (Mathlib: `Monoid.toMulAction`)
instance Group.toMulAction : MulAction G G :=
  sorry

theorem smul_eq_mul (g x : G) : g • x = g * x :=
  sorry

-- the action on itself is faithful (Mathlib: for any `MulOneClass`)
instance : FaithfulSMul G G :=
  sorry

/-! #### Right multiplication, as a left action of `Gᵐᵒᵖ`

(Mathlib: `Mul.toSMulMulOpposite` in `…/Action/Defs.lean`, `Monoid.toOppositeMulAction` in
`…/Action/Opposite.lean`.) `op a • b = b * a`. Through
`MulAction.toPermHom Gᵐᵒᵖ G`, right translation becomes a hom, which is what
`Equiv.mulRight_mul`'s reversed order was asking for. -/

instance Mul.toSMulMulOpposite : SMul Gᵐᵒᵖ G :=
  sorry

theorem op_smul_eq_mul (a b : G) : MulOpposite.op a • b = b * a :=
  sorry

instance Monoid.toOppositeMulAction : MulAction Gᵐᵒᵖ G :=
  sorry

-- automorphisms act on `G` by evaluation (Mathlib: `MulAut.applyMulAction`)
instance MulAut.applyMulAction : MulAction (MulAut G) G :=
  sorry

theorem MulAut.smul_def (φ : MulAut G) (x : G) : φ • x = φ x :=
  sorry

end Examples

end My
