import Core.Logic.Equiv
import Core.Basic.Nontrivial.Defs
import Core.Basic.Unique

/-! # The opposite type `αᵐᵒᵖ`

Mathlib: `Mathlib/Algebra/Opposites.lean`.

`αᵐᵒᵖ` is a copy of `α`: `op : α → αᵐᵒᵖ` and `unop : αᵐᵒᵖ → α` are inverse bijections. Its
point is the structure put on it: here `*` reversed (`op x * op y = op (y * x)`), `1` and `⁻¹`
carried over; the group structure is in `Algebra/Group/Opposite`.

Mathlib defines `MulOpposite α` as a `def` over a one-field structure, with `op` and `unop`
as `def`s; here it is the structure itself, with constructor `op` and field `unop` (not in
Mathlib). Not here: `AddOpposite` (⇒ `to_additive`), the additive instances (`Zero`, `Add`,
`Sub`, `Neg`, …) and `SMul`. -/

universe u

namespace My

structure MulOpposite (α : Type u) where op ::
  unop : α

postfix:max "ᵐᵒᵖ" => MulOpposite

namespace MulOpposite

variable {α : Type u}

theorem unop_op (x : α) : unop (op x) = x :=
  rfl

theorem op_unop (x : αᵐᵒᵖ) : op (unop x) = x :=
  rfl

theorem op_injective : Function.Injective (op : α → αᵐᵒᵖ) := λ _ _ he => congrArg unop he

theorem unop_injective : Function.Injective (unop : αᵐᵒᵖ → α) := λ _ _ he => congrArg op he

theorem op_inj {x y : α} : op x = op y ↔ x = y := by
  apply Iff.intro
  case mp =>
    intro h; exact congrArg unop h
  case mpr =>
    intro h; exact congrArg op h

theorem unop_inj {x y : αᵐᵒᵖ} : unop x = unop y ↔ x = y := by
  apply Iff.intro
  case mp =>
    intro h; exact congrArg op h
  case mpr =>
    intro h; exact congrArg unop h

/-- `op`, as a bijection. -/
def opEquiv : α ≃ αᵐᵒᵖ :=
  sorry

theorem op_comp_unop : (op : α → αᵐᵒᵖ) ∘ unop = id :=
  sorry

theorem unop_comp_op : (unop : αᵐᵒᵖ → α) ∘ op = id :=
  sorry

theorem op_bijective : Function.Bijective (op : α → αᵐᵒᵖ) :=
  sorry

theorem unop_bijective : Function.Bijective (unop : αᵐᵒᵖ → α) :=
  sorry

theorem op_surjective : Function.Surjective (op : α → αᵐᵒᵖ) :=
  sorry

theorem unop_surjective : Function.Surjective (unop : αᵐᵒᵖ → α) :=
  sorry

-- a statement about every element of `αᵐᵒᵖ` is one about every `op a`
theorem «forall» {p : αᵐᵒᵖ → Prop} : (∀ a, p a) ↔ ∀ a, p (op a) :=
  sorry

theorem «exists» {p : αᵐᵒᵖ → Prop} : (∃ a, p a) ↔ ∃ a, p (op a) :=
  sorry

instance instNontrivial [Nontrivial α] : Nontrivial αᵐᵒᵖ :=
  sorry

instance instInhabited [Inhabited α] : Inhabited αᵐᵒᵖ :=
  sorry

instance instSubsingleton [Subsingleton α] : Subsingleton αᵐᵒᵖ :=
  sorry

instance instUnique [Unique α] : Unique αᵐᵒᵖ :=
  sorry

instance instIsEmpty [IsEmpty α] : IsEmpty αᵐᵒᵖ :=
  sorry

instance instDecidableEq [DecidableEq α] : DecidableEq αᵐᵒᵖ :=
  sorry

instance instOne [One α] : One αᵐᵒᵖ :=
  sorry

-- the multiplication reversed
instance instMul [Mul α] : Mul αᵐᵒᵖ :=
  sorry

instance instInv [Inv α] : Inv αᵐᵒᵖ :=
  sorry

theorem op_one [One α] : op (1 : α) = 1 :=
  sorry

theorem unop_one [One α] : unop (1 : αᵐᵒᵖ) = 1 :=
  sorry

theorem op_mul [Mul α] (x y : α) : op (x * y) = op y * op x :=
  sorry

theorem unop_mul [Mul α] (x y : αᵐᵒᵖ) : unop (x * y) = unop y * unop x :=
  sorry

theorem op_inv [Inv α] (x : α) : op x⁻¹ = (op x)⁻¹ :=
  sorry

theorem unop_inv [Inv α] (x : αᵐᵒᵖ) : unop x⁻¹ = (unop x)⁻¹ :=
  sorry

theorem unop_eq_one_iff [One α] (a : αᵐᵒᵖ) : a.unop = 1 ↔ a = 1 :=
  sorry

theorem op_eq_one_iff [One α] (a : α) : op a = 1 ↔ a = 1 :=
  sorry

end MulOpposite

end My
