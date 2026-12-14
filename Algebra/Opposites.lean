import Core.Logic.Equiv

/-! # The opposite type `αᵐᵒᵖ`

Mathlib: `Mathlib/Algebra/Opposites.lean`.

`αᵐᵒᵖ` is a copy of `α`: `op : α → αᵐᵒᵖ` and `unop : αᵐᵒᵖ → α` are inverse bijections. Its
point is the structure put on it (`Algebra/Group/Opposite`: the multiplication reversed).

Mathlib defines `MulOpposite α` as a `def` over a one-field structure, with `op` and `unop`
as `def`s; here it is the structure itself, with constructor `op` and field `unop` (not in
Mathlib). Not here: `AddOpposite` (⇒ `to_additive`), the instances (`Nontrivial`, `Unique`,
`DecidableEq`, …). -/

universe u

namespace My

structure MulOpposite (α : Type u) where op ::
  unop : α

postfix:max "ᵐᵒᵖ" => MulOpposite

namespace MulOpposite

variable {α : Type u}

theorem unop_op (x : α) : unop (op x) = x :=
  sorry

theorem op_unop (x : αᵐᵒᵖ) : op (unop x) = x :=
  sorry

theorem op_injective : Function.Injective (op : α → αᵐᵒᵖ) :=
  sorry

theorem unop_injective : Function.Injective (unop : αᵐᵒᵖ → α) :=
  sorry

theorem op_inj {x y : α} : op x = op y ↔ x = y :=
  sorry

theorem unop_inj {x y : αᵐᵒᵖ} : unop x = unop y ↔ x = y :=
  sorry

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

instance instSubsingleton [Subsingleton α] : Subsingleton αᵐᵒᵖ :=
  sorry

end MulOpposite

end My
