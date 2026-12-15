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

theorem op_inj {x y : α} : op x = op y ↔ x = y :=
  Iff.intro (congrArg unop) (congrArg op)

theorem unop_inj {x y : αᵐᵒᵖ} : unop x = unop y ↔ x = y :=
  Iff.intro (congrArg op) (congrArg unop)

def opEquiv : α ≃ αᵐᵒᵖ where
  toFun := op
  invFun := unop
  left_inv := unop_op
  right_inv := op_unop

theorem op_comp_unop : (op : α → αᵐᵒᵖ) ∘ unop = id :=
  rfl

theorem unop_comp_op : (unop : αᵐᵒᵖ → α) ∘ op = id :=
  rfl

theorem op_surjective : Function.Surjective (op : α → αᵐᵒᵖ) :=
  Function.LeftInverse.surjective op_unop

theorem unop_surjective : Function.Surjective (unop : αᵐᵒᵖ → α) :=
  Function.LeftInverse.surjective unop_op

theorem op_bijective : Function.Bijective (op : α → αᵐᵒᵖ) :=
  ⟨op_injective, op_surjective⟩

theorem unop_bijective : Function.Bijective (unop : αᵐᵒᵖ → α) :=
  ⟨unop_injective, unop_surjective⟩

-- a statement about every element of `αᵐᵒᵖ` is one about every `op a`
theorem «forall» {p : αᵐᵒᵖ → Prop} : (∀ a : αᵐᵒᵖ, p a) ↔ ∀ a : α, p (op a) :=
  Iff.intro (λ h a => h (op a)) (λ h a => h (unop a))

theorem «exists» {p : αᵐᵒᵖ → Prop} : (∃ a : αᵐᵒᵖ, p a) ↔ ∃ a : α, p (op a) :=
  Iff.intro (λ ⟨a, ha⟩ => ⟨unop a, ha⟩) (λ ⟨a, ha⟩ => ⟨op a, ha⟩)

instance instNontrivial [Nontrivial α] : Nontrivial αᵐᵒᵖ :=
  let ⟨x, y, he⟩ := ‹Nontrivial α›
  have he' := λ h => he (op_inj.mp h)
  ⟨op x, op y, he'⟩

instance instInhabited [Inhabited α] : Inhabited αᵐᵒᵖ :=
  let ⟨x⟩ := ‹Inhabited α›
  Inhabited.mk (op x)

instance instSubsingleton [Subsingleton α] : Subsingleton αᵐᵒᵖ :=
  let ⟨h⟩ := ‹Subsingleton α›
  Subsingleton.intro λ x y => unop_inj.mp (h (unop x) (unop y))

instance instUnique [Unique α] : Unique αᵐᵒᵖ :=
  let ⟨⟨dflt⟩, h⟩ := ‹Unique α›
  Unique.mk ⟨op dflt⟩ λ x => unop_inj.mp (h (unop x))

instance instIsEmpty [IsEmpty α] : IsEmpty αᵐᵒᵖ :=
  let ⟨h⟩ := ‹IsEmpty α›
  IsEmpty.mk λ x => h (unop x)

instance instDecidableEq [DecidableEq α] : DecidableEq αᵐᵒᵖ := by
  intro x y
  have ⟨b, r⟩ := ‹DecidableEq α› (unop x) (unop y)
  apply Decidable.intro b
  rw [unop_inj] at r
  exact r

instance instOne [One α] : One αᵐᵒᵖ where
  one := op (1 : α)

-- the multiplication reversed
instance instMul [Mul α] : Mul αᵐᵒᵖ where
  mul x y := op (unop y * unop x)

instance instInv [Inv α] : Inv αᵐᵒᵖ where
  inv x := op (unop x)⁻¹

theorem op_one [One α] : op (1 : α) = 1 :=
  rfl

theorem unop_one [One α] : unop (1 : αᵐᵒᵖ) = 1 :=
  rfl

theorem op_mul [Mul α] (x y : α) : op (x * y) = op y * op x :=
  rfl

theorem unop_mul [Mul α] (x y : αᵐᵒᵖ) : unop (x * y) = unop y * unop x :=
  rfl

theorem op_inv [Inv α] (x : α) : op x⁻¹ = (op x)⁻¹ :=
  rfl

theorem unop_inv [Inv α] (x : αᵐᵒᵖ) : unop x⁻¹ = (unop x)⁻¹ :=
  rfl

theorem unop_eq_one_iff [One α] (a : αᵐᵒᵖ) : a.unop = 1 ↔ a = 1 :=
  unop_inj

theorem op_eq_one_iff [One α] (a : α) : op a = 1 ↔ a = 1 :=
  op_inj

end MulOpposite

end My
