import Core.Basic.IsEmpty.Defs
import Core.Logic.Function

/-! # Types with a unique term

Mathlib: `Mathlib/Basic/Unique.lean`.

`Unique α`: `α` has exactly one term, `default`. A structure made a class (data, not a `Prop`),
extending `Inhabited`, so that `default` is the chosen term. `unique_iff_existsUnique` relates it
to `∃!`; a subsingleton with a term is `Unique` (`Unique.mk'`). -/

universe u v w

namespace My

structure Unique (α : Sort u) extends Inhabited α where
  uniq : ∀ a : α, a = default

attribute [class] Unique

-- (Mathlib: `∃! _ : α`; the `∃!` macro here needs a name)
theorem unique_iff_existsUnique (α : Sort u) : Nonempty (Unique α) ↔ ∃! _x : α, True :=
  sorry

theorem unique_subtype_iff_existsUnique {α : Sort u} (p : α → Prop) :
    Nonempty (Unique (Subtype p)) ↔ ∃! a, p a :=
  sorry

/-- A subsingleton with a term is `Unique`. Not an instance: search cannot invent the term. -/
abbrev uniqueOfSubsingleton {α : Sort u} [Subsingleton α] (a : α) : Unique α :=
  sorry

instance PUnit.instUnique : Unique PUnit.{u} :=
  sorry

theorem PUnit.default_eq_unit : (default : PUnit) = PUnit.unit :=
  sorry

@[instance_reducible]
def uniqueProp {p : Prop} (h : p) : Unique.{0} p :=
  sorry

instance : Unique True :=
  sorry

namespace Unique

section

variable {α : Sort u} [Unique α]

instance (priority := 100) [Unique α] : Inhabited α :=
  sorry

theorem eq_default (a : α) : a = default :=
  sorry

theorem default_eq (a : α) : default = a :=
  sorry

instance (priority := 100) instSubsingleton : Subsingleton α :=
  sorry

theorem forall_iff {p : α → Prop} : (∀ a, p a) ↔ p default :=
  sorry

theorem exists_iff {p : α → Prop} : Exists p ↔ p default :=
  sorry

end

variable {α : Sort u}

protected theorem subsingleton_unique' : ∀ h₁ h₂ : Unique α, h₁ = h₂ :=
  sorry

instance subsingleton_unique : Subsingleton (Unique α) :=
  sorry

/-- A subsingleton with a default term is `Unique`. Not an instance (a loop with
`Unique.instSubsingleton`). -/
abbrev mk' (α : Sort u) [h₁ : Inhabited α] [Subsingleton α] : Unique α :=
  sorry

end Unique

theorem nonempty_unique (α : Sort u) [Subsingleton α] [Nonempty α] : Nonempty (Unique α) :=
  sorry

theorem unique_iff_subsingleton_and_nonempty (α : Sort u) :
    Nonempty (Unique α) ↔ Subsingleton α ∧ Nonempty α :=
  sorry

theorem subsingleton_iff_isEmpty_or_unique (α : Sort u) :
    Subsingleton α ↔ IsEmpty α ∨ Nonempty (Unique α) :=
  sorry

section

variable {α : Sort u}

theorem Pi.default_def {β : α → Sort v} [∀ a, Inhabited (β a)] :
    @default (∀ a, β a) _ = λ a : α => @default (β a) _ :=
  sorry

theorem Pi.default_apply {β : α → Sort v} [∀ a, Inhabited (β a)] (a : α) :
    @default (∀ a, β a) _ a = default :=
  sorry

instance Pi.unique {β : α → Sort v} [∀ a, Unique (β a)] : Unique (∀ a, β a) :=
  sorry

instance Pi.uniqueOfIsEmpty [IsEmpty α] (β : α → Sort v) : Unique (∀ a, β a) :=
  sorry

theorem eq_const_of_subsingleton {β : Sort v} [Subsingleton α] (f : α → β) (a : α) :
    f = Function.const α (f a) :=
  sorry

theorem eq_const_of_unique {β : Sort v} [Unique α] (f : α → β) : f = Function.const α (f default) :=
  sorry

theorem heq_const_of_unique [Unique α] {β : α → Sort v} (f : ∀ a, β a) :
    HEq f (Function.const α (f default)) :=
  sorry

namespace Function

variable {β : Sort v} {f : α → β}

protected theorem Injective.subsingleton (hf : Function.Injective f) [Subsingleton β] :
    Subsingleton α :=
  sorry

protected theorem Surjective.subsingleton [Subsingleton α] (hf : Function.Surjective f) :
    Subsingleton β :=
  sorry

@[instance_reducible]
protected def Surjective.unique {α : Sort u} (f : α → β) (hf : Function.Surjective f)
    [Unique.{u} α] : Unique β :=
  sorry

@[instance_reducible]
protected def Injective.unique [Inhabited α] [Subsingleton β] (hf : Function.Injective f) :
    Unique α :=
  sorry

@[instance_reducible]
def Surjective.uniqueOfSurjectiveConst (α : Type u) {β : Type v} (b : β)
    (h : Function.Surjective (Function.const α b)) : Unique β :=
  sorry

end Function

end

section Pi

variable {ι : Sort u} {α : ι → Sort v}

/-- Given one value over a unique type, a dependent function. -/
def uniqueElim [Unique ι] (x : α (default : ι)) (i : ι) : α i :=
  sorry

theorem uniqueElim_default {_ : Unique ι} (x : α (default : ι)) : uniqueElim x (default : ι) = x :=
  sorry

theorem uniqueElim_const {β : Sort w} {_ : Unique ι} (x : β) (i : ι) :
    uniqueElim (α := λ _ => β) x i = x :=
  sorry

end Pi

theorem Unique.bijective {A : Sort u} {B : Sort v} [Unique A] [Unique B] {f : A → B} :
    Function.Bijective f :=
  sorry

namespace Option

theorem subsingleton_iff_isEmpty {α : Type u} : Subsingleton (Option α) ↔ IsEmpty α :=
  sorry

instance {α : Type u} [IsEmpty α] : Unique (Option α) :=
  sorry

end Option

section Subtype

variable {α : Sort u}

instance Unique.subtypeEq (y : α) : Unique { x // x = y } :=
  sorry

instance Unique.subtypeEq' (y : α) : Unique { x // y = x } :=
  sorry

theorem Subtype.coe_default_eq (y : α) : ↑(default : { x : α // x = y }) = y :=
  sorry

theorem Subtype.coe_default_eq' (y : α) : ↑(default : { x : α // y = x }) = y :=
  sorry

end Subtype

instance Fin.instUnique : Unique (Fin 1) :=
  sorry

end My
