import Base

/-! # Empty types

Mathlib: `Mathlib/Basic/IsEmpty/Defs.lean`.

`IsEmpty α`: `α` has no elements. A `Prop`-valued class, so `False`, `Fin 0` and products,
sums, subtypes built from empty types all carry it by instance. `isEmptyElim` eliminates out of
an empty type into anything. -/

universe u v

namespace My

variable {α : Sort u} {β : Sort v}

class IsEmpty (α : Sort u) : Prop where
  protected false : α → False

instance Empty.instIsEmpty : IsEmpty Empty :=
  sorry

instance PEmpty.instIsEmpty : IsEmpty PEmpty :=
  sorry

instance : IsEmpty False :=
  sorry

instance Fin.isEmpty : IsEmpty (Fin 0) :=
  sorry

instance Fin.isEmpty' : IsEmpty (Fin Nat.zero) :=
  sorry

protected theorem Function.isEmpty [IsEmpty β] (f : α → β) : IsEmpty α :=
  sorry

theorem Function.Surjective.isEmpty [IsEmpty α] {f : α → β} (hf : Function.Surjective f) :
    IsEmpty β :=
  sorry

instance {p : α → Sort v} [∀ x, IsEmpty (p x)] [h : Nonempty α] : IsEmpty (∀ x, p x) :=
  sorry

instance PProd.isEmpty_left [IsEmpty α] : IsEmpty (PProd α β) :=
  sorry

instance PProd.isEmpty_right [IsEmpty β] : IsEmpty (PProd α β) :=
  sorry

instance Prod.isEmpty_left {α : Type u} {β : Type v} [IsEmpty α] : IsEmpty (α × β) :=
  sorry

instance Prod.isEmpty_right {α : Type u} {β : Type v} [IsEmpty β] : IsEmpty (α × β) :=
  sorry

instance Quot.instIsEmpty [IsEmpty α] {r : α → α → Prop} : IsEmpty (Quot r) :=
  sorry

instance Quotient.instIsEmpty [IsEmpty α] {s : Setoid α} : IsEmpty (Quotient s) :=
  sorry

instance [IsEmpty α] [IsEmpty β] : IsEmpty (α ⊕' β) :=
  sorry

instance instIsEmptySum {α : Type u} {β : Type v} [IsEmpty α] [IsEmpty β] : IsEmpty (α ⊕ β) :=
  sorry

-- subtypes of an empty type are empty
instance [IsEmpty α] (p : α → Prop) : IsEmpty (Subtype p) :=
  sorry

theorem Subtype.isEmpty_of_false {p : α → Prop} (hp : ∀ a, ¬p a) : IsEmpty (Subtype p) :=
  sorry

instance Subtype.isEmpty_false : IsEmpty { _a : α // False } :=
  sorry

instance Sigma.isEmpty_left {α : Type u} [IsEmpty α] {E : α → Type v} : IsEmpty (Sigma E) :=
  sorry

instance Sigma.isEmpty_fibers {α : Type u} {E : α → Type v} [∀ a, IsEmpty (E a)] :
    IsEmpty (Sigma E) :=
  sorry

/-- Eliminate out of an empty type, without projection notation. -/
@[elab_as_elim]
def isEmptyElim [IsEmpty α] {p : α → Sort v} (a : α) : p a :=
  sorry

theorem isEmpty_iff : IsEmpty α ↔ α → False :=
  sorry

namespace IsEmpty

/-- Eliminate out of an empty type, with projection notation. -/
@[elab_as_elim]
protected def elim (_ : IsEmpty α) {p : α → Sort v} (a : α) : p a :=
  sorry

/-- `IsEmpty.elim` with a non-dependent target. -/
protected def elim' (h : IsEmpty α) (a : α) : β :=
  sorry

protected theorem prop_iff {p : Prop} : IsEmpty p ↔ ¬p :=
  sorry

variable [IsEmpty α]

theorem forall_iff {p : α → Prop} : (∀ a, p a) ↔ True :=
  sorry

theorem exists_iff {p : α → Prop} : (∃ a, p a) ↔ False :=
  sorry

protected instance (priority := 100) subsingleton : Subsingleton α :=
  sorry

protected theorem congr_fun (f g : α → β) : f = g :=
  sorry

end IsEmpty

theorem Fin.isEmpty_iff {k : Nat} : IsEmpty (Fin k) ↔ k = 0 :=
  sorry

end My
