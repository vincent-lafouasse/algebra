import Core.Data.Set

/-! # Pairwise relations

Mathlib: `Mathlib/Logic/Pairwise.lean`.

`Pairwise r`: `r i j` for all distinct `i` and `j`. `s.Pairwise r`: the same for distinct elements
of the set `s`. Mathlib writes `r on f` for `λ x y => r (f x) (f y)`; here it is spelled out.

`pairwise_def` and `Set.pairwise_def` are the interface (not in Mathlib, where the definitions
unfold by `Iff.rfl`). Not here: the `Fin.succ` lemmas, `Subsingleton.pairwise`. -/

universe u v

namespace My

variable {α : Type u} {β : Type v} {r p : α → α → Prop}

def Pairwise (r : α → α → Prop) : Prop :=
  sorry

theorem pairwise_def : Pairwise r ↔ ∀ ⦃i j⦄, i ≠ j → r i j :=
  sorry

theorem Pairwise.mono (hr : Pairwise r) (h : ∀ ⦃i j⦄, r i j → p i j) : Pairwise p :=
  sorry

protected theorem Pairwise.eq {a b : α} (h : Pairwise r) : ¬r a b → a = b :=
  sorry

theorem Function.injective_iff_pairwise_ne {f : β → α} :
    Function.Injective f ↔ Pairwise (λ x y => f x ≠ f y) :=
  sorry

theorem Pairwise.comp_of_injective (hr : Pairwise r) {f : β → α} (hf : Function.Injective f) :
    Pairwise (λ x y => r (f x) (f y)) :=
  sorry

namespace Set

-- `r` holds between any two *distinct* elements of `s`
protected def Pairwise (s : Set α) (r : α → α → Prop) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → x ≠ y → r x y

-- (not in Mathlib, where `Set.Pairwise` unfolds by `Iff.rfl`)
theorem pairwise_def {s : Set α} {r : α → α → Prop} :
    s.Pairwise r ↔ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → x ≠ y → r x y :=
  Iff.rfl

theorem pairwise_of_forall (s : Set α) (r : α → α → Prop) (h : ∀ a b, r a b) : s.Pairwise r :=
  sorry

theorem Pairwise.imp {s : Set α} (h : s.Pairwise r) (hpq : ∀ ⦃a b : α⦄, r a b → p a b) :
    s.Pairwise p :=
  sorry

protected theorem Pairwise.eq {s : Set α} {a b : α} (hs : s.Pairwise r) (ha : a ∈ s) (hb : b ∈ s)
    (h : ¬r a b) : a = b :=
  sorry

end Set

theorem Pairwise.set_pairwise (h : Pairwise r) (s : Set α) : s.Pairwise r :=
  sorry

end My
