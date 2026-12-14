import Core.Data.Set
import Core.Data.Nat.Notation
import Core.Logic.Function

/-! # Pairwise relations

Mathlib: `Mathlib/Logic/Pairwise.lean`.

`Pairwise r`: `r i j` for all distinct `i` and `j`. `s.Pairwise r`: the same for distinct elements
of the set `s`. Mathlib writes `r on f` for `λ x y => r (f x) (f y)`; here it is spelled out.

`pairwise_def` and `Set.pairwise_def` are the interface (not in Mathlib, where the definitions
unfold by `Iff.rfl`). -/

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

protected theorem Subsingleton.pairwise [Subsingleton α] : Pairwise r :=
  sorry

theorem Function.injective_iff_pairwise_ne {f : β → α} :
    Function.Injective f ↔ Pairwise (λ x y => f x ≠ f y) :=
  sorry

theorem Pairwise.comp_of_injective (hr : Pairwise r) {f : β → α} (hf : Function.Injective f) :
    Pairwise (λ x y => r (f x) (f y)) :=
  sorry

theorem Pairwise.of_comp_of_surjective {f : β → α} (hr : Pairwise (λ x y => r (f x) (f y)))
    (hf : Function.Surjective f) : Pairwise r :=
  sorry

theorem Function.Bijective.pairwise_comp_iff {f : β → α} (hf : Function.Bijective f) :
    Pairwise (λ x y => r (f x) (f y)) ↔ Pairwise r :=
  sorry

-- `Pairwise` on `Fin (n + 1)`: the pairs through `0`, and the rest shifted down
theorem pairwise_fin_succ_iff {n : ℕ} {R : Fin n.succ → Fin n.succ → Prop} :
    Pairwise R ↔
      (∀ i, R (Fin.succ i) 0) ∧
        (∀ j, R 0 (Fin.succ j)) ∧ Pairwise (λ i j => R (Fin.succ i) (Fin.succ j)) :=
  sorry

theorem pairwise_fin_succ_iff_of_isSymm {n : ℕ} {R : Fin n.succ → Fin n.succ → Prop} [Std.Symm R] :
    Pairwise R ↔ (∀ j, R 0 (Fin.succ j)) ∧ Pairwise (λ i j => R (Fin.succ i) (Fin.succ j)) :=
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

theorem Pairwise.imp_on {s : Set α} (h : s.Pairwise r)
    (hrp : s.Pairwise λ ⦃a b : α⦄ => r a b → p a b) : s.Pairwise p :=
  sorry

theorem Pairwise.imp {s : Set α} (h : s.Pairwise r) (hpq : ∀ ⦃a b : α⦄, r a b → p a b) :
    s.Pairwise p :=
  sorry

protected theorem Pairwise.eq {s : Set α} {a b : α} (hs : s.Pairwise r) (ha : a ∈ s) (hb : b ∈ s)
    (h : ¬r a b) : a = b :=
  sorry

-- for a reflexive `r`, distinctness can be dropped
theorem pairwise_iff_of_refl {s : Set α} [Std.Refl r] :
    s.Pairwise r ↔ ∀ ⦃a⦄, a ∈ s → ∀ ⦃b⦄, b ∈ s → r a b :=
  sorry

theorem Pairwise.of_forall₂ {s : Set α} (h : ∀ ⦃a⦄, a ∈ s → ∀ ⦃b⦄, b ∈ s → r a b) : s.Pairwise r :=
  sorry

theorem Pairwise.on_injective {ι : Type v} {s : Set α} {f : ι → α} (hs : s.Pairwise r)
    (hf : Function.Injective f) (hfs : ∀ x, f x ∈ s) : My.Pairwise (λ x y => r (f x) (f y)) :=
  sorry

end Set

theorem Pairwise.set_pairwise (h : Pairwise r) (s : Set α) : s.Pairwise r :=
  sorry

end My
