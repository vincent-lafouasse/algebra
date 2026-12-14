import Core.Data.Set.Lattice

/-! # Sets form a Boolean algebra

Mathlib: `Mathlib/Order/BooleanAlgebra/Set.lean`.

The complement `sᶜ` (defined in `Data/Set`) makes `Set α` a Boolean algebra; the lemmas below
are the general Boolean-algebra ones read on sets. -/

universe u

namespace My

namespace Set

variable {α : Type u}

instance : BooleanAlgebra (Set α) where
  inf_compl_le_bot _ _ := λ ⟨h, hc⟩ => hc h
  top_le_sup_compl s x _ := Classical.em (x ∈ s)
  sdiff_eq _ _ := rfl

theorem compl_def (s : Set α) : sᶜ = {x | x ∉ s} :=
  rfl

theorem mem_compl {s : Set α} {x : α} (h : x ∉ s) : x ∈ sᶜ :=
  h

theorem notMem_compl_iff {s : Set α} {x : α} : x ∉ sᶜ ↔ x ∈ s :=
  Iff.intro Classical.byContradiction λ h hc => hc h

theorem inter_compl_self (s : Set α) : s ∩ sᶜ = ∅ :=
  inf_compl_eq_bot

theorem compl_inter_self (s : Set α) : sᶜ ∩ s = ∅ :=
  compl_inf_eq_bot

theorem compl_empty : (∅ : Set α)ᶜ = univ :=
  compl_bot

theorem compl_univ : (univ : Set α)ᶜ = ∅ :=
  compl_top

-- De Morgan, for sets
theorem compl_union (s t : Set α) : (s ∪ t)ᶜ = sᶜ ∩ tᶜ :=
  compl_sup

theorem compl_inter (s t : Set α) : (s ∩ t)ᶜ = sᶜ ∪ tᶜ :=
  compl_inf

end Set

end My
