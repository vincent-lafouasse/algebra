import Core.Order.CompleteLattice.Defs
import Core.Order.SetNotation
import Core.Order.BooleanAlgebra.Defs

/-! # Sets form a complete lattice

Mathlib: `Mathlib/Data/Set/Basic.lean` (`sup_eq_union`, …), `Mathlib/Data/Set/BooleanAlgebra.lean`
(the complete lattice). Mathlib gets every order instance on sets from one `BooleanAlgebra`
(`Order/BooleanAlgebra/Set`) and one `CompleteAtomicBooleanAlgebra`; here they come in layers,
and the Boolean algebra is in `Order/BooleanAlgebra/Set`. `⋃₀`, `⋂₀`, `sSup`, `sInf` on sets are in
`Order/SetNotation`.

`⊔`, `⊓`, `⊤`, `⊥` on sets are `∪`, `∩`, `univ`, `∅`: the `_eq_` lemmas below translate. -/

universe u

namespace My

namespace Set

variable {α : Type u}

-- (Mathlib: `Data/Set/Defs.lean`)
instance : Max (Set α) where
  max := (· ∪ ·)

-- (Mathlib: `Data/Set/Defs.lean`)
instance : Min (Set α) where
  min := (· ∩ ·)

-- (Mathlib: from `Set.instBooleanAlgebra`, `Order/BooleanAlgebra/Set.lean`)
instance : Top (Set α) where
  top := Set.univ

-- (Mathlib: from `Set.instBooleanAlgebra`, `Order/BooleanAlgebra/Set.lean`)
instance : Bot (Set α) where
  bot := ∅

-- (Mathlib: `Data/Set/Basic.lean`)
theorem sup_eq_union {s t : Set α} : s ⊔ t = s ∪ t :=
  rfl

-- (Mathlib: `Data/Set/Basic.lean`)
theorem inf_eq_inter {s t : Set α} : s ⊓ t = s ∩ t :=
  rfl

-- (Mathlib: `Data/Set/Basic.lean`)
theorem top_eq_univ : (⊤ : Set α) = univ :=
  rfl

-- (Mathlib: `Data/Set/Basic.lean`)
theorem bot_eq_empty : (⊥ : Set α) = ∅ :=
  rfl

-- (Mathlib: from `Set.instBooleanAlgebra`, `Order/BooleanAlgebra/Set.lean`)
instance : Lattice (Set α) where
  le_sup_left _ _ _ hs := Or.inl hs
  le_sup_right _ _ _ ht := Or.inr ht
  inf_le_left _ _ _ hx := hx.left
  inf_le_right _ _ _ hx := hx.right
  sup_le _ _ _ hsu htu _ h_union :=
    match h_union with
    | .inr ht => htu ht
    | .inl hs => hsu hs
  le_inf _ _ _ hst hsu _ hs := And.intro (hst hs) (hsu hs)

-- (Mathlib: from `Set.instBooleanAlgebra`, `Order/BooleanAlgebra/Set.lean`)
instance : OrderTop (Set α) where
  le_top _ _ _ := trivial

-- (Mathlib: from `Set.instBooleanAlgebra`, `Order/BooleanAlgebra/Set.lean`)
instance : OrderBot (Set α) where
  bot_le _ _ hs := False.elim hs

-- (Mathlib: from `Set.instCompleteAtomicBooleanAlgebra`, `Data/Set/BooleanAlgebra.lean`)
instance : CompleteLattice (Set α) where
  isLUB_sSup := sorry
  isGLB_sInf := sorry

-- (Mathlib: from `Set.instBooleanAlgebra`, `Order/BooleanAlgebra/Set.lean`)
instance : DistribLattice (Set α) where
  le_sup_inf _ _ _ _ := λ ⟨hst, hsu⟩ =>
    match hst, hsu with
    | .inl hs, _ => Or.inl hs
    | _, .inl hs => Or.inl hs
    | .inr ht, .inr hu => Or.inr ⟨ht, hu⟩

end Set

end My
