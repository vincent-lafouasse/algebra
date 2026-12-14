import Core.Order.CompleteLattice.Defs
import Core.Order.BooleanAlgebra.Defs

/-! # Sets form a complete lattice and a Boolean algebra

Mathlib: `Mathlib/Order/BooleanAlgebra/Set.lean` (`⊔` is `∪`, `⊓` is `∩`, complements),
`Mathlib/Order/SetNotation.lean` (`⋃₀`, `⋂₀`), `Mathlib/Data/Set/Lattice/` (unions and
intersections of families).

`⊔`, `⊓`, `⊤`, `⊥` on sets are `∪`, `∩`, `univ`, `∅`: the `_eq_` lemmas below translate. A
family of sets `S : Set (Set α)` has a union `⋃₀ S` (`sUnion`, equal to `sSup S`) and an
intersection `⋂₀ S` (`sInter`, equal to `sInf S`). With complements `sᶜ` it is also a Boolean algebra
(Mathlib: a complete Boolean algebra, both at once). -/

universe u

namespace My

namespace Set

variable {α : Type u}

instance : Max (Set α) where
  max := (· ∪ ·)

instance : Min (Set α) where
  min := (· ∩ ·)

instance : Top (Set α) where
  top := Set.univ

instance : Bot (Set α) where
  bot := ∅

instance : SupSet (Set α) where
  sSup S := {x | ∃ s ∈ S, x ∈ s}

instance : InfSet (Set α) where
  sInf S := {x | ∀ s ∈ S, x ∈ s}

theorem sup_eq_union {s t : Set α} : s ⊔ t = s ∪ t :=
  rfl

theorem inf_eq_inter {s t : Set α} : s ⊓ t = s ∩ t :=
  rfl

theorem top_eq_univ : (⊤ : Set α) = univ :=
  rfl

theorem bot_eq_empty : (⊥ : Set α) = ∅ :=
  rfl

theorem mem_sSup {S : Set (Set α)} {x : α} : x ∈ sSup S ↔ ∃ s ∈ S, x ∈ s :=
  Iff.rfl

theorem mem_sInf {S : Set (Set α)} {x : α} : x ∈ sInf S ↔ ∀ s ∈ S, x ∈ s :=
  Iff.rfl

/-! ### `⋃₀` and `⋂₀`

Mathlib: `Mathlib/Order/SetNotation.lean`. The names under which topology states its axioms. -/

def sUnion (S : Set (Set α)) : Set α :=
  sSup S

def sInter (S : Set (Set α)) : Set α :=
  sInf S

/-- `⋃₀ S`: the union of a family of sets -/
prefix:110 "⋃₀ " => sUnion

/-- `⋂₀ S`: the intersection of a family of sets -/
prefix:110 "⋂₀ " => sInter

theorem mem_sUnion {x : α} {S : Set (Set α)} : x ∈ ⋃₀ S ↔ ∃ t ∈ S, x ∈ t :=
  Iff.rfl

theorem mem_sInter {x : α} {S : Set (Set α)} : x ∈ ⋂₀ S ↔ ∀ t ∈ S, x ∈ t :=
  Iff.rfl

theorem sSup_eq_sUnion (S : Set (Set α)) : sSup S = ⋃₀ S :=
  rfl

theorem sInf_eq_sInter (S : Set (Set α)) : sInf S = ⋂₀ S :=
  rfl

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

instance : OrderTop (Set α) where
  le_top _ _ _ := trivial

instance : OrderBot (Set α) where
  bot_le _ _ hs := False.elim hs

instance : CompleteLattice (Set α) where
  le_sSup S s hS x hs := by exists s
  sSup_le S s h x := λ ⟨u, ⟨huS, hxu⟩⟩ => (h u huS) hxu
  sInf_le S s hS x hinf := by
    apply hinf; exact hS
  le_sInf S s h x hs u hS :=
    have h := h u hS
    h hs

instance : DistribLattice (Set α) where
  le_sup_inf _ _ _ _ := λ ⟨hst, hsu⟩ =>
    match hst, hsu with
    | .inl hs, _ => Or.inl hs
    | _, .inl hs => Or.inl hs
    | .inr ht, .inr hu => Or.inr ⟨ht, hu⟩

/-! ### Complements -/

instance : Compl (Set α) where
  compl s := {x | x ∉ s}

instance : BooleanAlgebra (Set α) where
  inf_compl_le_bot _ _ := λ ⟨h, hc⟩ => hc h
  top_le_sup_compl s x _ := Classical.em (x ∈ s)
  sdiff_eq _ _ := rfl

theorem compl_def (s : Set α) : sᶜ = {x | x ∉ s} :=
  rfl

-- the interface (Mathlib: `Mathlib/Data/Set/Operations.lean`)
theorem mem_compl_iff (s : Set α) (x : α) : x ∈ sᶜ ↔ x ∉ s :=
  Iff.rfl

theorem mem_compl {s : Set α} {x : α} (h : x ∉ s) : x ∈ sᶜ :=
  h

theorem notMem_compl_iff {s : Set α} {x : α} : x ∉ sᶜ ↔ x ∈ s :=
  Iff.intro Classical.byContradiction λ h hc => hc h

theorem compl_involutive : Function.Involutive (compl : Set α → Set α) := λ _s =>
  Set.ext λ _x => notMem_compl_iff

theorem compl_injective : Function.Injective (compl : Set α → Set α) :=
  Function.Involutive.injective compl_involutive

theorem inter_compl_self (s : Set α) : s ∩ sᶜ = ∅ :=
  Subset.antisymm (λ _ ⟨h, hc⟩ => hc h) <| empty_subset (s ∩ sᶜ)

theorem compl_inter_self (s : Set α) : sᶜ ∩ s = ∅ := by
  rw [inter_comm]
  exact inter_compl_self s

theorem compl_empty : (∅ : Set α)ᶜ = univ :=
  Subset.antisymm (subset_univ ∅ᶜ) λ x _ h => (mem_empty_iff_false x).mp h

theorem compl_univ : (univ : Set α)ᶜ = ∅ := by
  have h : (∅ : Set α)ᶜᶜ = univᶜ := congrArg compl compl_empty
  rw [compl_involutive ∅] at h
  exact Eq.symm h

-- De Morgan, for sets
theorem compl_union (s t : Set α) : (s ∪ t)ᶜ = sᶜ ∩ tᶜ := by
  rw [← @inf_eq_inter]
  rw [← @sup_eq_union]
  exact compl_sup

theorem compl_inter (s t : Set α) : (s ∩ t)ᶜ = sᶜ ∪ tᶜ := by
  rw [← @inf_eq_inter]
  rw [← @sup_eq_union]
  exact compl_inf

end Set

end My
