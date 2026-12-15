import Core.Order.CompleteLattice.Defs

/-! # Indexed suprema and infima in complete lattices

Mathlib: `Mathlib/Order/CompleteLattice/Basic.lean`.

`⨆ i, f i` is the least upper bound of the values of `f : ι → α`, `⨅ i, f i` the greatest lower
bound: `le_iSup` and `iSup_le` (with `iSup_le_iff`) are the interface, as `le_sSup` and `sSup_le`
are for `sSup`. Here both halves of each dual pair are spelled out.

Not here yet: the bounded forms `⨆ i ∈ s, f i` (`biSup_*`, `iSup_le_iSup_of_subset`), `⊥`/`⊤`
and `Prop`-indexed families (`iSup_const`, `iSup_and`, `iSup_exists`), images and ranges
(`iSup_range`, `sSup_image`), and the `OrderDual`, `Pi`, `Prop` instances. -/

universe u v w

namespace My

variable {α : Type u} {ι : Sort v} {ι' : Sort w}

section SupSet

variable [SupSet α] {f g : ι → α}

theorem sSup_range : sSup (Set.range f) = iSup f :=
  sorry

theorem iSup_congr (h : ∀ i, f i = g i) : ⨆ i, f i = ⨆ i, g i :=
  sorry

end SupSet

section InfSet

variable [InfSet α] {f g : ι → α}

theorem sInf_range : sInf (Set.range f) = iInf f :=
  sorry

theorem iInf_congr (h : ∀ i, f i = g i) : ⨅ i, f i = ⨅ i, g i :=
  sorry

end InfSet

section CompleteLattice

variable [CompleteLattice α] {f g s : ι → α} {a : α}

/-! ### The interface -/

theorem le_iSup (f : ι → α) (i : ι) : f i ≤ iSup f :=
  sorry

theorem iInf_le (f : ι → α) (i : ι) : iInf f ≤ f i :=
  sorry

theorem isLUB_iSup : IsLUB (Set.range f) (⨆ j, f j) :=
  sorry

theorem isGLB_iInf : IsGLB (Set.range f) (⨅ j, f j) :=
  sorry

theorem le_iSup_of_le (i : ι) (h : a ≤ f i) : a ≤ iSup f :=
  sorry

theorem iInf_le_of_le (i : ι) (h : f i ≤ a) : iInf f ≤ a :=
  sorry

theorem iSup_le (h : ∀ i, f i ≤ a) : iSup f ≤ a :=
  sorry

theorem le_iInf (h : ∀ i, a ≤ f i) : a ≤ iInf f :=
  sorry

theorem iSup_le_iff : iSup f ≤ a ↔ ∀ i, f i ≤ a :=
  sorry

theorem le_iInf_iff : a ≤ iInf f ↔ ∀ i, a ≤ f i :=
  sorry

/-! ### Monotonicity -/

theorem iSup_mono (h : ∀ i, f i ≤ g i) : iSup f ≤ iSup g :=
  sorry

theorem iInf_mono (h : ∀ i, f i ≤ g i) : iInf f ≤ iInf g :=
  sorry

-- a subfamily has a smaller supremum
theorem iSup_comp_le (f : ι' → α) (g : ι → ι') : ⨆ x, f (g x) ≤ ⨆ y, f y :=
  sorry

theorem le_iInf_comp (f : ι' → α) (g : ι → ι') : ⨅ y, f y ≤ ⨅ x, f (g x) :=
  sorry

/-! ### Rearranging -/

-- (Mathlib writes `⨆ (i) (j), f i j`; the binders here take no parentheses without a type)
theorem iSup_comm {f : ι → ι' → α} : ⨆ i j, f i j = ⨆ j i, f i j :=
  sorry

theorem iInf_comm {f : ι → ι' → α} : ⨅ i j, f i j = ⨅ j i, f i j :=
  sorry

theorem iSup_sup_eq : ⨆ x, f x ⊔ g x = (⨆ x, f x) ⊔ ⨆ x, g x :=
  sorry

theorem iInf_inf_eq : ⨅ x, f x ⊓ g x = (⨅ x, f x) ⊓ ⨅ x, g x :=
  sorry

theorem iSup_eq_bot : iSup s = ⊥ ↔ ∀ i, s i = ⊥ :=
  sorry

theorem iInf_eq_top : iInf s = ⊤ ↔ ∀ i, s i = ⊤ :=
  sorry

end CompleteLattice

end My
