import Core.Basic.Finite.Defs
import Core.Order.Hom.Basic
import Core.Order.Irreducible
import Core.Order.UpperLower.Basic

/-! # Birkhoff's representation theorem

Mathlib: `Mathlib/Order/Birkhoff.lean`.

For a finite partial order `α`, the sup-irreducible lower sets are exactly the principal ones
`LowerSet.Iic a`, so `α` is recovered from its lattice of lower sets. For a finite distributive
lattice `α`, the converse direction: `α` is the lattice of lower sets of its sup-irreducible
elements. Together: finite posets and finite distributive lattices determine each other.

Mathlib asks `[Fintype α]` and decidability of `SupIrred` for `lowerSetSupIrred`; here
`[Finite α]`. Not here: the embeddings into a powerset lattice (`OrderEmbedding.birkhoffSet`,
`exists_birkhoff_representation`) ⇒ `↪o`, `LatticeHom`, `Finset`. -/

universe u

namespace My

variable {α : Type u}

namespace LowerSet

variable [PartialOrder α]

theorem supIrred_Iic (a : α) : SupIrred (Iic a) :=
  sorry

theorem supIrred_iff_of_finite [Finite α] {s : LowerSet α} : SupIrred s ↔ ∃ a, Iic a = s :=
  sorry

end LowerSet

noncomputable def OrderIso.supIrredLowerSet [PartialOrder α] [Finite α] :
    α ≃o {s : LowerSet α // SupIrred s} :=
  sorry

noncomputable def OrderIso.lowerSetSupIrred [DistribLattice α] [OrderBot α] [Finite α] :
    α ≃o LowerSet {a : α // SupIrred a} :=
  sorry

end My
