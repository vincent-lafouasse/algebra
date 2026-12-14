import Core.Order.BoundedOrder

/-! # Disjointness and codisjointness

Mathlib: [`Mathlib/Order/Disjoint.lean`](https://github.com/leanprover-community/mathlib4/blob/81afe3a0946c01d15986110352287a067ed4f2e4/Mathlib/Order/Disjoint.lean).

`Disjoint a b`: the only thing below both is `⊥`. `Codisjoint a b`, its dual: the only thing
above both is `⊤`. Neither mentions `⊓` or `⊔`; in a lattice they are `a ⊓ b = ⊥`
(`disjoint_iff`) and `a ⊔ b = ⊤` (`codisjoint_iff`).

Mathlib generates the `Codisjoint` half from the `Disjoint` half with `to_dual`; here it is written
out. Disjoint sets: `Core/Data/Set/Disjoint.lean`. -/

universe u

namespace My

variable {α : Type u}

/-! ### Disjoint -/

section PartialOrderBot

variable [PartialOrder α] [OrderBot α]

def Disjoint (a b : α) : Prop :=
  ∀ ⦃x⦄, x ≤ a → x ≤ b → x ≤ ⊥

theorem disjoint_def {a b : α} : Disjoint a b ↔ ∀ ⦃x⦄, x ≤ a → x ≤ b → x ≤ ⊥ :=
  Iff.rfl

theorem Disjoint.symm ⦃a b : α⦄ : Disjoint a b → Disjoint b a := λ h _ hb ha => h ha hb

theorem disjoint_comm {a b : α} : Disjoint a b ↔ Disjoint b a :=
  Iff.intro (Disjoint.symm (a := a) (b := b)) (Disjoint.symm (a := b) (b := a))

end PartialOrderBot

section SemilatticeInfBot

variable [SemilatticeInf α] [OrderBot α] {a b : α}

theorem disjoint_iff_inf_le : Disjoint a b ↔ a ⊓ b ≤ ⊥ := by
  apply Iff.intro
  · exact λ h => h inf_le_left inf_le_right
  · exact λ h x ha hb => le_trans (le_inf ha hb) h

theorem disjoint_iff : Disjoint a b ↔ a ⊓ b = ⊥ :=
  Iff.trans disjoint_iff_inf_le eq_bot_iff.symm

end SemilatticeInfBot

/-! ### Codisjoint -/

section PartialOrderTop

variable [PartialOrder α] [OrderTop α]

def Codisjoint (a b : α) : Prop :=
  ∀ ⦃x⦄, a ≤ x → b ≤ x → ⊤ ≤ x

theorem codisjoint_def {a b : α} : Codisjoint a b ↔ ∀ ⦃x⦄, a ≤ x → b ≤ x → ⊤ ≤ x :=
  Iff.rfl

theorem Codisjoint.symm ⦃a b : α⦄ : Codisjoint a b → Codisjoint b a := λ h _ hb ha => h ha hb

theorem codisjoint_comm {a b : α} : Codisjoint a b ↔ Codisjoint b a :=
  Iff.intro (Codisjoint.symm (a := a) (b := b)) (Codisjoint.symm (a := b) (b := a))

end PartialOrderTop

section SemilatticeSupTop

variable [SemilatticeSup α] [OrderTop α] {a b : α}

theorem codisjoint_iff_le_sup : Codisjoint a b ↔ ⊤ ≤ a ⊔ b := by
  apply Iff.intro
  · exact λ h => h le_sup_left le_sup_right
  · exact λ h _ ha hb => le_trans h (sup_le ha hb)

theorem codisjoint_iff : Codisjoint a b ↔ a ⊔ b = ⊤ :=
  Iff.trans codisjoint_iff_le_sup top_le_iff

end SemilatticeSupTop

end My
