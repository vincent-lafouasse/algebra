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

-- below something disjoint is disjoint
theorem Disjoint.mono {a b c d : α} (h₁ : a ≤ b) (h₂ : c ≤ d) : Disjoint b d → Disjoint a c := by
  intro h
  rw [@disjoint_def]
  rw [@disjoint_def] at h
  intro _ ha hc
  exact h (le_trans ha h₁) (le_trans hc h₂)

theorem Disjoint.mono_left {a b c : α} (h : a ≤ b) : Disjoint b c → Disjoint a c :=
  Disjoint.mono h (le_refl c)

theorem Disjoint.mono_right {a b c : α} (h : b ≤ c) : Disjoint a c → Disjoint a b :=
  Disjoint.mono (le_refl a) h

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

section DistribLatticeBot

variable [DistribLattice α] [OrderBot α] {a b c : α}

-- disjoint from a join is disjoint from each part
theorem disjoint_sup_left : Disjoint (a ⊔ b) c ↔ Disjoint a c ∧ Disjoint b c := by
  apply Iff.intro
  · intro h
    rw [@disjoint_iff_inf_le]
    rw [@disjoint_iff_inf_le]
    rw [@disjoint_iff_inf_le] at h
    rw [inf_sup_right] at h
    exact sup_le_iff.mp h
  · intro ⟨ha, hb⟩
    rw [@disjoint_iff_inf_le]
    rw [@disjoint_iff_inf_le] at ha
    rw [@disjoint_iff_inf_le] at hb
    rw [@inf_sup_right]
    exact sup_le ha hb

theorem disjoint_sup_right : Disjoint a (b ⊔ c) ↔ Disjoint a b ∧ Disjoint a c := by
  rw [@disjoint_comm (a := a) (b := b ⊔ c)]
  rw [@disjoint_comm (a := a) (b := b)]
  rw [@disjoint_comm (a := a) (b := c)]
  exact disjoint_sup_left

theorem Disjoint.sup_left (ha : Disjoint a c) (hb : Disjoint b c) : Disjoint (a ⊔ b) c :=
  disjoint_sup_left.mpr ⟨ha, hb⟩

theorem Disjoint.sup_right (hb : Disjoint a b) (hc : Disjoint a c) : Disjoint a (b ⊔ c) :=
  disjoint_sup_right.mpr ⟨hb, hc⟩

end DistribLatticeBot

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

-- above something codisjoint is codisjoint
theorem Codisjoint.mono {a b c d : α} (h₁ : a ≤ b) (h₂ : c ≤ d) :
    Codisjoint a c → Codisjoint b d := by
  intro h
  rw [@codisjoint_def]
  rw [@codisjoint_def] at h
  intro _ hb hd
  exact h (le_trans h₁ hb) (le_trans h₂ hd)

theorem Codisjoint.mono_left {a b c : α} (h : a ≤ b) : Codisjoint a c → Codisjoint b c :=
  Codisjoint.mono h (le_refl c)

theorem Codisjoint.mono_right {a b c : α} (h : b ≤ c) : Codisjoint a b → Codisjoint a c :=
  Codisjoint.mono (le_refl a) h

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

section DistribLatticeTop

variable [DistribLattice α] [OrderTop α] {a b c : α}

-- codisjoint from a meet is codisjoint from each part
theorem codisjoint_inf_left : Codisjoint (a ⊓ b) c ↔ Codisjoint a c ∧ Codisjoint b c := by
  apply Iff.intro
  · intro h
    rw [@codisjoint_iff_le_sup]
    rw [@codisjoint_iff_le_sup]
    rw [@codisjoint_iff_le_sup] at h
    rw [@sup_inf_right] at h
    exact le_inf_iff.mp h
  · intro ⟨ha, hb⟩
    rw [@codisjoint_iff_le_sup]
    rw [@codisjoint_iff_le_sup] at ha
    rw [@codisjoint_iff_le_sup] at hb
    rw [@sup_inf_right]
    exact le_inf ha hb

theorem codisjoint_inf_right : Codisjoint a (b ⊓ c) ↔ Codisjoint a b ∧ Codisjoint a c := by
  rw [@codisjoint_comm (a := a) (b := b ⊓ c)]
  rw [@codisjoint_comm (a := a) (b := b)]
  rw [@codisjoint_comm (a := a) (b := c)]
  exact codisjoint_inf_left

theorem Codisjoint.inf_left (ha : Codisjoint a c) (hb : Codisjoint b c) : Codisjoint (a ⊓ b) c :=
  codisjoint_inf_left.mpr ⟨ha, hb⟩

theorem Codisjoint.inf_right (hb : Codisjoint a b) (hc : Codisjoint a c) : Codisjoint a (b ⊓ c) :=
  codisjoint_inf_right.mpr ⟨hb, hc⟩

end DistribLatticeTop

section DistribLatticeBounded

variable [DistribLattice α] [BoundedOrder α] {a b c : α}

-- disjoint from `b`, and `b` codisjoint with `c`: then below `c`
-- (Mathlib: section `DistribLattice`)
theorem Disjoint.le_of_codisjoint (hab : Disjoint a b) (hbc : Codisjoint b c) : a ≤ c := by
  rw [disjoint_iff] at hab
  rw [codisjoint_iff] at hbc
  rw [Eq.symm (inf_top_eq a)]
  rw [← hbc]
  rw [@inf_sup_left]
  rw [hab]
  rw [bot_sup_eq]
  exact inf_le_right

end DistribLatticeBounded

/-! ### Complements -/

-- `x` and `y` are complements: disjoint and codisjoint
structure IsCompl [PartialOrder α] [BoundedOrder α] (x y : α) : Prop where
  protected disjoint : Disjoint x y
  protected codisjoint : Codisjoint x y

theorem isCompl_iff [PartialOrder α] [BoundedOrder α] {a b : α} :
    IsCompl a b ↔ Disjoint a b ∧ Codisjoint a b := by
  apply Iff.intro
  · exact λ h => And.intro h.disjoint h.codisjoint
  · exact λ ⟨hd, hc⟩ => IsCompl.mk hd hc

protected theorem IsCompl.symm [PartialOrder α] [BoundedOrder α] {x y : α} (h : IsCompl x y) :
    IsCompl y x
    where
  disjoint := disjoint_comm.mp h.disjoint
  codisjoint := codisjoint_comm.mp h.codisjoint

theorem IsCompl.of_eq [Lattice α] [BoundedOrder α] {x y : α} (h₁ : x ⊓ y = ⊥) (h₂ : x ⊔ y = ⊤) :
    IsCompl x y
    where
  disjoint := disjoint_iff.mpr h₁
  codisjoint := codisjoint_iff.mpr h₂

end My
