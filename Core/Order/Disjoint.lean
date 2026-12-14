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

/-! ### More on `Disjoint` and `Codisjoint` -/

section PartialOrderBot

variable [PartialOrder α] [OrderBot α] {a b : α}

theorem disjoint_of_subsingleton [Subsingleton α] : Disjoint a b :=
  sorry

theorem disjoint_bot_left : Disjoint ⊥ a :=
  sorry

theorem disjoint_bot_right : Disjoint a ⊥ :=
  sorry

theorem Disjoint.out (h : Disjoint a b) (x : α) : x ≤ a → x ≤ b → x = ⊥ :=
  sorry

theorem disjoint_self : Disjoint a a ↔ a = ⊥ :=
  sorry

theorem Disjoint.ne (ha : a ≠ ⊥) (hab : Disjoint a b) : a ≠ b :=
  sorry

theorem Disjoint.eq_bot_of_le (hab : Disjoint a b) (h : a ≤ b) : a = ⊥ :=
  sorry

theorem Disjoint.eq_bot_of_ge (hab : Disjoint a b) : b ≤ a → b = ⊥ :=
  sorry

theorem Disjoint.eq_iff (hab : Disjoint a b) : a = b ↔ a = ⊥ ∧ b = ⊥ :=
  sorry

theorem Disjoint.ne_iff (hab : Disjoint a b) : a ≠ b ↔ a ≠ ⊥ ∨ b ≠ ⊥ :=
  sorry

theorem disjoint_of_le_iff_left_eq_bot (h : a ≤ b) : Disjoint a b ↔ a = ⊥ :=
  sorry

end PartialOrderBot

section PartialOrderTop

variable [PartialOrder α] [OrderTop α] {a b : α}

theorem codisjoint_top_left : Codisjoint ⊤ a :=
  sorry

theorem codisjoint_top_right : Codisjoint a ⊤ :=
  sorry

theorem codisjoint_self : Codisjoint a a ↔ a = ⊤ :=
  sorry

theorem Codisjoint.ne (ha : a ≠ ⊤) (hab : Codisjoint a b) : a ≠ b :=
  sorry

theorem Codisjoint.eq_top_of_le (hab : Codisjoint a b) (h : b ≤ a) : a = ⊤ :=
  sorry

theorem Codisjoint.eq_top_of_ge (hab : Codisjoint a b) : a ≤ b → b = ⊤ :=
  sorry

theorem Codisjoint.eq_iff (hab : Codisjoint a b) : a = b ↔ a = ⊤ ∧ b = ⊤ :=
  sorry

theorem Codisjoint.ne_iff (hab : Codisjoint a b) : a ≠ b ↔ a ≠ ⊤ ∨ b ≠ ⊤ :=
  sorry

end PartialOrderTop

section PartialBoundedOrder

variable [PartialOrder α] [BoundedOrder α] {a b : α}

theorem disjoint_top : Disjoint a ⊤ ↔ a = ⊥ :=
  sorry

theorem top_disjoint : Disjoint ⊤ a ↔ a = ⊥ :=
  sorry

theorem codisjoint_bot : Codisjoint a ⊥ ↔ a = ⊤ :=
  sorry

theorem bot_codisjoint : Codisjoint ⊥ a ↔ a = ⊤ :=
  sorry

theorem Disjoint.ne_top_of_ne_bot (h : Disjoint a b) (ha : a ≠ ⊥) : b ≠ ⊤ :=
  sorry

theorem Codisjoint.ne_bot_of_ne_top (h : Codisjoint a b) (ha : a ≠ ⊤) : b ≠ ⊥ :=
  sorry

end PartialBoundedOrder

section SemilatticeInfBot

variable [SemilatticeInf α] [OrderBot α] {a b c : α}

theorem Disjoint.le_bot : Disjoint a b → a ⊓ b ≤ ⊥ :=
  sorry

theorem Disjoint.eq_bot : Disjoint a b → a ⊓ b = ⊥ :=
  sorry

theorem disjoint_assoc : Disjoint (a ⊓ b) c ↔ Disjoint a (b ⊓ c) :=
  sorry

theorem disjoint_left_comm : Disjoint a (b ⊓ c) ↔ Disjoint b (a ⊓ c) :=
  sorry

theorem disjoint_right_comm : Disjoint (a ⊓ b) c ↔ Disjoint (a ⊓ c) b :=
  sorry

theorem Disjoint.inf_left (c : α) (h : Disjoint a b) : Disjoint (a ⊓ c) b :=
  sorry

theorem Disjoint.inf_left' (c : α) (h : Disjoint a b) : Disjoint (c ⊓ a) b :=
  sorry

theorem Disjoint.inf_right (c : α) (h : Disjoint a b) : Disjoint a (b ⊓ c) :=
  sorry

theorem Disjoint.inf_right' (c : α) (h : Disjoint a b) : Disjoint a (c ⊓ b) :=
  sorry

theorem Disjoint.of_disjoint_inf_of_le (h : Disjoint (a ⊓ b) c) (hle : a ≤ c) : Disjoint a b :=
  sorry

theorem Disjoint.of_disjoint_inf_of_le' (h : Disjoint (a ⊓ b) c) (hle : b ≤ c) : Disjoint a b :=
  sorry

end SemilatticeInfBot

section SemilatticeSupTop

variable [SemilatticeSup α] [OrderTop α] {a b c : α}

theorem Codisjoint.top_le : Codisjoint a b → ⊤ ≤ a ⊔ b :=
  sorry

theorem Codisjoint.eq_top : Codisjoint a b → a ⊔ b = ⊤ :=
  sorry

theorem codisjoint_assoc : Codisjoint (a ⊔ b) c ↔ Codisjoint a (b ⊔ c) :=
  sorry

theorem Codisjoint.sup_left (c : α) (h : Codisjoint a b) : Codisjoint (a ⊔ c) b :=
  sorry

theorem Codisjoint.sup_right (c : α) (h : Codisjoint a b) : Codisjoint a (b ⊔ c) :=
  sorry

end SemilatticeSupTop

section DistribLatticeBot

variable [DistribLattice α] [OrderBot α] {a b c : α}

theorem Disjoint.left_le_of_le_sup_right (h : a ≤ b ⊔ c) (hd : Disjoint a c) : a ≤ b :=
  sorry

theorem Disjoint.left_le_of_le_sup_left (h : a ≤ c ⊔ b) (hd : Disjoint a c) : a ≤ b :=
  sorry

theorem sup_left_inj_of_disjoint (ha : Disjoint c a) (hb : Disjoint c b) :
    a ⊔ c = b ⊔ c ↔ a = b :=
  sorry

end DistribLatticeBot

section DistribLatticeTop

variable [DistribLattice α] [OrderTop α] {a b c : α}

theorem Codisjoint.left_le_of_le_inf_right (h : a ⊓ b ≤ c) (hd : Codisjoint b c) : a ≤ c :=
  sorry

theorem Codisjoint.left_le_of_le_inf_left (h : b ⊓ a ≤ c) (hd : Codisjoint b c) : a ≤ c :=
  sorry

end DistribLatticeTop

/-! ### `IsCompl` -/

theorem isCompl_comm [PartialOrder α] [BoundedOrder α] {x y : α} : IsCompl x y ↔ IsCompl y x :=
  sorry

protected theorem IsCompl.ne [PartialOrder α] [BoundedOrder α] [Nontrivial α] {x y : α}
    (h : IsCompl x y) : x ≠ y :=
  sorry

namespace IsCompl

section Lattice

variable [Lattice α] [BoundedOrder α] {x y : α}

theorem of_le (h₁ : x ⊓ y ≤ ⊥) (h₂ : ⊤ ≤ x ⊔ y) : IsCompl x y :=
  sorry

theorem inf_eq_bot (h : IsCompl x y) : x ⊓ y = ⊥ :=
  sorry

theorem sup_eq_top (h : IsCompl x y) : x ⊔ y = ⊤ :=
  sorry

end Lattice

section DistribLattice

variable [DistribLattice α] [BoundedOrder α] {a b x y z : α}

theorem inf_left_le_of_le_sup_right (h : IsCompl x y) (hle : a ≤ b ⊔ y) : a ⊓ x ≤ b :=
  sorry

theorem le_sup_right_iff_inf_left_le {a b : α} (h : IsCompl x y) : a ≤ b ⊔ y ↔ a ⊓ x ≤ b :=
  sorry

theorem inf_left_eq_bot_iff (h : IsCompl y z) : x ⊓ y = ⊥ ↔ x ≤ z :=
  sorry

theorem inf_right_eq_bot_iff (h : IsCompl y z) : x ⊓ z = ⊥ ↔ x ≤ y :=
  sorry

theorem disjoint_left_iff (h : IsCompl y z) : Disjoint x y ↔ x ≤ z :=
  sorry

theorem disjoint_right_iff (h : IsCompl y z) : Disjoint x z ↔ x ≤ y :=
  sorry

theorem le_left_iff (h : IsCompl x y) : z ≤ x ↔ Disjoint z y :=
  sorry

theorem le_right_iff (h : IsCompl x y) : z ≤ y ↔ Disjoint z x :=
  sorry

theorem left_le_iff (h : IsCompl x y) : x ≤ z ↔ Codisjoint z y :=
  sorry

theorem right_le_iff (h : IsCompl x y) : y ≤ z ↔ Codisjoint z x :=
  sorry

protected theorem Antitone {x' y' : α} (h : IsCompl x y) (h' : IsCompl x' y') (hx : x ≤ x') :
    y' ≤ y :=
  sorry

theorem right_unique (hxy : IsCompl x y) (hxz : IsCompl x z) : y = z :=
  sorry

theorem left_unique (hxz : IsCompl x z) (hyz : IsCompl y z) : x = y :=
  sorry

theorem sup_inf {x' y' : α} (h : IsCompl x y) (h' : IsCompl x' y') :
    IsCompl (x ⊔ x') (y ⊓ y') :=
  sorry

theorem inf_sup {x' y' : α} (h : IsCompl x y) (h' : IsCompl x' y') :
    IsCompl (x ⊓ x') (y ⊔ y') :=
  sorry

end DistribLattice

end IsCompl

section BoundedLattice

variable [Lattice α] [BoundedOrder α] {x : α}

theorem isCompl_bot_top : IsCompl (⊥ : α) ⊤ :=
  sorry

theorem isCompl_top_bot : IsCompl (⊤ : α) ⊥ :=
  sorry

theorem eq_top_of_isCompl_bot (h : IsCompl x ⊥) : x = ⊤ :=
  sorry

theorem eq_bot_of_isCompl_top (h : IsCompl x ⊤) : x = ⊥ :=
  sorry

theorem eq_top_of_bot_isCompl (h : IsCompl ⊥ x) : x = ⊤ :=
  sorry

theorem eq_bot_of_top_isCompl (h : IsCompl ⊤ x) : x = ⊥ :=
  sorry

/-! ### Complemented elements and lattices -/

def IsComplemented (a : α) : Prop :=
  ∃ b, IsCompl a b

theorem isComplemented_bot : IsComplemented (⊥ : α) :=
  sorry

theorem isComplemented_top : IsComplemented (⊤ : α) :=
  sorry

end BoundedLattice

theorem IsComplemented.sup [DistribLattice α] [BoundedOrder α] {a b : α} :
    IsComplemented a → IsComplemented b → IsComplemented (a ⊔ b) :=
  sorry

theorem IsComplemented.inf [DistribLattice α] [BoundedOrder α] {a b : α} :
    IsComplemented a → IsComplemented b → IsComplemented (a ⊓ b) :=
  sorry

class ComplementedLattice (α : Type u) [Lattice α] [BoundedOrder α] : Prop where
  exists_isCompl : ∀ a : α, ∃ b : α, IsCompl a b

export ComplementedLattice (exists_isCompl)

theorem complementedLattice_iff (α : Type u) [Lattice α] [BoundedOrder α] :
    ComplementedLattice α ↔ ∀ a : α, ∃ b : α, IsCompl a b :=
  sorry

end My
