import Core.Order.Defs.PartialOrder
import Core.Basic.Nontrivial.Defs

/-! # Maximal and minimal elements

Mathlib: `Mathlib/Order/Max.lean` (`IsMax`, `IsTop`, …), `Mathlib/Order/Defs/Unbundled.lean`
(`Maximal`, `Minimal`).

`IsMax a`: nothing is above `a` (Mathlib spells it `∀ ⦃b⦄, a ≤ b → b ≤ a`, without `<`).
`IsTop a`: `a` is above everything, which is stronger.

`Maximal P x`: `x` is maximal among the elements satisfying `P`.

The `_def` lemmas are the interface (the definitions stay opaque). Some are not in Mathlib,
where these definitions unfold by `Iff.rfl`: here, `isMax_def`, `isMin_def`, `isTop_def`,
`isBot_def`, `maximal_def`, `minimal_def`.

Mathlib states each lemma once and gets the dual from `@[to_dual]`; here both are spelled out.
The lemmas about `Maximal`/`Minimal` are in `Core/Order/Minimal.lean`. -/

universe u

namespace My

variable {α : Type u}

/-! ### Orders without extremal elements -/

class NoBotOrder (α : Type u) [LE α] : Prop where
  exists_not_ge (a : α) : ∃ b, ¬a ≤ b

class NoTopOrder (α : Type u) [LE α] : Prop where
  exists_not_le (a : α) : ∃ b, ¬b ≤ a

class NoMinOrder (α : Type u) [LT α] : Prop where
  exists_lt (a : α) : ∃ b, b < a

class NoMaxOrder (α : Type u) [LT α] : Prop where
  exists_gt (a : α) : ∃ b, a < b

export NoBotOrder (exists_not_ge)
export NoTopOrder (exists_not_le)
export NoMinOrder (exists_lt)
export NoMaxOrder (exists_gt)

section LE

variable [LE α]

def IsMax [LE α] (a : α) : Prop :=
  sorry

def IsMin [LE α] (a : α) : Prop :=
  sorry

def IsTop [LE α] (a : α) : Prop :=
  sorry

def IsBot [LE α] (a : α) : Prop :=
  sorry

-- (not in Mathlib, where the definition unfolds)
theorem isMax_def {a : α} : IsMax a ↔ ∀ ⦃b⦄, a ≤ b → b ≤ a :=
  sorry

-- (not in Mathlib, where the definition unfolds)
theorem isTop_def {a : α} : IsTop a ↔ ∀ b, b ≤ a :=
  sorry

theorem IsTop.isMax {a : α} (h : IsTop a) : IsMax a :=
  sorry

-- (Mathlib: `Order/Defs/Unbundled.lean`)
def Maximal [LE α] (P : α → Prop) (x : α) : Prop :=
  sorry

-- (Mathlib: `Order/Defs/Unbundled.lean`)
def Minimal [LE α] (P : α → Prop) (x : α) : Prop :=
  sorry

-- (not in Mathlib, where the definition unfolds)
theorem maximal_def {P : α → Prop} {x : α} : Maximal P x ↔ P x ∧ ∀ ⦃y⦄, P y → x ≤ y → y ≤ x :=
  sorry

-- (not in Mathlib, where the definition unfolds)
theorem isMin_def {a : α} : IsMin a ↔ ∀ ⦃b⦄, b ≤ a → a ≤ b :=
  sorry

-- (not in Mathlib, where the definition unfolds)
theorem isBot_def {a : α} : IsBot a ↔ ∀ b, a ≤ b :=
  sorry

-- (not in Mathlib, where the definition unfolds)
theorem minimal_def {P : α → Prop} {x : α} : Minimal P x ↔ P x ∧ ∀ ⦃y⦄, P y → y ≤ x → x ≤ y :=
  sorry

-- (Mathlib: `Order/Defs/Unbundled.lean`)
theorem Minimal.prop {P : α → Prop} {x : α} (h : Minimal P x) : P x :=
  sorry

-- (Mathlib: `Order/Defs/Unbundled.lean`)
theorem Maximal.prop {P : α → Prop} {x : α} (h : Maximal P x) : P x :=
  sorry

-- (Mathlib: `Order/Defs/Unbundled.lean`)
theorem Minimal.le_of_le {P : α → Prop} {x y : α} (h : Minimal P x) (hy : P y) (hle : y ≤ x) :
    x ≤ y :=
  sorry

-- (Mathlib's name, from `to_dual`)
-- (Mathlib: `Order/Defs/Unbundled.lean`)
theorem Maximal.le_of_ge {P : α → Prop} {x y : α} (h : Maximal P x) (hy : P y) (hge : x ≤ y) :
    y ≤ x :=
  sorry

theorem not_isBot [NoBotOrder α] (a : α) : ¬IsBot a :=
  sorry

theorem not_isTop [NoTopOrder α] (a : α) : ¬IsTop a :=
  sorry

protected theorem IsBot.isMin {a : α} (h : IsBot a) : IsMin a :=
  sorry

end LE

variable [Preorder α]

theorem noMinOrder_iff : NoMinOrder α ↔ ∀ x : α, ¬IsMin x :=
  sorry

theorem noMaxOrder_iff : NoMaxOrder α ↔ ∀ x : α, ¬IsMax x :=
  sorry

/-! ### Basic facts -/

section Preorder

variable {a b : α}

theorem IsBot.mono (ha : IsBot a) (h : b ≤ a) : IsBot b :=
  sorry

theorem IsTop.mono (ha : IsTop a) (h : a ≤ b) : IsTop b :=
  sorry

theorem IsMin.mono (ha : IsMin a) (h : b ≤ a) : IsMin b :=
  sorry

theorem IsMax.mono (ha : IsMax a) (h : a ≤ b) : IsMax b :=
  sorry

theorem IsMin.not_lt (h : IsMin a) : ¬b < a :=
  sorry

theorem IsMax.not_lt (h : IsMax a) : ¬a < b :=
  sorry

theorem not_isMin_of_lt (h : b < a) : ¬IsMin a :=
  sorry

theorem not_isMax_of_lt (h : a < b) : ¬IsMax a :=
  sorry

theorem isMin_iff_forall_not_lt : IsMin a ↔ ∀ b, ¬b < a :=
  sorry

theorem isMax_iff_forall_not_lt : IsMax a ↔ ∀ b, ¬a < b :=
  sorry

theorem not_isMin_iff : ¬IsMin a ↔ ∃ b, b < a :=
  sorry

theorem not_isMax_iff : ¬IsMax a ↔ ∃ b, a < b :=
  sorry

theorem not_isMin [NoMinOrder α] (a : α) : ¬IsMin a :=
  sorry

theorem not_isMax [NoMaxOrder α] (a : α) : ¬IsMax a :=
  sorry

end Preorder

namespace Subsingleton

variable [Subsingleton α]

protected theorem isBot (a : α) : IsBot a :=
  sorry

protected theorem isTop (a : α) : IsTop a :=
  sorry

protected theorem isMin (a : α) : IsMin a :=
  sorry

protected theorem isMax (a : α) : IsMax a :=
  sorry

end Subsingleton

section PartialOrder

-- (a fresh type: the file's `α` already carries a `Preorder`)
variable {α' : Type u} [PartialOrder α'] {a b : α'}

protected theorem IsMin.eq_of_le (ha : IsMin a) (h : b ≤ a) : b = a :=
  sorry

protected theorem IsMin.eq_of_ge (ha : IsMin a) (h : b ≤ a) : a = b :=
  sorry

protected theorem IsMax.eq_of_le (ha : IsMax a) (h : a ≤ b) : a = b :=
  sorry

protected theorem IsMax.eq_of_ge (ha : IsMax a) (h : a ≤ b) : b = a :=
  sorry

protected theorem IsBot.lt_of_ne (ha : IsBot a) (h : a ≠ b) : a < b :=
  sorry

protected theorem IsTop.lt_of_ne (ha : IsTop a) (h : b ≠ a) : b < a :=
  sorry

protected theorem IsBot.not_isMax [Nontrivial α'] (ha : IsBot a) : ¬IsMax a :=
  sorry

protected theorem IsTop.not_isMin [Nontrivial α'] (ha : IsTop a) : ¬IsMin a :=
  sorry

theorem IsBot.isMin_iff {i j : α'} (h : IsBot i) : IsMin j ↔ j = i :=
  sorry

theorem IsTop.isMax_iff {i j : α'} (h : IsTop i) : IsMax j ↔ j = i :=
  sorry

end PartialOrder

end My
