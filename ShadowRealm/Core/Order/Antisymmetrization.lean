import Core.Order.Monotone.Defs
import Core.Order.Defs.Unbundled

/-! # Antisymmetrization

Mathlib: `Mathlib/Order/Antisymmetrization.lean`.

`AntisymmRel r a b`: `r a b ∧ r b a`. For a preorder it is an equivalence relation, and the
quotient `Antisymmetrization α r` identifies mutually related elements. For `r = (· ≤ ·)` the
quotient is a partial order: the preorder with its cycles collapsed (`PSet` → `ZFSet`).

`antisymmRel_def` is the interface (not in Mathlib, where the definition unfolds). -/

universe u v

namespace My

variable {α : Type u} {β : Type v} {a b c : α}

section Relation

variable {r : α → α → Prop}

def AntisymmRel (r : α → α → Prop) (a b : α) : Prop :=
  sorry

theorem antisymmRel_def : AntisymmRel r a b ↔ r a b ∧ r b a :=
  sorry

theorem AntisymmRel.refl [Std.Refl r] (a : α) : AntisymmRel r a a :=
  sorry

theorem AntisymmRel.symm : AntisymmRel r a b → AntisymmRel r b a :=
  sorry

theorem AntisymmRel.trans [IsTrans α r] (hab : AntisymmRel r a b) (hbc : AntisymmRel r b c) :
    AntisymmRel r a c :=
  sorry

theorem antisymmRel_iff_eq [Std.Refl r] [Std.Antisymm r] : AntisymmRel r a b ↔ a = b :=
  sorry

end Relation

section IsPreorder

def AntisymmRel.setoid (α : Type u) (r : α → α → Prop) [IsPreorder α r] : Setoid α :=
  sorry

def Antisymmetrization (α : Type u) (r : α → α → Prop) [IsPreorder α r] : Type u :=
  sorry

variable (r : α → α → Prop) [IsPreorder α r]

def toAntisymmetrization : α → Antisymmetrization α r :=
  sorry

theorem toAntisymmetrization_eq (a b : α) :
    toAntisymmetrization r a = toAntisymmetrization r b ↔ AntisymmRel r a b :=
  sorry

protected theorem Antisymmetrization.ind {p : Antisymmetrization α r → Prop} :
    (∀ a, p (toAntisymmetrization r a)) → ∀ q, p q :=
  sorry

end IsPreorder

section Preorder

variable [Preorder α] [Preorder β]

theorem le_iff_lt_or_antisymmRel : a ≤ b ↔ a < b ∨ AntisymmRel (· ≤ ·) a b :=
  sorry

theorem AntisymmRel.image (h : AntisymmRel (· ≤ ·) a b) {f : α → β} (hf : Monotone f) :
    AntisymmRel (· ≤ ·) (f a) (f b) :=
  sorry

instance instPartialOrderAntisymmetrization : PartialOrder (Antisymmetrization α (· ≤ ·)) :=
  sorry

theorem toAntisymmetrization_le_toAntisymmetrization_iff :
    toAntisymmetrization (α := α) (· ≤ ·) a ≤ toAntisymmetrization (α := α) (· ≤ ·) b ↔ a ≤ b :=
  sorry

end Preorder

end My
