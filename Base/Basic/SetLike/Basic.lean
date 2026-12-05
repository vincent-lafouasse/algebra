import Base.Data.Set
import Base.Order.Basic

/-! # Set-like structures

Mathlib: `Mathlib/Basic/SetLike/Basic.lean` (until 2026-09: `Mathlib/Data/SetLike/Basic.lean`).

A `SetLike A B` instance says: an `A` is a set of `B`s with extra structure, and the extra
structure is a property, not data. Two `A`s with the same carrier are equal
(`coe_injective`). `Subgroup G`, `Submonoid M`, `Ideal R`, `Submodule R M` and
`IntermediateField K L` are all instances, and each gets `∈`, `↑s : Set B`, `↥s` and the
lemmas below once, instead of copying them structure by structure.

The payoff for statements like `map_map`: two subobjects are equal as soon as their carriers
are (`ext'`), so an equation of subgroups can be proved as an equation of sets.

The order (below): `≤` is inclusion. `IsMemLE A B` records `p ≤ q ↔ ∀ x, x ∈ p → x ∈ q`, and
`coe_subset_coe` is proved once for any such `A`. `PartialOrder.ofSetLike` builds the order; a
structure opts in with `instance : PartialOrder A := PartialOrder.ofSetLike A`.

`Subgroup G` is an instance (`Algebra/Group/Subgroup/Defs.lean`), and gets its `∈`, `↑` and `↥`
from here. -/

universe u v

namespace My

class SetLike (A : Type u) (B : outParam (Type v)) where
  protected coe : A → Set B
  coe_injective : Function.Injective coe

namespace SetLike

variable {A : Type u} {B : Type v} [SetLike A B]

-- explicit `[SetLike A B]` on the instances, not the section `variable`: an instance body that
-- doesn't mention it (e.g. a `sorry` stub) would drop it, leaving nothing to determine `B`
instance {A : Type u} {B : Type v} [SetLike A B] : CoeTC A (Set B) :=
  CoeTC.mk SetLike.coe

instance (priority := 100) instMembership {A : Type u} {B : Type v} [SetLike A B] :
    Membership B A :=
  Membership.mk λ p => (SetLike.coe p).Mem

instance (priority := 100) {A : Type u} {B : Type v} [SetLike A B] : CoeSort A (Type v) :=
  CoeSort.mk λ (p : A) => { x : B // x ∈ p }

variable {p q : A}

theorem coe_set_eq : (p : Set B) = q ↔ p = q :=
  Iff.intro (λ h => SetLike.coe_injective h) (λ h => congrArg SetLike.coe h)

-- equal carriers, equal subobjects
theorem ext' (h : (p : Set B) = q) : p = q :=
  SetLike.coe_injective h

theorem ext'_iff : p = q ↔ (p : Set B) = q :=
  Iff.symm coe_set_eq

-- the same, through membership (each instance restates it with `@[ext]`)
theorem ext (h : ∀ x, x ∈ p ↔ x ∈ q) : p = q :=
  ext' (Set.ext h)

theorem ext_iff : p = q ↔ ∀ x, x ∈ p ↔ x ∈ q :=
  Iff.intro (λ h _ => h ▸ Iff.rfl) ext

theorem mem_coe {x : B} : x ∈ (p : Set B) ↔ x ∈ p :=
  Iff.rfl

theorem mem_of_subset {s : Set B} (hp : s ⊆ (p : Set B)) {x : B} (hx : x ∈ s) : x ∈ p :=
  hp hx

/-! ### Elements of `↥p`

An element `x : ↥p` is a pair `⟨val, property⟩`; `(x : B)` is its `val`. -/

-- an element of `↥p`, read as a `B`, is in `p`
theorem coe_mem (x : p) : (x : B) ∈ p :=
  x.property

-- two elements of `↥p` are equal when their values in `B` are
theorem coe_eq_coe {x y : p} : (x : B) = y ↔ x = y :=
  Iff.symm Subtype.ext_iff

end SetLike

/-! ### The order: inclusion

Mathlib: same file. -/

-- the order on `A` is inclusion of members
class IsMemLE (A : Type u) (B : outParam (Type v)) [Membership B A] [LE A] where
  le_iff_mem_imp_mem {S T : A} : S ≤ T ↔ ∀ ⦃x⦄, x ∈ S → x ∈ T

export IsMemLE (le_iff_mem_imp_mem)

instance (α : Type u) : IsMemLE (Set α) α where
  le_iff_mem_imp_mem := Iff.rfl

section default

variable (A : Type u) {B : Type v}

-- `p ≤ q` when every member of `p` is a member of `q`
@[reducible]
def LE.ofMembership [Membership B A] : LE A where
  le p q := ∀ ⦃x⦄, x ∈ p → x ∈ q

instance [Membership B A] :
    letI := LE.ofMembership A;
    IsMemLE A B :=
  letI := LE.ofMembership A
  { le_iff_mem_imp_mem := Iff.rfl }

@[reducible]
def Preorder.ofMembership [Membership B A] : Preorder A where
  toLE := LE.ofMembership A
  le_refl _ _ h := h
  le_trans _S _T _U hst htu _ hs := htu (hst hs)

-- (Mathlib: `Preorder.ofMembership` for `≤`, `PartialOrder.lift SetLike.coe` for antisymmetry)
@[reducible]
def PartialOrder.ofSetLike [SetLike A B] : PartialOrder A where
  toPreorder := Preorder.ofMembership A
  le_antisymm S T hst hts := by
    refine SetLike.ext ?_
    intro x
    exact Iff.intro (λ h => hst h) (λ h => hts h)

end default

namespace SetLike

variable {A : Type u} {B : Type v} [SetLike A B] [LE A] [IsMemLE A B] {p q : A}

theorem coe_subset_coe : (p : Set B) ⊆ q ↔ p ≤ q :=
  Iff.symm IsMemLE.le_iff_mem_imp_mem

end SetLike

end My
