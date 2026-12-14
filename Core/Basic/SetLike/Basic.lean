import Core.Data.Set
import Core.Order.Basic
import Core.Order.Monotone.Defs

/-! # Set-like structures

Mathlib: `Mathlib/Basic/SetLike/Basic.lean`.

A `SetLike A B` instance says: an `A` is a set of `B`s with extra structure, and the extra
structure is a property, not data. Two `A`s with the same carrier are equal
(`coe_injective`). `Subgroup G`, `Submonoid M`, `Ideal R`, `Submodule R M` and
`IntermediateField K L` are all instances, with `∈`, `↑s : Set B` and `↥s`.

The order (below): `≤` is inclusion. `IsMemLE A B` records `p ≤ q ↔ ∀ x, x ∈ p → x ∈ q`, and
`coe_subset_coe` holds for any such `A`. `PartialOrder.ofSetLike` builds the order. -/

universe u v

namespace My

class SetLike (A : Type u) (B : outParam (Type v)) where
  protected coe : A → Set B
  coe_injective : Function.Injective coe

namespace SetLike

variable {A : Type u} {B : Type v} [SetLike A B]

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

/-! ### Elements of `↥p` -/

-- an element of `↥p`, read as a `B`, is in `p`
theorem coe_mem (x : p) : (x : B) ∈ p :=
  x.property

-- two elements of `↥p` are equal when their values in `B` are
theorem coe_eq_coe {x y : p} : (x : B) = y ↔ x = y :=
  Iff.symm Subtype.ext_iff

theorem coe_ne_coe : (p : Set B) ≠ q ↔ p ≠ q :=
  sorry

theorem mem_of_subsingleton [Subsingleton B] (S : A) [h : Nonempty S] {b : B} : b ∈ S :=
  sorry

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
  le_antisymm := (PartialOrder.lift (SetLike.coe : A → Set B) SetLike.coe_injective).le_antisymm

end default

section Membership

variable {A : Type u} {B : Type v} [Membership B A]

theorem not_le_iff_exists_mem_notMem [LE A] [IsMemLE A B] {p q : A} :
    ¬p ≤ q ↔ ∃ x ∈ p, x ∉ q :=
  sorry

theorem lt_iff_le_and_exists_mem_notMem [Preorder A] [IsMemLE A B] {p q : A} :
    p < q ↔ p ≤ q ∧ ∃ x ∈ q, x ∉ p :=
  sorry

theorem exists_mem_notMem_of_lt [Preorder A] [IsMemLE A B] {p q : A} (h : p < q) :
    ∃ x ∈ q, x ∉ p :=
  sorry

end Membership

namespace SetLike

variable {A : Type u} {B : Type v} [SetLike A B] [LE A] [IsMemLE A B] {p q : A}

theorem coe_subset_coe : (p : Set B) ⊆ q ↔ p ≤ q :=
  Iff.symm IsMemLE.le_iff_mem_imp_mem

section Preorder

variable {A' : Type u} [SetLike A' B] [Preorder A'] [IsMemLE A' B]

theorem coe_mono : Monotone (SetLike.coe : A' → Set B) :=
  sorry

end Preorder

section PartialOrder

variable {A' : Type u} [SetLike A' B] [PartialOrder A'] [IsMemLE A' B]

theorem coe_strictMono : StrictMono (SetLike.coe : A' → Set B) :=
  sorry

end PartialOrder

end SetLike

end My
