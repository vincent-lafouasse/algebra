import Core.Basic.ExistsUnique
import Core.Data.Quot
import Core.Data.Set
import Core.Order.SetNotation
import Core.Order.Setoid.Basic

/-! # Equivalence relations are partitions

Mathlib: `Mathlib/Order/Setoid/Partition.lean`.

A partition of `α` is a family `c : Set (Set α)` of nonempty sets such that every `a` lies in
exactly one of them (`IsPartition`). The two directions:

- an equivalence relation `r` gives its family of classes, `classes r`, and that family is a
  partition (`isPartition_classes`);
- a family where every `a` lies in exactly one member gives the relation "lie in the same
  member", `mkClasses c H` (`x ~ y` when every member containing `x` contains `y`).

The two constructions undo each other (`mkClasses_classes`, `classes_mkClasses`): equivalence
relations on `α` and partitions of `α` are the same thing (Dummit & Foote, §0.1,
Proposition 2). -/

universe u

namespace My

namespace Setoid

variable {α : Type u}

-- an element lying in two members of a partition makes them equal
theorem eq_of_mem_eqv_class {c : Set (Set α)} (H : ∀ a, ∃! b ∈ c, a ∈ b) {x : α} {b b' : Set α}
    (hc : b ∈ c) (hb : x ∈ b) (hc' : b' ∈ c) (hb' : x ∈ b') : b = b' :=
  sorry

/-! ### From a partition to an equivalence relation -/

/-- The relation "every member of `c` containing `x` contains `y`": an equivalence relation when
every element lies in exactly one member of `c`. -/
def mkClasses (c : Set (Set α)) (H : ∀ a, ∃! b ∈ c, a ∈ b) : Setoid α :=
  sorry

-- the interface: the only lemma that looks inside `mkClasses` (not in Mathlib, where it unfolds
-- by `Iff.rfl`)
theorem mkClasses_iff {c : Set (Set α)} {H : ∀ a, ∃! b ∈ c, a ∈ b} {x y : α} :
    mkClasses c H x y ↔ ∀ s, s ∈ c → x ∈ s → y ∈ s :=
  sorry

/-! ### From an equivalence relation to a partition -/

/-- The equivalence classes of `r`: the sets `{x | r x y}`, one for each `y`. -/
def classes (r : Setoid α) : Set (Set α) :=
  sorry

-- the interface: the only lemma that looks inside `classes` (not in Mathlib, where it unfolds by
-- `Iff.rfl`)
theorem mem_classes_iff {r : Setoid α} {s : Set α} : s ∈ classes r ↔ ∃ y, s = {x | r x y} :=
  sorry

theorem mem_classes (r : Setoid α) (y : α) : {x | r x y} ∈ classes r :=
  sorry

-- no class is empty
theorem empty_notMem_classes {r : Setoid α} : ∅ ∉ classes r :=
  sorry

-- every element lies in exactly one class
theorem classes_eqv_classes {r : Setoid α} (a : α) : ∃! b ∈ classes r, a ∈ b :=
  sorry

theorem eq_of_mem_classes {r : Setoid α} {x : α} {b : Set α} (hc : b ∈ classes r) (hb : x ∈ b)
    {b' : Set α} (hc' : b' ∈ classes r) (hb' : x ∈ b') : b = b' :=
  sorry

/-! ### Partitions -/

/-- `c` partitions `α`: no member is empty, and every element lies in exactly one member. -/
def IsPartition (c : Set (Set α)) : Prop :=
  sorry

-- the interface (not in Mathlib, where `IsPartition` unfolds by `Iff.rfl`)
theorem isPartition_iff {c : Set (Set α)} : IsPartition c ↔ ∅ ∉ c ∧ ∀ a, ∃! b ∈ c, a ∈ b :=
  sorry

-- Dummit's (1): the classes of an equivalence relation partition `α`
theorem isPartition_classes (r : Setoid α) : IsPartition (classes r) :=
  sorry

theorem nonempty_of_mem_partition {c : Set (Set α)} (hc : IsPartition c) {s : Set α} (h : s ∈ c) :
    s.Nonempty :=
  sorry

/-! ### The two constructions undo each other -/

-- a member of the partition is the class of any of its elements
theorem eq_eqv_class_of_mem {c : Set (Set α)} (H : ∀ a, ∃! b ∈ c, a ∈ b) {s : Set α} {y : α}
    (hs : s ∈ c) (hy : y ∈ s) : s = {x | mkClasses c H x y} :=
  sorry

-- relation → partition → relation gives back `r`
theorem mkClasses_classes (r : Setoid α) : mkClasses (classes r) classes_eqv_classes = r :=
  sorry

-- Dummit's (2): partition → relation → partition gives back `c`
theorem classes_mkClasses (c : Set (Set α)) (hc : IsPartition c) :
    classes (mkClasses c (isPartition_iff.mp hc).2) = c :=
  sorry

/-! ### More on classes -/

theorem eq_iff_classes_eq {r₁ r₂ : Setoid α} :
    r₁ = r₂ ↔ ∀ x, {y | r₁ x y} = {y | r₂ x y} :=
  sorry

-- (Mathlib: `r.classes`; dot notation would look in the root `Setoid` namespace)
theorem rel_iff_exists_classes (r : Setoid α) {x y : α} :
    r x y ↔ ∃ c ∈ classes r, x ∈ c ∧ y ∈ c :=
  sorry

theorem classes_inj {r₁ r₂ : Setoid α} : r₁ = r₂ ↔ classes r₁ = classes r₂ :=
  sorry

theorem eqv_class_mem {c : Set (Set α)} (H : ∀ a, ∃! b ∈ c, a ∈ b) {y : α} :
    {x | mkClasses c H x y} ∈ c :=
  sorry

theorem eqv_class_mem' {c : Set (Set α)} (H : ∀ a, ∃! b ∈ c, a ∈ b) {x : α} :
    {y : α | mkClasses c H x y} ∈ c :=
  sorry

theorem sUnion_classes (r : Setoid α) : ⋃₀ classes r = Set.univ :=
  sorry

theorem IsPartition.sUnion_eq_univ {c : Set (Set α)} (hc : IsPartition c) : ⋃₀ c = Set.univ :=
  sorry

-- (Mathlib: `hc.2`, where `IsPartition` unfolds)
theorem exists_of_mem_partition {c : Set (Set α)} (hc : IsPartition c) {s : Set α} (hs : s ∈ c) :
    ∃ y, s = {x | mkClasses c (isPartition_iff.mp hc).2 x y} :=
  sorry

end Setoid

end My
