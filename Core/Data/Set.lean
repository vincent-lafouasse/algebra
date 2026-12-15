import Core.Order.Defs.PartialOrder
import Core.Order.Notation

/-! # Sets

Mathlib: `Mathlib/Data/Set/Defs.lean`, `Mathlib/Data/Set/Basic.lean`, with
`Mathlib/Data/Set/Operations.lean` and `Mathlib/Data/Set/Insert.lean` flattened in.

A set of elements of `α` is a predicate on `α`, wrapped in a structure: `Set.ofPred p` builds
one, and the field `s.Mem` gets the predicate back. Being a structure (not `def Set := α → Prop`),
`Set α` does not unfold to a function. -/

universe u v w

namespace My

structure Set (α : Type u) where ofPred ::
  protected Mem : α → Prop

namespace Set

variable {α : Type u}

instance : Membership α (Set α) :=
  Membership.mk Set.Mem

theorem mem_eq_mem {s : Set α} {a : α} : s.Mem a = (a ∈ s) :=
  rfl

/-- `{x | p x}` -/
syntax "{" ident " | " term "}" : term

/-- `{x : α | p x}` -/
syntax "{" ident " : " term " | " term "}" : term

macro_rules
  | `({$x:ident | $p}) => `(ofPred λ $x:ident => $p)
  | `({$x:ident : $t | $p}) => `(ofPred λ $x:ident : $t => $p)

-- the defining property of `{x | p x}`
theorem mem_ofPred_eq {x : α} {p : α → Prop} : (x ∈ {y | p y}) = p x :=
  rfl

theorem ext {s t : Set α} (h : ∀ x, x ∈ s ↔ x ∈ t) : s = t := by
  obtain ⟨sp⟩ := s
  obtain ⟨tp⟩ := t
  have he : sp = tp := by
    funext x
    simp only [← mem_eq_mem] at h
    exact propext (h x)
  exact congrArg ofPred he

-- `ext` and its converse: two sets are equal exactly when they have the same elements
theorem ext_iff {s t : Set α} : s = t ↔ ∀ x, x ∈ s ↔ x ∈ t := by
  refine Iff.intro ?_ Set.ext
  intro he x
  replace he : s.Mem = t.Mem := congrArg Set.Mem he
  exact Iff.of_eq <| congrFun he x

-- named, as in Mathlib, so that `⊆` has a definition of its own (`Subset.refl` etc. are about it)
protected def Subset (s₁ s₂ : Set α) : Prop :=
  ∀ ⦃a⦄, a ∈ s₁ → a ∈ s₂

-- `≤` first, then `⊆` as the same relation (Mathlib's order)
instance : LE (Set α) :=
  LE.mk Set.Subset

instance : HasSubset (Set α) :=
  HasSubset.mk Set.Subset

theorem subset_def {s t : Set α} : (s ⊆ t) = ∀ x, x ∈ s → x ∈ t :=
  rfl

theorem le_eq_subset : ((· ≤ ·) : Set α → Set α → Prop) = (· ⊆ ·) :=
  rfl

theorem le_iff_subset {s t : Set α} : s ≤ t ↔ s ⊆ t :=
  Iff.rfl

-- `{a}`
instance : Singleton α (Set α) :=
  Singleton.mk <| λ a => {x | x = a}

theorem mem_singleton_iff {a b : α} : a ∈ ({b} : Set α) ↔ a = b :=
  Iff.rfl

def univ : Set α :=
  {_x | True}

theorem mem_univ (x : α) : x ∈ (univ : Set α) :=
  trivial

-- `∅`
instance : EmptyCollection (Set α) :=
  EmptyCollection.mk {_x | False}

theorem mem_empty_iff_false (x : α) : x ∈ (∅ : Set α) ↔ False :=
  Iff.rfl

/-! ### A set as a type

`↥s` is the subtype `{x // x ∈ s}`: an element is a value with a proof that it lies in `s`
(the same move as `↥H` for a subgroup). -/

-- (Mathlib: `Set.Elem`, with the same coercion)
-- (Mathlib: `Data/Set/CoeSort.lean`)
@[coe, reducible]
def Elem (s : Set α) : Type u :=
  { x // x ∈ s }

instance : CoeSort (Set α) (Type u) :=
  CoeSort.mk Elem

/-! ### `⊆` is a partial order -/

protected theorem Subset.refl (s : Set α) : s ⊆ s := λ _ h => h

protected theorem Subset.trans {s t u : Set α} (hst : s ⊆ t) (htu : t ⊆ u) : s ⊆ u := λ _ hs =>
  hs |> hst |> htu

-- double inclusion
protected theorem Subset.antisymm {s t : Set α} (hst : s ⊆ t) (hts : t ⊆ s) : s = t :=
  Set.ext λ x => Iff.intro (@hst x) (@hts x)

-- so the general order lemmas (`le_trans`, `le_antisymm`, `GaloisConnection`, …) apply to sets
-- (Mathlib: from `Set.instBooleanAlgebra`, in `Mathlib/Order/BooleanAlgebra/Set.lean`)
instance : PartialOrder (Set α) := by
  let pre_order : Preorder (Set α) := { le_refl := Subset.refl, le_trans := @Subset.trans α }
  exact @PartialOrder.mk (Set α) pre_order (@Subset.antisymm α)

theorem subset_univ (s : Set α) : s ⊆ univ := λ x _ => mem_univ x

-- (Mathlib: `Mathlib/Data/Set/Basic.lean`)
theorem eq_univ_iff_forall {s : Set α} : s = univ ↔ ∀ x, x ∈ s := by
  rw [@ext_iff]
  exact forall_congr' λ x => iff_true_right trivial

theorem empty_subset (s : Set α) : ∅ ⊆ s :=
  nofun

/-! ### `∩`, `∪`, `\`

Core provides the notation classes `Inter`, `Union` and `SDiff`. -/

instance : Inter (Set α) :=
  Inter.mk λ (s t : Set α) => {x | x ∈ s ∧ x ∈ t}

instance : Union (Set α) :=
  Union.mk λ (s t : Set α) => {x | x ∈ s ∨ x ∈ t}

instance : SDiff (Set α) :=
  SDiff.mk λ (s t : Set α) => {x | x ∈ s ∧ ¬x ∈ t}

-- the interface: membership in `∩`, `∪`, `\`
theorem mem_inter_iff (x : α) (s t : Set α) : x ∈ s ∩ t ↔ x ∈ s ∧ x ∈ t :=
  Iff.rfl

-- the introduction form
theorem mem_inter {x : α} {a b : Set α} (ha : x ∈ a) (hb : x ∈ b) : x ∈ a ∩ b :=
  mem_inter_iff x a b |> Iff.mpr <| And.intro ha hb

theorem mem_union (x : α) (s t : Set α) : x ∈ s ∪ t ↔ x ∈ s ∨ x ∈ t :=
  Iff.rfl

theorem mem_sdiff {s t : Set α} (x : α) : x ∈ s \ t ↔ x ∈ s ∧ x ∉ t :=
  Iff.rfl

-- `s ∩ t` is the largest set inside both
theorem inter_subset_left {s t : Set α} : s ∩ t ⊆ s := λ _ h => h.left

theorem inter_subset_right {s t : Set α} : s ∩ t ⊆ t := λ _ h => h.right

theorem subset_inter {r s t : Set α} (hrs : r ⊆ s) (hrt : r ⊆ t) : r ⊆ s ∩ t := λ _ hr =>
  And.intro (hrs hr) (hrt hr)

-- `s ∪ t` is the smallest set containing both
theorem subset_union_left {s t : Set α} : s ⊆ s ∪ t := λ _ hs => Or.inl hs

theorem subset_union_right {s t : Set α} : t ⊆ s ∪ t := λ _ hs => Or.inr hs

theorem union_subset {r s t : Set α} (hsr : s ⊆ r) (htr : t ⊆ r) : s ∪ t ⊆ r := λ _ hst =>
  Or.elim hst (λ hs => hsr hs) (λ ht => htr ht)

theorem inter_comm (s t : Set α) : s ∩ t = t ∩ s := by
  apply Set.ext
  intro x
  rw [mem_inter_iff]
  rw [mem_inter_iff]
  rw [And.comm]

theorem union_comm (s t : Set α) : s ∪ t = t ∪ s := by
  apply Set.ext
  intro x
  rw [mem_union]
  rw [mem_union]
  rw [Or.comm]

-- (Mathlib: `Order/BooleanAlgebra/Set.lean`)
theorem sdiff_subset {s t : Set α} : s \ t ⊆ s := λ x h =>
  h |> (x |> mem_sdiff |> Iff.mp) |> And.left

/-! ### Nonempty sets

Mathlib: `Mathlib/Data/Set/Defs.lean` (`Set.Nonempty`). -/

-- `s` has an element
protected def Nonempty (s : Set α) : Prop :=
  ∃ x : α, x ∈ s

theorem nonempty_def {s : Set α} : s.Nonempty ↔ ∃ x, x ∈ s :=
  Iff.rfl

/-! ### Images, preimages, ranges

Mathlib: `Mathlib/Data/Set/Operations.lean`. The lemmas are in `Data/Set/Image`. -/

section Image

variable {β : Type v} {f : α → β}

def image (f : α → β) (s : Set α) : Set β :=
  {b | ∃ a, a ∈ s ∧ f a = b}

def preimage (f : α → β) (t : Set β) : Set α :=
  {a | f a ∈ t}

/-- `f '' s`: the image of `s` under `f` -/
infixl:80 " '' " => image

/-- `f ⁻¹' t`: the preimage of `t` under `f` -/
infixl:80 " ⁻¹' " => preimage

/-! ### Membership: the interface -/

-- `∃ x ∈ s, P` is `∃ x, x ∈ s ∧ P`
theorem mem_image (f : α → β) (s : Set α) (y : β) : y ∈ f '' s ↔ ∃ x ∈ s, f x = y :=
  Iff.rfl

theorem mem_image_of_mem (f : α → β) {x : α} {s : Set α} (h : x ∈ s) : f x ∈ f '' s :=
  ⟨x, ⟨h, rfl⟩⟩

theorem mem_preimage {t : Set β} {a : α} : a ∈ f ⁻¹' t ↔ f a ∈ t :=
  Iff.rfl

end Image

/-! ### Ranges -/

section Range

variable {ι : Sort w} {β : Type v} {f : ι → β}

def range (f : ι → β) : Set β :=
  {b | ∃ a, f a = b}

theorem mem_range {y : β} : y ∈ range f ↔ ∃ x, f x = y :=
  Iff.rfl

theorem mem_range_self (x : ι) : f x ∈ range f :=
  ⟨x, rfl⟩

/-! ### Corestriction to the range -/

def rangeFactorization (f : ι → β) : ι → range f := λ x => ⟨f x, ⟨x, rfl⟩⟩

theorem rangeFactorization_surjective (f : ι → β) : Function.Surjective (rangeFactorization f) :=
  λ ⟨_, ⟨x, hx⟩⟩ => Exists.intro x <| Subtype.ext hx

end Range

/-! ### Complements -/

instance : Compl (Set α) where
  compl s := {x | x ∉ s}

-- the interface (Mathlib: `Mathlib/Data/Set/Operations.lean`)
theorem mem_compl_iff (s : Set α) (x : α) : x ∈ sᶜ ↔ x ∉ s :=
  Iff.rfl

/-! ### Membership and inclusion

Mathlib: `Mathlib/Data/Set/Basic.lean`, as the rest of this file. -/

section Basic

variable {s t u s₁ s₂ t₁ t₂ : Set α} {a : α}

theorem mem_of_mem_of_subset {x : α} {s t : Set α} (hx : x ∈ s) (h : s ⊆ t) : x ∈ t :=
  sorry

theorem Subset.rfl {s : Set α} : s ⊆ s :=
  sorry

theorem mem_of_eq_of_mem {x y : α} {s : Set α} (hx : x = y) (h : y ∈ s) : x ∈ s :=
  sorry

theorem Subset.antisymm_iff {a b : Set α} : a = b ↔ a ⊆ b ∧ b ⊆ a :=
  sorry

theorem eq_of_subset_of_subset {a b : Set α} : a ⊆ b → b ⊆ a → a = b :=
  sorry

theorem mem_of_subset_of_mem {s₁ s₂ : Set α} {a : α} (h : s₁ ⊆ s₂) : a ∈ s₁ → a ∈ s₂ :=
  sorry

theorem notMem_subset (h : s ⊆ t) : a ∉ t → a ∉ s :=
  sorry

theorem not_subset : ¬s ⊆ t ↔ ∃ a ∈ s, a ∉ t :=
  sorry

theorem not_subset_iff_exists_mem_notMem {s t : Set α} : ¬s ⊆ t ↔ ∃ x, x ∈ s ∧ x ∉ t :=
  sorry

/-! ### The empty set and nonempty sets -/

theorem notMem_empty (x : α) : x ∉ (∅ : Set α) :=
  sorry

theorem nonempty_of_mem {x : α} (h : x ∈ s) : s.Nonempty :=
  sorry

theorem Nonempty.mono (ht : s ⊆ t) (hs : s.Nonempty) : t.Nonempty :=
  sorry

theorem Nonempty.not_subset_empty : s.Nonempty → ¬s ⊆ ∅ :=
  sorry

theorem nonempty_of_not_subset (h : ¬s ⊆ t) : (s \ t).Nonempty :=
  sorry

theorem Nonempty.inl (hs : s.Nonempty) : (s ∪ t).Nonempty :=
  sorry

theorem Nonempty.inr (ht : t.Nonempty) : (s ∪ t).Nonempty :=
  sorry

theorem union_nonempty : (s ∪ t).Nonempty ↔ s.Nonempty ∨ t.Nonempty :=
  sorry

theorem Nonempty.left (h : (s ∩ t).Nonempty) : s.Nonempty :=
  sorry

theorem Nonempty.right (h : (s ∩ t).Nonempty) : t.Nonempty :=
  sorry

theorem univ_nonempty [Nonempty α] : (univ : Set α).Nonempty :=
  sorry

theorem subset_empty_iff {s : Set α} : s ⊆ ∅ ↔ s = ∅ :=
  sorry

theorem eq_empty_iff_forall_notMem {s : Set α} : s = ∅ ↔ ∀ x, x ∉ s :=
  sorry

theorem eq_empty_of_forall_notMem (h : ∀ x, x ∉ s) : s = ∅ :=
  sorry

theorem eq_empty_of_subset_empty {s : Set α} : s ⊆ ∅ → s = ∅ :=
  sorry

theorem not_nonempty_iff_eq_empty : ¬s.Nonempty ↔ s = ∅ :=
  sorry

theorem nonempty_iff_ne_empty : s.Nonempty ↔ s ≠ ∅ :=
  sorry

theorem not_nonempty_empty : ¬(∅ : Set α).Nonempty :=
  sorry

theorem eq_empty_or_nonempty (s : Set α) : s = ∅ ∨ s.Nonempty :=
  sorry

/-! ### The universal set -/

theorem univ_subset_iff {s : Set α} : univ ⊆ s ↔ s = univ :=
  sorry

theorem eq_univ_of_forall {s : Set α} : (∀ x, x ∈ s) → s = univ :=
  sorry

theorem eq_univ_of_subset (h : s ⊆ t) (hs : s = univ) : t = univ :=
  sorry

theorem ne_univ_iff_exists_notMem (s : Set α) : s ≠ univ ↔ ∃ a, a ∉ s :=
  sorry

/-! ### Union -/

theorem mem_union_left {x : α} {a : Set α} (b : Set α) : x ∈ a → x ∈ a ∪ b :=
  sorry

theorem mem_union_right {x : α} {b : Set α} (a : Set α) : x ∈ b → x ∈ a ∪ b :=
  sorry

theorem union_self (a : Set α) : a ∪ a = a :=
  sorry

theorem union_empty (a : Set α) : a ∪ ∅ = a :=
  sorry

theorem empty_union (a : Set α) : ∅ ∪ a = a :=
  sorry

theorem union_assoc (a b c : Set α) : a ∪ b ∪ c = a ∪ (b ∪ c) :=
  sorry

theorem union_left_comm (s₁ s₂ s₃ : Set α) : s₁ ∪ (s₂ ∪ s₃) = s₂ ∪ (s₁ ∪ s₃) :=
  sorry

theorem union_right_comm (s₁ s₂ s₃ : Set α) : s₁ ∪ s₂ ∪ s₃ = s₁ ∪ s₃ ∪ s₂ :=
  sorry

theorem union_eq_left {s t : Set α} : s ∪ t = s ↔ t ⊆ s :=
  sorry

theorem union_eq_right {s t : Set α} : s ∪ t = t ↔ s ⊆ t :=
  sorry

theorem union_subset_iff {s t u : Set α} : s ∪ t ⊆ u ↔ s ⊆ u ∧ t ⊆ u :=
  sorry

theorem union_subset_union (h₁ : s₁ ⊆ s₂) (h₂ : t₁ ⊆ t₂) : s₁ ∪ t₁ ⊆ s₂ ∪ t₂ :=
  sorry

theorem union_subset_union_left (t : Set α) (h : s₁ ⊆ s₂) : s₁ ∪ t ⊆ s₂ ∪ t :=
  sorry

theorem union_subset_union_right (s : Set α) (h : t₁ ⊆ t₂) : s ∪ t₁ ⊆ s ∪ t₂ :=
  sorry

theorem subset_union_of_subset_left (h : s ⊆ t) (u : Set α) : s ⊆ t ∪ u :=
  sorry

theorem subset_union_of_subset_right (h : s ⊆ u) (t : Set α) : s ⊆ t ∪ u :=
  sorry

theorem union_empty_iff {s t : Set α} : s ∪ t = ∅ ↔ s = ∅ ∧ t = ∅ :=
  sorry

theorem union_univ (s : Set α) : s ∪ univ = univ :=
  sorry

theorem univ_union (s : Set α) : univ ∪ s = univ :=
  sorry

/-! ### Intersection -/

theorem mem_of_mem_inter_left {x : α} {a b : Set α} (h : x ∈ a ∩ b) : x ∈ a :=
  sorry

theorem mem_of_mem_inter_right {x : α} {a b : Set α} (h : x ∈ a ∩ b) : x ∈ b :=
  sorry

theorem inter_self (a : Set α) : a ∩ a = a :=
  sorry

theorem inter_empty (a : Set α) : a ∩ ∅ = ∅ :=
  sorry

theorem empty_inter (a : Set α) : ∅ ∩ a = ∅ :=
  sorry

theorem inter_assoc (a b c : Set α) : a ∩ b ∩ c = a ∩ (b ∩ c) :=
  sorry

theorem inter_left_comm (s₁ s₂ s₃ : Set α) : s₁ ∩ (s₂ ∩ s₃) = s₂ ∩ (s₁ ∩ s₃) :=
  sorry

theorem inter_right_comm (s₁ s₂ s₃ : Set α) : s₁ ∩ s₂ ∩ s₃ = s₁ ∩ s₃ ∩ s₂ :=
  sorry

theorem subset_inter_iff {s t r : Set α} : r ⊆ s ∩ t ↔ r ⊆ s ∧ r ⊆ t :=
  sorry

theorem inter_eq_left : s ∩ t = s ↔ s ⊆ t :=
  sorry

theorem inter_eq_right : s ∩ t = t ↔ t ⊆ s :=
  sorry

theorem inter_univ (a : Set α) : a ∩ univ = a :=
  sorry

theorem univ_inter (a : Set α) : univ ∩ a = a :=
  sorry

theorem inter_subset_inter (h₁ : s₁ ⊆ t₁) (h₂ : s₂ ⊆ t₂) : s₁ ∩ s₂ ⊆ t₁ ∩ t₂ :=
  sorry

theorem inter_subset_inter_left (u : Set α) (H : s ⊆ t) : s ∩ u ⊆ t ∩ u :=
  sorry

theorem inter_subset_inter_right (u : Set α) (H : s ⊆ t) : u ∩ s ⊆ u ∩ t :=
  sorry

theorem union_inter_cancel_left : (s ∪ t) ∩ s = s :=
  sorry

theorem union_inter_cancel_right : (s ∪ t) ∩ t = t :=
  sorry

/-! ### Distributivity -/

theorem inter_union_distrib_left (s t u : Set α) : s ∩ (t ∪ u) = s ∩ t ∪ s ∩ u :=
  sorry

theorem union_inter_distrib_right (s t u : Set α) : (s ∪ t) ∩ u = s ∩ u ∪ t ∩ u :=
  sorry

theorem union_inter_distrib_left (s t u : Set α) : s ∪ t ∩ u = (s ∪ t) ∩ (s ∪ u) :=
  sorry

theorem inter_union_distrib_right (s t u : Set α) : s ∩ t ∪ u = (s ∪ u) ∩ (t ∪ u) :=
  sorry

end Basic

end Set

end My
