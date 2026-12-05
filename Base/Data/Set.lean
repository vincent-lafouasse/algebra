import Base.Order.Defs.PartialOrder

/-! # Sets

Mathlib: `Mathlib/Data/Set/Defs.lean`, `Mathlib/Data/Set/Basic.lean`.

A set of elements of `α` is a predicate on `α`, wrapped in a structure: `Set.ofPred p` builds
one, and the field `s.Mem` gets the predicate back. Being a structure (not `def Set := α → Prop`,
Mathlib's shape before 2026), `Set α` does not unfold to a function: go through `a ∈ s` and
`{x | p x}` (which is `ofPred`), and use the `mem_` lemmas.

Images and preimages are in `Base/Data/Set/Image.lean`, functions between sets (`MapsTo`,
`InjOn`, `BijOn`, …) in `Base/Data/Set/Function.lean`. -/

universe u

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

-- the defining property of `{x | p x}` (an `=` of Props, so it `rw`s like an iff)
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

-- `≤` first, then `⊆` as the same relation (Mathlib's order: it helps the unifier when lattice
-- lemmas meet subset hypotheses). `s ≤ t` and `s ⊆ t` are interchangeable by `Iff.rfl`.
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

-- (Mathlib: `Set.Elem`, with the same coercion). Reducible, as in Mathlib, so that instances
-- for subtypes (e.g. the order `Subtype.le`) apply to `↥s`; `coe` makes goals print `↥s`
-- instead of `Set.Elem s`.
@[coe, reducible]
def Elem (s : Set α) : Type u :=
  { x // x ∈ s }

instance : CoeSort (Set α) (Type u) :=
  CoeSort.mk Elem

/-! ### `⊆` is a partial order

There is no dot notation on `h : s ⊆ t` (its head is `HasSubset.Subset`, not `Set`): write
`Subset.trans h h'`. -/

protected theorem Subset.refl (s : Set α) : s ⊆ s := λ _ h => h

protected theorem Subset.trans {s t u : Set α} (hst : s ⊆ t) (htu : t ⊆ u) : s ⊆ u := λ _ hs =>
  hs |> hst |> htu

-- the way to prove two sets equal by double inclusion
protected theorem Subset.antisymm {s t : Set α} (hst : s ⊆ t) (hts : t ⊆ s) : s = t :=
  Set.ext λ x => Iff.intro (@hst x) (@hts x)

-- so the general order lemmas (`le_trans`, `le_antisymm`, `GaloisConnection`, …) apply to sets
-- (Mathlib: from `Set.instBooleanAlgebra`, in `Mathlib/Order/BooleanAlgebra/Set.lean`)
instance : PartialOrder (Set α) := by
  let pre_order : Preorder (Set α) := Preorder.mk Subset.refl (@Subset.trans α)
  exact @PartialOrder.mk (Set α) pre_order (@Subset.antisymm α)

theorem subset_univ (s : Set α) : s ⊆ univ := λ x _ => mem_univ x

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

-- the introduction form: everything implicit, inferred from the two memberships
theorem mem_inter {x : α} {a b : Set α} (ha : x ∈ a) (hb : x ∈ b) : x ∈ a ∩ b :=
  mem_inter_iff x a b |> Iff.mpr <| And.intro ha hb

theorem mem_union (x : α) (s t : Set α) : x ∈ s ∪ t ↔ x ∈ s ∨ x ∈ t :=
  Iff.rfl

-- (`mem_diff` until 2026)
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

-- (`diff_subset` until 2026)
theorem sdiff_subset {s t : Set α} : s \ t ⊆ s := λ x h =>
  h |> (x |> mem_sdiff |> Iff.mp) |> And.left

/-! ### Nonempty sets, pairwise relations

Mathlib: `Mathlib/Data/Set/Defs.lean` (`Set.Nonempty`), `Mathlib/Logic/Pairwise.lean`
(`Set.Pairwise`). Needed by bounds (`BddAbove`) and chains (`IsChain`, for Zorn).
`pairwise_def` is not in Mathlib, where `Set.Pairwise` unfolds by `Iff.rfl`. -/

-- `s` has an element (Mathlib prefers it to `s ≠ ∅`: it is positive, and gives a witness)
protected def Nonempty (s : Set α) : Prop :=
  ∃ x : α, x ∈ s

-- `r` holds between any two *distinct* elements of `s`
protected def Pairwise (s : Set α) (r : α → α → Prop) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → x ≠ y → r x y

theorem nonempty_def {s : Set α} : s.Nonempty ↔ ∃ x, x ∈ s :=
  Iff.rfl

-- (not in Mathlib, where `Set.Pairwise` unfolds by `Iff.rfl`)
theorem pairwise_def {s : Set α} {r : α → α → Prop} :
    s.Pairwise r ↔ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → x ≠ y → r x y :=
  Iff.rfl

end Set

end My
