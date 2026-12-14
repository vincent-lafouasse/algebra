import Core.Order.Monotone.Defs
import Core.Order.BoundedOrder
import Core.Logic.Function

/-! # Galois connections

Mathlib: `Mathlib/Order/GaloisConnection/Defs.lean`.

`GaloisConnection l u`: `l a ≤ b ↔ a ≤ u b`. `l` is the left adjoint, `u` the right adjoint.
Examples: image and preimage of sets (`Set.image_subset_iff`), `map f` and `comap f` of
subgroups (`Subgroup.gc_map_comap`), `closure` and the carrier of a subgroup.

Consequences:
- `le_u_l : a ≤ u (l a)` and `l_u_le : l (u b) ≤ b`;
- `monotone_l`, `monotone_u`;
- in a partial order, `u (l (u b)) = u b` and `l (u (l a)) = l a`.

A Galois *insertion* is a connection where `l ∘ u` is the identity: `β` sits inside `α` as the
"closed" elements. `closure` and the carrier make `Subgroup G` one inside `Set G`
(`Subgroup.gi`). The
`choice` field lets `l` be computed on elements already known to be closed. A Galois
*coinsertion* is the dual.

Not here: `GaloisConnection.dual`, `dfun`, `liftOrderBot`, the `OrderDual` constructions, and
the `l_comm`/`u_comm` lemmas. -/

universe u v w

namespace My

variable {α : Type u} {β : Type v} {γ : Type w}

def GaloisConnection [Preorder α] [Preorder β] (l : α → β) (u : β → α) : Prop :=
  ∀ a b, l a ≤ b ↔ a ≤ u b

namespace GaloisConnection

section

variable [Preorder α] [Preorder β] {l : α → β} {u : β → α}

-- a pair of monotone maps with the two inequalities is a Galois connection
theorem monotone_intro (hu : Monotone u) (hl : Monotone l) (h_u_l : ∀ a, a ≤ u (l a))
    (h_l_u : ∀ a, l (u a) ≤ a) : GaloisConnection l u :=
  sorry

variable (gc : GaloisConnection l u)

include gc

theorem le_iff_le {a : α} {b : β} : l a ≤ b ↔ a ≤ u b :=
  sorry

theorem l_le {a : α} {b : β} : a ≤ u b → l a ≤ b :=
  sorry

theorem le_u {a : α} {b : β} : l a ≤ b → a ≤ u b :=
  sorry

-- the unit
theorem le_u_l (a : α) : a ≤ u (l a) :=
  sorry

-- the counit
theorem l_u_le (b : β) : l (u b) ≤ b :=
  sorry

theorem monotone_u : Monotone u :=
  sorry

theorem monotone_l : Monotone l :=
  sorry

end

section PartialOrder

variable [PartialOrder α] [PartialOrder β] {l : α → β} {u : β → α} (gc : GaloisConnection l u)

include gc

theorem u_l_u_eq_u (b : β) : u (l (u b)) = u b :=
  sorry

theorem l_u_l_eq_l (a : α) : l (u (l a)) = l a :=
  sorry

end PartialOrder

/-! ### More consequences -/

section More

variable [Preorder α] [Preorder β] {l : α → β} {u : β → α} (gc : GaloisConnection l u)

include gc

theorem monotone_l_comp_u : Monotone (l ∘ u) :=
  sorry

theorem monotone_u_comp_l : Monotone (u ∘ l) :=
  sorry

theorem le_u_l_trans {x y z : α} (hxy : x ≤ u (l y)) (hyz : y ≤ u (l z)) : x ≤ u (l z) :=
  sorry

theorem l_u_le_trans {x y z : β} (hxy : l (u x) ≤ y) (hyz : l (u y) ≤ z) : l (u x) ≤ z :=
  sorry

end More

section PartialOrderLeft

variable [PartialOrder α] [Preorder β] {l : α → β} {u : β → α} (gc : GaloisConnection l u)

include gc

theorem u_l_u_eq_u' : u ∘ l ∘ u = u :=
  sorry

theorem u_unique {l' : α → β} {u' : β → α} (gc' : GaloisConnection l' u')
    (hl : ∀ a, l a = l' a) {b : β} : u b = u' b :=
  sorry

theorem exists_eq_u (a : α) : (∃ b : β, a = u b) ↔ a = u (l a) :=
  sorry

theorem u_eq {z : α} {y : β} : u y = z ↔ ∀ x, x ≤ z ↔ l x ≤ y :=
  sorry

end PartialOrderLeft

section PartialOrderRight

variable [Preorder α] [PartialOrder β] {l : α → β} {u : β → α} (gc : GaloisConnection l u)

include gc

theorem l_u_l_eq_l' : l ∘ u ∘ l = l :=
  sorry

theorem l_unique {l' : α → β} {u' : β → α} (gc' : GaloisConnection l' u')
    (hu : ∀ b, u b = u' b) {a : α} : l a = l' a :=
  sorry

theorem exists_eq_l (b : β) : (∃ a : α, b = l a) ↔ b = l (u b) :=
  sorry

theorem l_eq {x : α} {z : β} : l x = z ↔ ∀ y, z ≤ y ↔ x ≤ u y :=
  sorry

end PartialOrderRight

section Bounded

theorem u_eq_top [PartialOrder α] [Preorder β] [OrderTop α] {l : α → β} {u : β → α}
    (gc : GaloisConnection l u) {x : β} : u x = ⊤ ↔ l ⊤ ≤ x :=
  sorry

theorem l_eq_bot [Preorder α] [PartialOrder β] [OrderBot β] {l : α → β} {u : β → α}
    (gc : GaloisConnection l u) {x : α} : l x = ⊥ ↔ x ≤ u ⊥ :=
  sorry

theorem u_top [PartialOrder α] [Preorder β] [OrderTop α] [OrderTop β] {l : α → β} {u : β → α}
    (gc : GaloisConnection l u) : u ⊤ = ⊤ :=
  sorry

theorem l_bot [Preorder α] [PartialOrder β] [OrderBot α] [OrderBot β] {l : α → β} {u : β → α}
    (gc : GaloisConnection l u) : l ⊥ = ⊥ :=
  sorry

theorem u_l_top [PartialOrder α] [Preorder β] [OrderTop α] {l : α → β} {u : β → α}
    (gc : GaloisConnection l u) : u (l ⊤) = ⊤ :=
  sorry

theorem l_u_bot [Preorder α] [PartialOrder β] [OrderBot β] {l : α → β} {u : β → α}
    (gc : GaloisConnection l u) : l (u ⊥) = ⊥ :=
  sorry

end Bounded

theorem lt_iff_lt [LinearOrder α] [LinearOrder β] {l : α → β} {u : β → α}
    (gc : GaloisConnection l u) {a : α} {b : β} : b < l a ↔ u b < a :=
  sorry

/-! ### Constructions -/

protected theorem id [Preorder α] : GaloisConnection (id : α → α) (id : α → α) :=
  sorry

-- adjoints compose (in opposite orders)
protected theorem compose [Preorder α] [Preorder β] [Preorder γ] {l1 : α → β} {u1 : β → α}
    {l2 : β → γ} {u2 : γ → β} (gc1 : GaloisConnection l1 u1) (gc2 : GaloisConnection l2 u2) :
    GaloisConnection (l2 ∘ l1) (u1 ∘ u2) :=
  sorry

end GaloisConnection

/-! ### Galois insertions -/

structure GaloisInsertion [Preorder α] [Preorder β] (l : α → β) (u : β → α) where
  choice : ∀ x : α, u (l x) ≤ x → β
  gc : GaloisConnection l u
  le_l_u : ∀ x, x ≤ l (u x)
  choice_eq : ∀ a h, choice a h = l a

-- a connection with `b ≤ l (u b)` is an insertion (`choice` is just `l`)
def GaloisConnection.toGaloisInsertion [Preorder α] [Preorder β] {l : α → β} {u : β → α}
    (gc : GaloisConnection l u) (h : ∀ b, b ≤ l (u b)) : GaloisInsertion l u :=
  sorry

namespace GaloisInsertion

variable [Preorder α] [PartialOrder β] {l : α → β} {u : β → α}

theorem l_u_eq (gi : GaloisInsertion l u) (b : β) : l (u b) = b :=
  sorry

theorem leftInverse_l_u (gi : GaloisInsertion l u) : Function.LeftInverse l u :=
  sorry

theorem l_surjective (gi : GaloisInsertion l u) : Function.Surjective l :=
  sorry

theorem u_injective (gi : GaloisInsertion l u) : Function.Injective u :=
  sorry

theorem u_le_u_iff (gi : GaloisInsertion l u) {a b : β} : u a ≤ u b ↔ a ≤ b :=
  sorry

end GaloisInsertion

namespace GaloisInsertion

theorem l_top [Preorder α] [PartialOrder β] [OrderTop α] [OrderTop β] {l : α → β} {u : β → α}
    (gi : GaloisInsertion l u) : l ⊤ = ⊤ :=
  sorry

theorem strictMono_u [Preorder α] [Preorder β] {l : α → β} {u : β → α}
    (gi : GaloisInsertion l u) : StrictMono u :=
  sorry

end GaloisInsertion

-- a Galois insertion with `choice` given by `l`
def GaloisInsertion.monotoneIntro [Preorder α] [Preorder β] {l : α → β} {u : β → α}
    (hu : Monotone u) (hl : Monotone l) (h_u_l : ∀ a, a ≤ u (l a)) (h_l_u : ∀ b, l (u b) = b) :
    GaloisInsertion l u :=
  sorry

/-! ### Galois coinsertions

The dual: `u ∘ l` is the identity, and `α` sits inside `β`. -/

structure GaloisCoinsertion [Preorder α] [Preorder β] (l : α → β) (u : β → α) where
  choice : ∀ x : β, x ≤ l (u x) → α
  gc : GaloisConnection l u
  u_l_le : ∀ x, u (l x) ≤ x
  choice_eq : ∀ a h, choice a h = u a

def GaloisConnection.toGaloisCoinsertion [Preorder α] [Preorder β] {l : α → β} {u : β → α}
    (gc : GaloisConnection l u) (h : ∀ a, u (l a) ≤ a) : GaloisCoinsertion l u :=
  sorry

def GaloisCoinsertion.monotoneIntro [Preorder α] [Preorder β] {l : α → β} {u : β → α}
    (hu : Monotone u) (hl : Monotone l) (h_l_u : ∀ b, l (u b) ≤ b) (h_u_l : ∀ a, u (l a) = a) :
    GaloisCoinsertion l u :=
  sorry

namespace GaloisCoinsertion

variable {l : α → β} {u : β → α}

theorem u_l_eq [PartialOrder α] [Preorder β] (gi : GaloisCoinsertion l u) (a : α) :
    u (l a) = a :=
  sorry

theorem leftInverse_u_l [PartialOrder α] [Preorder β] (gi : GaloisCoinsertion l u) :
    Function.LeftInverse u l :=
  sorry

theorem u_bot [PartialOrder α] [Preorder β] [OrderBot α] [OrderBot β]
    (gi : GaloisCoinsertion l u) : u ⊥ = ⊥ :=
  sorry

theorem u_surjective [PartialOrder α] [Preorder β] (gi : GaloisCoinsertion l u) :
    Function.Surjective u :=
  sorry

theorem l_injective [PartialOrder α] [Preorder β] (gi : GaloisCoinsertion l u) :
    Function.Injective l :=
  sorry

theorem l_le_l_iff [Preorder α] [Preorder β] (gi : GaloisCoinsertion l u) {a b : α} :
    l a ≤ l b ↔ a ≤ b :=
  sorry

theorem strictMono_l [Preorder α] [Preorder β] (gi : GaloisCoinsertion l u) : StrictMono l :=
  sorry

end GaloisCoinsertion

end My
