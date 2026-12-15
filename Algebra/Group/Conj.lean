import Algebra.Group.End
import Core.Data.Set.Image

/-! # Conjugacy

Mathlib: `Mathlib/Algebra/Group/Conj.lean`.

`IsConj a b`: `b` is a conjugate `c * a * c⁻¹` of `a`, by a unit `c` (Mathlib's definition, which
makes sense in a monoid). It is an equivalence relation, and its
classes are the conjugacy classes `ConjClasses α`, a quotient type, like `G ⧸ H`.

- `isConj_iff` is the way in and out of `IsConj` in a group;
- `conjugatesOf a : Set α` is the class of `a` as a set, `ConjClasses.carrier` the same seen
  from the quotient;
- in a commutative monoid every class is a single element (`isConj_iff_eq`, `mkEquiv`).

The elementwise lemmas (`conj_mul`, `conj_inv`, `conj_injective`) are in
`Algebra/Group/Basic.lean`.

Not here: `ConjClasses.quotient_mk_eq_mk`, `ConjClasses.quot_mk_eq_mk` (they need `ConjClasses α`
to be `Quotient (IsConj.setoid α)` by definition; here it is opaque). -/

universe u v

namespace My

-- `b` is `a` conjugated by a unit: `c * a = b * c`, so `b = c * a * c⁻¹`; units make it make sense
-- in a monoid
def IsConj {α : Type u} [Monoid α] (a b : α) : Prop :=
  ∃ c : αˣ, SemiconjBy (↑c) a b

section Monoid

variable {α : Type u} {β : Type v} [Monoid α] [Monoid β]

/-! ### An equivalence relation -/

theorem IsConj.refl (a : α) : IsConj a a :=
  sorry

theorem IsConj.symm {a b : α} : IsConj a b → IsConj b a :=
  sorry

theorem isConj_comm {g h : α} : IsConj g h ↔ IsConj h g :=
  sorry

theorem IsConj.trans {a b c : α} : IsConj a b → IsConj b c → IsConj a c :=
  sorry

theorem IsConj.pow {a b : α} (n : ℕ) : IsConj a b → IsConj (a ^ n) (b ^ n) :=
  sorry

-- in a commutative monoid, conjugate means equal
theorem isConj_iff_eq {α : Type u} [CommMonoid α] {a b : α} : IsConj a b ↔ a = b :=
  sorry

-- a hom sends conjugates to conjugates
protected theorem MonoidHom.map_isConj (f : α →* β) {a b : α} : IsConj a b → IsConj (f a) (f b) :=
  sorry

/-! ### Conjugates of special elements -/

-- `1` is conjugate only to itself
theorem isConj_one_right {a : α} : IsConj 1 a ↔ a = 1 :=
  sorry

theorem isConj_one_left {a : α} : IsConj a 1 ↔ a = 1 :=
  sorry

end Monoid

section Group

variable {α : Type u} [Group α]

-- the interface for groups: `IsConj` with the conjugating element in `α`
theorem isConj_iff {a b : α} : IsConj a b ↔ ∃ c : α, c * a * c⁻¹ = b :=
  sorry

/-! ### Conjugation as a function (not in Mathlib)

`conj c a` is `c * a * c⁻¹`, as a plain function: a name for the expression, for reading.
Mathlib has none; it writes the product, or uses `MulAut.conj c`, the same map packaged as an
automorphism. Rewriting lemmas (`conj_mul`, `Normal.conj_mem`, …) are stated about the
product, the form that appears in goals; `conj_apply` converts between the two. -/

def conj (c a : α) : α :=
  c * a * c⁻¹

-- the interface: the only lemma that looks inside `conj`
theorem conj_apply (c a : α) : conj c a = c * a * c⁻¹ :=
  sorry

-- the packaged version is the same map
theorem MulAut.conj_apply_eq_conj (c a : α) : MulAut.conj c a = My.conj c a :=
  sorry

-- (not in Mathlib: `isConj_iff` read through `conj`)
theorem isConj_iff_conj {a b : α} : IsConj a b ↔ ∃ c : α, conj c a = b :=
  sorry

theorem conj_pow {i : ℕ} {a b : α} : (a * b * a⁻¹) ^ i = a * b ^ i * a⁻¹ :=
  sorry

theorem conj_zpow {i : ℤ} {a b : α} : (a * b * a⁻¹) ^ i = a * b ^ i * a⁻¹ :=
  sorry

end Group

/-! ### Conjugacy classes -/

/-- `IsConj` as a `Setoid`: the relation together with the proof that it is an equivalence. -/
protected def IsConj.setoid (α : Type u) [Monoid α] : Setoid α :=
  sorry

/-- The conjugacy classes of `α`: the quotient of `α` by `IsConj`. -/
def ConjClasses (α : Type u) [Monoid α] : Type u :=
  sorry

namespace ConjClasses

section Monoid

variable {α : Type u} {β : Type v} [Monoid α] [Monoid β]

/-- The class of `a`. -/
protected def mk {α : Type u} [Monoid α] (a : α) : ConjClasses α :=
  sorry

-- two classes are equal exactly when the representatives are conjugate
theorem mk_eq_mk_iff_isConj {a b : α} : ConjClasses.mk a = ConjClasses.mk b ↔ IsConj a b :=
  sorry

-- induction on classes
theorem forall_isConj {p : ConjClasses α → Prop} : (∀ a, p a) ↔ ∀ a, p (ConjClasses.mk a) :=
  sorry

theorem mk_surjective : Function.Surjective (@ConjClasses.mk α _) :=
  sorry

-- the class of `1`
instance : One (ConjClasses α) :=
  sorry

theorem one_eq_mk_one : (1 : ConjClasses α) = ConjClasses.mk 1 :=
  sorry

theorem exists_rep (a : ConjClasses α) : ∃ a0 : α, ConjClasses.mk a0 = a :=
  sorry

/-- A hom maps conjugacy classes to conjugacy classes: `MonoidHom.map_isConj` is what makes
this well defined. -/
def map (f : α →* β) : ConjClasses α → ConjClasses β :=
  sorry

theorem map_surjective {f : α →* β} (hf : Function.Surjective f) :
    Function.Surjective (ConjClasses.map f) :=
  sorry

end Monoid

section CommMonoid

variable {α : Type u} [CommMonoid α]

-- in a commutative monoid, classes are elements
theorem mk_injective : Function.Injective (@ConjClasses.mk α _) :=
  sorry

theorem mk_bijective : Function.Bijective (@ConjClasses.mk α _) :=
  sorry

/-- The bijection between a commutative monoid and its conjugacy classes. -/
def mkEquiv : α ≃ ConjClasses α :=
  sorry

end CommMonoid

end ConjClasses

/-! ### A class as a set -/

section Monoid

variable {α : Type u} [Monoid α]

/-- The set of conjugates of `a`. -/
def conjugatesOf (a : α) : Set α :=
  sorry

theorem mem_conjugatesOf_self {a : α} : a ∈ conjugatesOf a :=
  sorry

theorem IsConj.conjugatesOf_eq {a b : α} (ab : IsConj a b) : conjugatesOf a = conjugatesOf b :=
  sorry

theorem isConj_iff_conjugatesOf_eq {a b : α} : IsConj a b ↔ conjugatesOf a = conjugatesOf b :=
  sorry

end Monoid

namespace ConjClasses

variable {α : Type u} [Monoid α]

/-- The set a class represents: `conjugatesOf` of any representative
(`IsConj.conjugatesOf_eq` is what makes this well defined). -/
def carrier : ConjClasses α → Set α :=
  sorry

theorem mem_carrier_mk {a : α} : a ∈ carrier (ConjClasses.mk a) :=
  sorry

theorem mem_carrier_iff_mk_eq {a : α} {b : ConjClasses α} :
    a ∈ carrier b ↔ ConjClasses.mk a = b :=
  sorry

theorem carrier_eq_preimage_mk {a : ConjClasses α} : a.carrier = ConjClasses.mk ⁻¹' {a} :=
  sorry

end ConjClasses

end My
