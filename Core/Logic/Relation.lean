/-! # Closures of relations

Mathlib: `Mathlib/Logic/Relation.lean` (`ReflTransGen`, `EqvGen`, `Join`).

`EqvGen r` is the smallest equivalence relation containing `r`. `Quot r` works for *any* relation `r`, not just an equivalence, and
`Quot.mk r a = Quot.mk r b` holds exactly when `EqvGen r a b` (`Quot.eq`).

`ReflTransGen r` ("zero or more `r`-steps") is what the free group uses: a word reduces to another
by a chain of cancellations.

Mathlib defines `ReflTransGen` and `EqvGen` as `inductive` types, whose constructors are the
lemmas stubbed below (`ReflTransGen.refl`/`tail`, `EqvGen.rel`/`refl`/`symm`/`trans`). Here they
are opaque `def`s.

The `_def` lemmas are the interface (the definitions stay opaque). Some are not in Mathlib,
where these definitions unfold by `Iff.rfl`: here, `join_def`. -/

universe u

namespace My

namespace Relation

variable {α : Type u} {r : α → α → Prop} {a b c : α}

/-! ### Reflexive-transitive closure -/

def ReflTransGen (r : α → α → Prop) : α → α → Prop :=
  sorry

theorem ReflTransGen.refl : ReflTransGen r a a :=
  sorry

-- one more step at the end
theorem ReflTransGen.tail (hab : ReflTransGen r a b) (hbc : r b c) : ReflTransGen r a c :=
  sorry

theorem ReflTransGen.single (hab : r a b) : ReflTransGen r a b :=
  sorry

theorem ReflTransGen.trans (hab : ReflTransGen r a b) (hbc : ReflTransGen r b c) :
    ReflTransGen r a c :=
  sorry

-- one more step at the start
theorem ReflTransGen.head (hab : r a b) (hbc : ReflTransGen r b c) : ReflTransGen r a c :=
  sorry

theorem ReflTransGen.cases_tail : ReflTransGen r a b → b = a ∨ ∃ c, ReflTransGen r a c ∧ r c b :=
  sorry

theorem ReflTransGen.cases_head (h : ReflTransGen r a b) :
    a = b ∨ ∃ c, r a c ∧ ReflTransGen r c b :=
  sorry

theorem ReflTransGen.cases_head_iff : ReflTransGen r a b ↔ a = b ∨ ∃ c, r a c ∧ ReflTransGen r c b :=
  sorry

-- induction on the first step (Mathlib also has the recursor of the inductive)
theorem ReflTransGen.head_induction_on {motive : ∀ a : α, ReflTransGen r a b → Prop} {a : α}
    (h : ReflTransGen r a b) (refl : motive b ReflTransGen.refl)
    (head : ∀ {a c} (h' : r a c) (h : ReflTransGen r c b), motive c h → motive a (h.head h')) :
    motive a h :=
  sorry

-- Mathlib: `r ≤ p → ReflTransGen r ≤ ReflTransGen p`, the order on relations
theorem ReflTransGen.mono {p : α → α → Prop} (hrp : ∀ x y, r x y → p x y) :
    ∀ x y, ReflTransGen r x y → ReflTransGen p x y :=
  sorry

-- Mathlib: `r ≤ (p on f) → ReflTransGen r ≤ (ReflTransGen p on f)`
theorem ReflTransGen.lift {β : Type u} {p : β → β → Prop} (f : α → β)
    (h : ∀ x y, r x y → p (f x) (f y)) :
    ∀ x y, ReflTransGen r x y → ReflTransGen p (f x) (f y) :=
  sorry

-- Mathlib: `Function.swap r`
theorem reflTransGen_swap : ReflTransGen (λ x y => r y x) a b ↔ ReflTransGen r b a :=
  sorry

theorem reflTransGen_iff_eq (h : ∀ b, ¬r a b) : ReflTransGen r a b ↔ b = a :=
  sorry

-- Mathlib: `r ≤ ReflTransGen p → ReflTransGen r ≤ ReflTransGen p`
theorem reflTransGen_closed {p : α → α → Prop} (h : ∀ x y, r x y → ReflTransGen p x y) :
    ∀ x y, ReflTransGen r x y → ReflTransGen p x y :=
  sorry

/-! ### Equivalence closure -/

def EqvGen (r : α → α → Prop) : α → α → Prop :=
  sorry

theorem EqvGen.rel (x y : α) (h : r x y) : EqvGen r x y :=
  sorry

theorem EqvGen.refl (x : α) : EqvGen r x x :=
  sorry

theorem EqvGen.symm (x y : α) (h : EqvGen r x y) : EqvGen r y x :=
  sorry

theorem EqvGen.trans (x y z : α) (hxy : EqvGen r x y) (hyz : EqvGen r y z) : EqvGen r x z :=
  sorry

theorem EqvGen.equivalence (r : α → α → Prop) : Equivalence (EqvGen r) :=
  sorry

def EqvGen.setoid (r : α → α → Prop) : Setoid α :=
  sorry

-- (Mathlib states `r ≤ p` with the order on relations)
-- Mathlib: `ReflTransGen r ≤ EqvGen r`
theorem reflTransGen_le_eqvGen : ∀ x y, ReflTransGen r x y → EqvGen r x y :=
  sorry

theorem EqvGen.mono {p : α → α → Prop} (hrp : ∀ x y, r x y → p x y) (h : EqvGen r a b) :
    EqvGen p a b :=
  sorry

end Relation

namespace Equivalence

variable {α : Type u} {r : α → α → Prop} {a b : α}

-- closing an equivalence relation adds nothing; with `mono`: `EqvGen r` is the smallest one
theorem eqvGen_iff (h : Equivalence r) : Relation.EqvGen r a b ↔ r a b :=
  sorry

theorem eqvGen_eq (h : Equivalence r) : Relation.EqvGen r = r :=
  sorry

end Equivalence

namespace Relation

variable {α : Type u} {r : α → α → Prop} {a b c : α}

/-! ### Joinability -/

-- `a` and `b` both reach some common `c` (Church–Rosser, for the free group)
def Join (r : α → α → Prop) : α → α → Prop :=
  sorry

theorem join_def : Join r a b ↔ ∃ c, r a c ∧ r b c :=
  sorry

-- Mathlib: an instance `Std.Symm (Join r)`
theorem Join.symm (h : Join r a b) : Join r b a :=
  sorry

-- Mathlib: an instance `Std.Refl (Join r)` from `[Std.Refl r]`
theorem Join.refl (hr : ∀ a, r a a) (a : α) : Join r a a :=
  sorry

-- if any two single steps from a common start can be joined, `Join (ReflTransGen r)` is an
-- equivalence (Mathlib: the hypothesis uses `ReflGen r b d`, spelled out here)
theorem equivalence_join_reflTransGen
    (h : ∀ a b c, r a b → r a c → ∃ d, (b = d ∨ r b d) ∧ ReflTransGen r c d) :
    Equivalence (Join (ReflTransGen r)) :=
  sorry

-- Church–Rosser (Mathlib: the hypothesis uses `ReflGen r b d`, spelled out here)
theorem church_rosser (h : ∀ a b c, r a b → r a c → ∃ d, (b = d ∨ r b d) ∧ ReflTransGen r c d)
    (hab : ReflTransGen r a b) (hac : ReflTransGen r a c) : Join (ReflTransGen r) b c :=
  sorry

end Relation

end My
