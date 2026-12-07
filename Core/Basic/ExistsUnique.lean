/-! # Unique existence `∃!`

Mathlib: `Mathlib/Basic/ExistsUnique.lean` (core Lean has no `∃!`).

`∃! x, p x` says there is an `x` with `p x`, and any `y` with `p y` is that `x`. The bounded form
`∃! x ∈ s, p x` means `∃! x, x ∈ s ∧ p x`. Use it through `intro`, `exists` and `unique` rather
than by unfolding.

Not in Mathlib's form: the notation here takes a single identifier (`∃! x, …`, `∃! x : α, …`,
`∃! x ∈ s, …`); Mathlib also accepts general binders and binder predicates (`∃! x ≤ n, …`). -/

universe u

namespace My

-- (Mathlib: the root `ExistsUnique`)
def ExistsUnique {α : Sort u} (p : α → Prop) : Prop :=
  ∃ x, (p x) ∧ (∀ y, p y → y = x)

/-- `∃! x, p x`: there is exactly one `x` with `p x`. -/
syntax "∃! " ident ", " term : term

/-- `∃! x : α, p x` -/
syntax "∃! " ident " : " term ", " term : term

/-- `∃! x ∈ s, p x`: there is exactly one `x ∈ s` with `p x`. -/
syntax "∃! " ident " ∈ " term ", " term : term

macro_rules
  | `(∃! $x:ident, $p) => `(ExistsUnique λ $x:ident => $p)
  | `(∃! $x:ident : $t, $p) => `(ExistsUnique λ ($x:ident : $t) => $p)
  | `(∃! $x:ident ∈ $s, $p) => `(ExistsUnique λ $x:ident => $x ∈ $s ∧ $p)

namespace ExistsUnique

variable {α : Sort u} {p : α → Prop}

-- a witness, and a proof that every other witness equals it
theorem intro (w : α) (h₁ : p w) (h₂ : ∀ y, p y → y = w) : ∃! x, p x := by
  exists w

protected theorem «exists» : (∃! x, p x) → ∃ x, p x :=
  λ ⟨x, ⟨h, _⟩⟩ => ⟨x, h⟩

-- any two witnesses are equal
theorem unique (h : ∃! x, p x) {y₁ y₂ : α} (py₁ : p y₁) (py₂ : p y₂) : y₁ = y₂ := by
  obtain ⟨_, ⟨_, h_unique⟩⟩ := h
  have h₁ := h_unique y₁ py₁
  have h₂ := h_unique y₂ py₂
  exact Eq.trans h₁ h₂.symm

end ExistsUnique

end My
