import Core.Data.Nat.Notation

/-! # Functions: extensionality, cases, and the diagonal -/

namespace Exercises.Functions

variable {α β γ : Type}

theorem add_zero_fun : (λ n : ℕ => n + 0) = (λ n => n) := by
  funext x
  rfl

-- injective functions cancel on the left
theorem injective_cancel {f : β → γ} (hf : Function.Injective f) {g₁ g₂ : α → β}
    (h : f ∘ g₁ = f ∘ g₂) : g₁ = g₂ := by
  funext x
  apply hf
  exact congrFun h x

#print Function.Surjective

-- surjective functions cancel on the right
theorem surjective_cancel {f : α → β} (hf : Function.Surjective f) {g₁ g₂ : β → γ}
    (h : g₁ ∘ f = g₂ ∘ f) : g₁ = g₂ := by
  funext y
  obtain ⟨x, hx⟩ := hf y
  rw [← hx]
  exact congrFun h x

#print Function.Injective

theorem succ_injective : Function.Injective Nat.succ := by
  intro a b h
  exact congrArg Nat.pred h

-- nothing maps to 0
theorem succ_not_surjective : ¬Function.Surjective Nat.succ :=
  sorry

-- a classic
theorem bool_thrice (f : Bool → Bool) (b : Bool) : f (f (f b)) = f b :=
  sorry

-- Cantor: no surjection from α onto its predicates
theorem cantor (f : α → (α → Prop)) : ¬Function.Surjective f :=
  sorry

-- Lawvere's fixed-point theorem: Cantor without `¬`. (Cantor is the case `B = Prop`,
-- `g = Not`, which has no fixed point.)
theorem lawvere {A B : Type} (e : A → (A → B)) (he : Function.Surjective e) (g : B → B) :
    ∃ b, g b = b :=
  sorry

end Exercises.Functions
