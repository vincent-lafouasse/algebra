/-! # Logic: the core tactics -/

namespace Exercises.Logic

variable (p q r : Prop)

theorem and_swap : p ∧ q → q ∧ p := by
  intro h
  exact ⟨h.2, h.1⟩

theorem or_swap : p ∨ q → q ∨ p :=
  sorry

theorem imp_trans : (p → q) → (q → r) → p → r :=
  sorry

theorem not_not_intro : p → ¬¬p :=
  sorry

theorem contrapositive : (p → q) → ¬q → ¬p :=
  sorry

theorem from_contradiction : p ∧ ¬p → q :=
  sorry

theorem and_or_distrib : p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) :=
  sorry

-- De Morgan, the constructive half
theorem not_or_iff : ¬(p ∨ q) ↔ ¬p ∧ ¬q :=
  sorry

/-! ## Classical logic -/

theorem not_not_elim : ¬¬p → p :=
  sorry

-- De Morgan, the classical half
theorem not_and_iff_or_not : ¬(p ∧ q) ↔ ¬p ∨ ¬q :=
  sorry

/-! ## Quantifiers -/

variable {α : Type} (P Q : α → Prop)

theorem exists_and : (∃ x, P x ∧ Q x) → (∃ x, P x) ∧ (∃ x, Q x) :=
  sorry

theorem forall_and_iff : (∀ x, P x ∧ Q x) ↔ (∀ x, P x) ∧ (∀ x, Q x) :=
  sorry

theorem not_exists_iff : ¬(∃ x, P x) ↔ ∀ x, ¬P x :=
  sorry

-- the classical twin
theorem not_forall_iff : ¬(∀ x, P x) ↔ ∃ x, ¬P x :=
  sorry

-- Russell's barber
theorem barber (shaves : α → α → Prop) : ¬∃ b : α, ∀ x, shaves b x ↔ ¬shaves x x :=
  sorry

-- the drinker's paradox: in a nonempty pub, someone is such that if they drink, everyone does.
theorem drinker [Nonempty α] (drinks : α → Prop) : ∃ x, drinks x → ∀ y, drinks y :=
  sorry

end Exercises.Logic
