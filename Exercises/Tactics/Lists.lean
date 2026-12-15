/-! # Lists: structural induction and `simp` -/

namespace Exercises.Lists

variable {α β γ : Type}

def rev : List α → List α
  | [] => []
  | x :: xs => rev xs ++ [x]

theorem length_rev (l : List α) : (rev l).length = l.length :=
  sorry

theorem rev_append (l₁ l₂ : List α) : rev (l₁ ++ l₂) = rev l₂ ++ rev l₁ :=
  sorry

theorem rev_rev (l : List α) : rev (rev l) = l :=
  sorry

-- with core's `List.map`
theorem map_map' (f : α → β) (g : β → γ) (l : List α) : (l.map f).map g = l.map (g ∘ f) :=
  sorry

theorem rev_map (f : α → β) (l : List α) : rev (l.map f) = (rev l).map f :=
  sorry

end Exercises.Lists
