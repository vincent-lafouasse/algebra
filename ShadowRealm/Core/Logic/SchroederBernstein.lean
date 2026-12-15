import Core.Logic.Function
import Core.Data.Set

/-! # The Schröder–Bernstein theorem

Mathlib: `Mathlib/SetTheory/Cardinal/SchroederBernstein.lean`.

Injections both ways give a bijection. Mathlib states it for plain functions with
`Function.Injective` hypotheses; `Function.Embedding.antisymm` is the version for embeddings. -/

universe u v

namespace My

open Classical in
theorem Function.Embedding.schroeder_bernstein {α : Type u} {β : Type v} {f : α → β} {g : β → α}
    (hf : _root_.Function.Injective f) (hg : _root_.Function.Injective g) :
    ∃ h : α → β, Function.Bijective h :=
  sorry

end My
