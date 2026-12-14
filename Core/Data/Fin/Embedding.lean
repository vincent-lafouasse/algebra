import Core.Data.Fin.Pigeonhole

/-! # Embeddings of `Fin`

Mathlib: `Mathlib/Data/Fin/Embedding.lean` (`equiv_iff_eq`).

By pigeonhole (`Fin.le_of_injective`), `Fin m ≃ Fin n` forces `m = n`. -/

namespace My

namespace Fin

-- a bijection `Fin m ≃ Fin n` exists exactly when `m = n`
theorem equiv_iff_eq {m n : ℕ} : Nonempty (Fin m ≃ Fin n) ↔ m = n :=
  sorry

end Fin

end My
