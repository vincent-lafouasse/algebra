import Core.Logic.Equiv
import Core.Data.Nat.Notation

/-! # Pigeonhole for `Fin`

Mathlib: `Mathlib/Data/Fin/Pigeonhole.lean` (`le_of_injective`), `Mathlib/Data/Fin/Embedding.lean`
(`equiv_iff_eq`).

There is no injection `Fin m → Fin n` when `n < m`: `m` pigeons do not fit in `n` holes
without sharing. So `Fin m ≃ Fin n` forces `m = n`. -/

namespace My

namespace Fin

-- pigeonhole: an injection `Fin m → Fin n` needs `m ≤ n`
theorem le_of_injective {m n : ℕ} (f : Fin m → Fin n) (hf : Function.Injective f) : m ≤ n :=
  sorry

-- a bijection `Fin m ≃ Fin n` exists exactly when `m = n`
theorem equiv_iff_eq {m n : ℕ} : Nonempty (Fin m ≃ Fin n) ↔ m = n :=
  sorry

end Fin

end My
