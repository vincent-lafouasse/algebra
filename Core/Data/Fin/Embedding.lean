import Core.Logic.Equiv

/-! # Pigeonhole for `Fin`

Mathlib: `Mathlib/Data/Fin/Pigeonhole.lean` (`le_of_injective`), `Mathlib/Data/Fin/Embedding.lean`
(`equiv_iff_eq`).

There is no injection `Fin m → Fin n` when `n < m`: you cannot put `m` pigeons in `n` holes
without sharing. So `Fin m ≃ Fin n` forces `m = n`, which is what makes "the number of elements
of a finite type" well defined (`Core/SetTheory/Cardinal/Finite.lean`).

Mathlib also has the embedding form (`Fin.nonempty_embedding_iff`, with `↪`); `↪` is not in the
repo. -/

namespace My

namespace Fin

-- pigeonhole: an injection `Fin m → Fin n` needs `m ≤ n` (Mathlib: `Data/Fin/Pigeonhole.lean`)
theorem le_of_injective {m n : Nat} (f : Fin m → Fin n) (hf : Function.Injective f) : m ≤ n :=
  sorry

-- a bijection `Fin m ≃ Fin n` exists exactly when `m = n`
theorem equiv_iff_eq {m n : Nat} : Nonempty (Fin m ≃ Fin n) ↔ m = n :=
  sorry

end Fin

end My
