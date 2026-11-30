import Base.Logic.Equiv

/-! # Pigeonhole for `Fin`

Mathlib: `Mathlib/Data/Fin/Embedding.lean`.

There is no injection `Fin m → Fin n` when `n < m`: you cannot put `m` pigeons in `n` holes
without sharing. So `Fin m ≃ Fin n` forces `m = n`, which is what makes "the number of elements
of a finite type" well defined (`Base/SetTheory/Cardinal/Finite.lean`).

Not in Mathlib's form: Mathlib states the injection version with embeddings `Fin n ↪ Fin m`
(`Fin.nonempty_embedding_iff`); `↪` is not in the repo, so here it is an injective function. -/

namespace My

namespace Fin

-- pigeonhole: an injection `Fin m → Fin n` needs `m ≤ n` (not in Mathlib: there
-- `nonempty_embedding_iff`, with `↪`)
theorem le_of_injective {m n : Nat} {f : _root_.Fin m → _root_.Fin n} (hf : Function.Injective f) :
    m ≤ n :=
  sorry

-- a bijection `Fin m ≃ Fin n` exists exactly when `m = n`
theorem equiv_iff_eq {m n : Nat} : Nonempty (_root_.Fin m ≃ _root_.Fin n) ↔ m = n :=
  sorry

end Fin

end My
