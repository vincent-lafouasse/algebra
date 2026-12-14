import Core.Logic.Equiv
import Core.Data.Set.Image
import Core.Data.Nat.Notation

/-! # Pigeonhole for `Fin`

Mathlib: `Mathlib/Data/Fin/Pigeonhole.lean`.

There is no injection `Fin m → Fin n` when `n < m`: `m` pigeons do not fit in `n` holes
without sharing. Not here: `le_of_embedding` (no `↪` yet), `card_range_le` (⇒ `Fintype`). -/

namespace My

namespace Fin

-- pigeonhole: an injection `Fin m → Fin n` needs `m ≤ n`
theorem le_of_injective {m n : ℕ} (f : Fin m → Fin n) (hf : Function.Injective f) : m ≤ n :=
  sorry

-- an injection that misses a value needs room to spare
theorem lt_of_injective_of_notMem {m n : ℕ} (f : Fin m → Fin n) (hf : Function.Injective f)
    {b : Fin n} (hb : b ∉ Set.range f) : m < n :=
  sorry

-- a surjection `Fin m → Fin n` needs `n ≤ m`
theorem le_of_surjective {m n : ℕ} (f : Fin m → Fin n) (hf : Function.Surjective f) : n ≤ m :=
  sorry

end Fin

end My
