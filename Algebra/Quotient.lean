/-! # The quotient notation `A ⧸ b`

Mathlib: `Mathlib/Algebra/Quotient.lean`.

One notation for every kind of quotient: `G ⧸ H` for a subgroup
(`Algebra/GroupTheory/Coset.lean`), later `R ⧸ I` for an ideal, `M ⧸ N` for a submodule. Each
kind is an instance of `HasQuotient`. -/

universe u v

namespace My

/-- `A ⧸ b`: the quotient of `A` by `b` (Mathlib uses one notation for groups, rings,
modules, …) -/
class HasQuotient (A : outParam (Type u)) (B : Type v) where
  -- `(A)` makes `A` explicit in the projection: `HasQuotient.Quotient A b`
  Quotient (A) : B → Type max u v

notation:35 G " ⧸ " H:34 => HasQuotient.Quotient G H

end My
