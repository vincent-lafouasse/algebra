import Algebra.Group.Subgroup.Normal
import Base.Basic.Nontrivial.Defs

/-! # Simple groups

Mathlib: `Mathlib/GroupTheory/Subgroup/Simple.lean`.

A group is simple when its only normal subgroups are `⊥` and `⊤`, and it is not trivial. Simple
groups are to groups what primes are to integers: they have no proper quotients, and every
finite group is built from them (Jordan–Hölder). Examples come later: `ℤ/p` for `p` prime, and
`Aₙ` for `n ≥ 5`, which is what makes the quintic unsolvable. -/

universe u v

namespace My

variable (G : Type u) [Group G]

class IsSimpleGroup : Prop extends Nontrivial G where
  eq_bot_or_eq_top_of_normal : ∀ (H : Subgroup G) [H.Normal], H = ⊥ ∨ H = ⊤

variable {G}

theorem Subgroup.Normal.eq_bot_or_eq_top [IsSimpleGroup G] (H : Subgroup G) [H.Normal] :
    H = ⊥ ∨ H = ⊤ :=
  IsSimpleGroup.eq_bot_or_eq_top_of_normal H

-- a nontrivial image of a simple group is simple
-- (your sketch, 2026-12-01) Let `K` be a normal subgroup of `H`. `comap f K` is normal
-- (`Subgroup.normal_comap`), so it is `⊥` or `⊤` in `G`. Go forward again with `map f`:
-- `map f (comap f K) = K` (`map_comap_eq_self_of_surjective`), and `⊤` goes to `⊤`, `⊥` to `⊥`.
open Subgroup in
theorem IsSimpleGroup.isSimpleGroup_of_surjective {H : Type v} [Group H] [IsSimpleGroup G]
    [Nontrivial H] (f : G →* H) (hf : Function.Surjective f) : IsSimpleGroup H
    where
  eq_bot_or_eq_top_of_normal := by
    intro K hK_norm
    let N := comap f K
    have hN_norm : N.Normal := normal_comap f
    let K' := map f N
    have hK'_norm : K'.Normal := Normal.map hN_norm f hf
    have he : K = map f N := map_comap_eq_self_of_surjective hf K |> Eq.symm
    rw [he]
    match IsSimpleGroup.eq_bot_or_eq_top_of_normal N with
    | Or.inl hN_bot =>
      rw [hN_bot]
      exact Or.inl <| map_bot f
    | Or.inr hN_top =>
      rw [hN_top]
      exact Or.inr <| map_top_of_surjective f hf

end My
