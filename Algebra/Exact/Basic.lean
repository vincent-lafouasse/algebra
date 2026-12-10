import Algebra.Group.Subgroup.Ker

/-! # Exact pairs

Mathlib: `Mathlib/Algebra/Exact/Basic.lean`.

`f : M → N` and `g : N → P` are exact when `g y = 1` exactly for `y` in the range of `f`. For
group homs this is `ker g = range f`. -/

universe u v w

namespace My

namespace Function

variable {M : Type u} {N : Type v} {P : Type w} {f : M → N} {g : N → P}

def MulExact [One P] (f : M → N) (g : N → P) : Prop :=
  sorry

theorem mulExact_def [One P] : MulExact f g ↔ ∀ y, g y = 1 ↔ y ∈ Set.range f :=
  sorry

namespace MulExact

theorem apply_apply_eq_one [One P] (h : MulExact f g) (x : M) : g (f x) = 1 :=
  sorry

theorem of_comp_of_mem_range [One P] (h1 : ∀ x, g (f x) = 1) (h2 : ∀ x, g x = 1 → x ∈ Set.range f) :
    MulExact f g :=
  sorry

end MulExact

end Function

namespace MonoidHom

open My.Function
variable {M : Type u} {N : Type v} {P : Type w} [Group M] [Group N] [Group P] {f : M →* N}
  {g : N →* P}

theorem mulExact_iff : MulExact f g ↔ g.ker = f.range :=
  sorry

theorem mulExact_of_comp_of_mem_range (h1 : ∀ x, g (f x) = 1) (h2 : ∀ x, g x = 1 → x ∈ f.range) :
    MulExact f g :=
  sorry

end MonoidHom

end My
