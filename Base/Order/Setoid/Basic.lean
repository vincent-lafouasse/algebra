import Base.Data.Quot
import Base.Data.Set.Image
import Base.Logic.Equiv

/-! # The kernel of a function, and the first isomorphism theorem for sets

Mathlib: `Mathlib/Order/Setoid/Basic.lean` (only the kernel part; that file also makes
`Setoid α` a complete lattice).

`Setoid.ker f` relates `x` and `y` when `f x = f y`. Its classes are the fibers of `f`, so the
quotient by it is "`α` with the points `f` can't tell apart glued together", and `f` becomes
injective on it (`kerLift`). Onto its range, that is a bijection:

    quotientKerEquivRange f : Quotient (Setoid.ker f) ≃ Set.range f

This is the first isomorphism theorem with the algebra taken out. The group version,
`QuotientGroup.quotientKerEquivRange`, is this plus two facts: the classes of `ker f` are the
cosets of the subgroup `f.ker`, and the bijection respects `*`. -/

universe u v

namespace My

namespace Setoid

variable {α : Type u} {β : Type v}

/-- The kernel of `f`: `x` and `y` are related when `f` can't tell them apart. -/
protected def ker (f : α → β) : Setoid α where
  r x y := f x = f y
  iseqv :=
    { refl := λ _ => rfl
      symm := Eq.symm
      trans := Eq.trans }

-- the interface: the only lemma that looks inside `ker`
theorem ker_def {f : α → β} {x y : α} : Setoid.ker f x y ↔ f x = f y := by
  unfold Setoid.ker
  rfl

-- the class of `y` is the fiber of `f` over `f y`
theorem ker_iff_mem_preimage {f : α → β} {x y : α} : Setoid.ker f x y ↔ x ∈ f ⁻¹' {f y} := by
  rw [ker_def]
  rw [Set.mem_preimage]
  rw [Set.mem_singleton_iff]

theorem ker_apply_mk_out {f : α → β} (a : α) :
    f (Quotient.out (⟦a⟧ : Quotient (Setoid.ker f))) = f a :=
  Quotient.mk_out (s := Setoid.ker f) a |> ker_def.mp

/-! ### `f`, on the quotient by its kernel -/

-- (not in Mathlib) `f` is constant on each class of its kernel: what `Quotient.lift` asks for
theorem piecewise_constant (f : α → β) : ∀ (a b : α), Setoid.ker f a b → f a = f b := by
  intro _ _
  rw [ker_def]
  exact id

/-- `f` on classes: well defined, since related elements have the same image by definition. -/
def kerLift (f : α → β) : Quotient (Setoid.ker f) → β :=
  Quotient.lift f (piecewise_constant f)

theorem kerLift_mk (f : α → β) (x : α) : kerLift f ⟦x⟧ = f x :=
  rfl

-- the point of quotienting by the kernel
theorem kerLift_injective (f : α → β) : Function.Injective (kerLift f) := by
  intro q₁ q₂ he
  obtain ⟨x₁, rfl⟩ := Quotient.exists_rep q₁
  obtain ⟨x₂, rfl⟩ := Quotient.exists_rep q₂
  rw [kerLift_mk, kerLift_mk] at he
  rw [Quotient.eq]
  exact ker_def.mpr he

-- no need for AC because the reps don't leave the function. same with kerLift_injective
theorem range_kerLift_eq_range (f : α → β) : Set.range (kerLift f) = Set.range f := by
  apply Set.Subset.antisymm
  · intro y ⟨q, hx⟩
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    rw [kerLift_mk] at hx
    exact Exists.intro x hx
  · intro y ⟨x, hx⟩
    rw [← kerLift_mk f x] at hx
    exact Exists.intro ⟦x⟧ hx

-- (not in Mathlib)
theorem kerLift_surjective {f : α → β} (hf : Function.Surjective f) :
    Function.Surjective (kerLift f) := by
  rw [← Set.range_eq_univ]
  rw [range_kerLift_eq_range]
  rw [Set.range_eq_univ]
  exact hf

/-! ### The first isomorphism theorem for sets -/

/-- With a right inverse `g` of `f` in hand, the inverse needs no choice. -/
def quotientKerEquivOfRightInverse (f : α → β) (g : β → α) (hf : Function.RightInverse g f) :
    Quotient (Setoid.ker f) ≃ β :=
  let toFun : Quotient (Setoid.ker f) → β := kerLift f
  let invFun : β → Quotient (Setoid.ker f) := λ y => Quotient.mk _ (g y)
  have h := piecewise_constant f
  have left_inv : Function.LeftInverse invFun toFun := by
    intro q
    let ⟨x, hx⟩ := Quotient.exists_rep q
    subst hx
    rw [Quotient.eq]
    show f (g (f x)) = f x
    rw [hf]
  have right_inv : Function.LeftInverse toFun invFun := by
    intro y
    calc
      toFun (invFun y)
      _ = Quotient.lift f h (Quotient.mk _ (g y)) := rfl
      _ = f (g y) := by rw [Quotient.lift_mk f h (g y)]
      _ = y := by rw [hf]
  Equiv.mk toFun invFun left_inv right_inv

/-- A surjective `f`: the quotient by its kernel is in bijection with all of `β`. -/
noncomputable def quotientKerEquivOfSurjective (f : α → β) (hf : Function.Surjective f) :
    Quotient (Setoid.ker f) ≃ β :=
  let g := Function.surjInv hf
  have hf : Function.LeftInverse f g := Function.rightInverse_surjInv hf
  quotientKerEquivOfRightInverse f g hf

-- (not in Mathlib) corestricting `f` to its range doesn't change which points it glues
theorem ker_rangeFactorization (f : α → β) (a b : α) :
    Setoid.ker (Set.rangeFactorization f) a b ↔ Setoid.ker f a b := by
  let fr := (Set.rangeFactorization f)
  show fr a = fr b ↔ f a = f b
  rw [@Subtype.ext_iff]
  repeat rw [Set.rangeFactorization_coe]

/-- The quotient by the kernel of `f` is in bijection with the range of `f`. Here: the
surjective case applied to `Set.rangeFactorization f`, whose kernel is `ker f`
(`ker_rangeFactorization`, carried across by `Quotient.congrRight`). Mathlib goes the other way,
directly, through `Equiv.ofInjective (kerLift f)` and `range_kerLift_eq_range`. -/
noncomputable def quotientKerEquivRange (f : α → β) : Quotient (Setoid.ker f) ≃ Set.range f := by
  let e :=
    quotientKerEquivOfSurjective (Set.rangeFactorization f) (Set.rangeFactorization_surjective f)
  refine Equiv.trans ?_ e
  apply Quotient.congrRight
  exact λ a b => Iff.symm <| ker_rangeFactorization f a b

end Setoid

end My
