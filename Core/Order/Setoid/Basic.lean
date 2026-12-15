import Core.Logic.Equiv
import Core.Data.Quot
import Core.Data.Set.Image
import Core.Order.CompleteLattice.Defs

/-! # The kernel of a function, and the first isomorphism theorem for sets

Mathlib: `Mathlib/Order/Setoid/Basic.lean` (the kernel part, the order on setoids, its complete
lattice instance, and `comap`).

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
  have left_inv : Function.LeftInverse invFun toFun := by
    intro q
    let ⟨x, hx⟩ := Quotient.exists_rep q
    subst hx
    rw [Quotient.eq]
    apply ker_def.mpr
    show f (g (kerLift f ⟦x⟧)) = f x
    rw [kerLift_mk, hf]
  have right_inv : Function.LeftInverse toFun invFun := by
    intro y
    calc
      toFun (invFun y)
      _ = kerLift f ⟦g y⟧ := rfl
      _ = f (g y) := kerLift_mk f (g y)
      _ = y := hf y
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

/-- The quotient by the kernel of `f` is in bijection with the range of `f`. -/
noncomputable def quotientKerEquivRange (f : α → β) : Quotient (Setoid.ker f) ≃ Set.range f := by
  let e :=
    quotientKerEquivOfSurjective (Set.rangeFactorization f) (Set.rangeFactorization_surjective f)
  refine Equiv.trans ?_ e
  apply Quotient.congrRight
  exact λ a b => Iff.symm <| ker_rangeFactorization f a b

/-! ### Basic facts -/

theorem eq_iff_rel_eq {r₁ r₂ : Setoid α} : r₁ = r₂ ↔ (r₁ : α → α → Prop) = r₂ :=
  sorry

theorem refl' (r : Setoid α) (x : α) : r x x :=
  sorry

theorem symm' (r : Setoid α) : ∀ {x y : α}, r x y → r y x :=
  sorry

theorem trans' (r : Setoid α) : ∀ {x y z : α}, r x y → r y z → r x z :=
  sorry

theorem comm' (s : Setoid α) {x y : α} : s x y ↔ s y x :=
  sorry

theorem comm [Setoid α] {x y : α} : x ≈ y ↔ y ≈ x :=
  sorry

theorem ker_mk_eq (r : Setoid α) : Setoid.ker (Quotient.mk r) = r :=
  sorry

/-! ### The order: `r ≤ s` when `r` relates fewer pairs

Mathlib: an `LE` instance, then a `PartialOrder`, then a `CompleteLattice`. -/

instance : PartialOrder (Setoid α) :=
  sorry

-- the order is the `PartialOrder` above (Mathlib: built from `Min` and `InfSet` instances
-- by `completeLatticeOfInf`, not here)
instance completeLattice : CompleteLattice (Setoid α) where
  toPartialOrder := inferInstance
  max := sorry
  le_sup_left := sorry
  le_sup_right := sorry
  sup_le := sorry
  min := sorry
  inf_le_left := sorry
  inf_le_right := sorry
  le_inf := sorry
  sSup := sorry
  sInf := sorry
  top := sorry
  le_top := sorry
  bot := sorry
  bot_le := sorry
  le_sSup := sorry
  sSup_le := sorry
  sInf_le := sorry
  le_sInf := sorry

theorem le_def {r s : Setoid α} : r ≤ s ↔ ∀ {x y}, r x y → s x y :=
  sorry

-- (Mathlib passes `H` itself to `Quotient.lift`, where `≤` unfolds; here it goes through `le_def`)
theorem lift_unique {γ : Type v} {r : Setoid α} {f : α → γ} (H : r ≤ Setoid.ker f)
    (g : Quotient r → γ) (Hg : f = g ∘ Quotient.mk r) :
    Quotient.lift f (λ _ _ h => ker_def.mp (le_def.mp H h)) = g :=
  sorry

theorem ker_eq_lift_of_injective {r : Setoid α} (f : α → β) (H : r ≤ Setoid.ker f)
    (h : Function.Injective (Quotient.lift f (λ _ _ h => ker_def.mp (le_def.mp H h)))) :
    Setoid.ker f = r :=
  sorry

theorem lift_injective_iff_ker_eq_of_le {r : Setoid α} {f : α → β} (hle : r ≤ Setoid.ker f) :
    Function.Injective (Quotient.lift f (λ _ _ h => ker_def.mp (le_def.mp hle h))) ↔
      Setoid.ker f = r :=
  sorry

/-! ### Pulling a setoid back along a function -/

-- `x` and `y` are related when `f x` and `f y` are
protected def comap (f : α → β) (r : Setoid β) : Setoid α :=
  sorry

theorem comap_rel (f : α → β) (r : Setoid β) (x y : α) : Setoid.comap f r x y ↔ r (f x) (f y) :=
  sorry

theorem comap_eq {f : α → β} {r : Setoid β} : Setoid.comap f r = Setoid.ker (Quotient.mk r ∘ f) :=
  sorry

-- (Mathlib: `c.comap id`; dot notation would look in the root `Setoid` namespace)
theorem comap_id (c : Setoid α) : Setoid.comap id c = c :=
  sorry

theorem comap_comp {γ : Type v} (c : Setoid γ) (g : β → γ) (f : α → β) :
    Setoid.comap (g ∘ f) c = Setoid.comap f (Setoid.comap g c) :=
  sorry

theorem ker_comp {γ : Type v} (g : β → γ) (f : α → β) :
    Setoid.ker (g ∘ f) = Setoid.comap f (Setoid.ker g) :=
  sorry

theorem ker_le_comap (f : α → β) (s : Setoid β) : Setoid.ker f ≤ Setoid.comap f s :=
  sorry

end Setoid

end My
