import Core.Logic.Function
import Core.Order.Disjoint

/-! # Boolean algebras

Mathlib: `Mathlib/Order/BooleanAlgebra/Defs.lean` (the class),
`Mathlib/Order/BooleanAlgebra/Basic.lean` and `Mathlib/Order/Heyting/Basic.lean` (the lemmas).

A Boolean algebra is a distributive lattice with a top `⊤`, a bottom `⊥`, and a complement
`xᶜ`: `x ⊓ xᶜ = ⊥` and `x ⊔ xᶜ = ⊤`. Example: `Set α`, with `∩`, `∪`, `univ`, `∅` and set
complement.

Mathlib's class also has an implication `x ⇨ y` (from Heyting algebras) and gives `\` and `⇨`
default definitions; here there is no `⇨`, and `sdiff_eq` is a plain field (not in Mathlib).
`⊤` and `⊥` come from `OrderTop` and `OrderBot`. -/

universe u

namespace My

-- `\` without `⊤`: the structure of `Set α` minus complements, and of `Finset α`
class GeneralizedBooleanAlgebra (α : Type u) extends DistribLattice α, SDiff α, Bot α where
  sup_inf_sdiff : ∀ a b : α, a ⊓ b ⊔ a \ b = a
  inf_inf_sdiff : ∀ a b : α, a ⊓ b ⊓ a \ b = ⊥

class BooleanAlgebra (α : Type u) extends DistribLattice α, Compl α, SDiff α, OrderTop α,
    OrderBot α where
  protected inf_compl_le_bot : ∀ x : α, x ⊓ xᶜ ≤ ⊥
  protected top_le_sup_compl : ∀ x : α, ⊤ ≤ x ⊔ xᶜ
  protected sdiff_eq : ∀ x y : α, x \ y = x ⊓ yᶜ

-- (Mathlib: `Order/BooleanAlgebra/Defs.lean`)
instance (priority := 100) BooleanAlgebra.toBoundedOrder {α : Type u} [BooleanAlgebra α] :
    BoundedOrder α :=
  { toOrderTop := OrderTop.mk λ _ => le_top, toOrderBot := OrderBot.mk λ _ => bot_le }

variable {α : Type u} [BooleanAlgebra α] {x y : α}

/-! ### The complement laws -/

-- (Mathlib: `Order/Heyting/Basic.lean`)
theorem inf_compl_eq_bot : x ⊓ xᶜ = ⊥ :=
  le_antisymm (BooleanAlgebra.inf_compl_le_bot x) bot_le

-- (Mathlib: `Order/Heyting/Basic.lean`)
theorem compl_inf_eq_bot : xᶜ ⊓ x = ⊥ := by
  rw [@inf_comm]
  exact inf_compl_eq_bot

-- (Mathlib: `Order/BooleanAlgebra/Basic.lean`)
theorem sup_compl_eq_top : x ⊔ xᶜ = ⊤ :=
  le_antisymm le_top (BooleanAlgebra.top_le_sup_compl x)

-- (Mathlib: `Order/BooleanAlgebra/Basic.lean`)
theorem compl_sup_eq_top : xᶜ ⊔ x = ⊤ := by
  rw [@sup_comm]
  exact sup_compl_eq_top

-- (Mathlib: `Order/BooleanAlgebra/Basic.lean`)
theorem sdiff_eq : x \ y = x ⊓ yᶜ :=
  BooleanAlgebra.sdiff_eq x y

/-! ### `x` and `xᶜ` are complements

Proved here straight from the two axioms: `Disjoint x xᶜ` is `inf_compl_le_bot`
(non-contradiction), `Codisjoint x xᶜ` is `top_le_sup_compl` (excluded middle). In Mathlib
`disjoint_compl_left`/`_right` hold in any Heyting algebra (`Mathlib/Order/Heyting/Basic.lean`),
and the codisjoint half is the co-Heyting `codisjoint_hnot_left`/`_right`, with `￢x = xᶜ` in a
Boolean algebra. Once Heyting and co-Heyting algebras are in, these become instances of those
lemmas. -/

-- (Mathlib: `Order/Heyting/Basic.lean`)
theorem disjoint_compl_left : Disjoint xᶜ x :=
  disjoint_iff.mpr compl_inf_eq_bot

-- (Mathlib: `Order/Heyting/Basic.lean`)
theorem disjoint_compl_right : Disjoint x xᶜ :=
  disjoint_comm.mp disjoint_compl_left

theorem codisjoint_compl_left : Codisjoint xᶜ x :=
  codisjoint_iff.mpr compl_sup_eq_top

theorem codisjoint_compl_right : Codisjoint x xᶜ :=
  codisjoint_comm.mp codisjoint_compl_left

-- (Mathlib: in `Order/BooleanAlgebra/Basic.lean`)
theorem isCompl_compl : IsCompl x xᶜ :=
  ⟨disjoint_compl_right, codisjoint_compl_right⟩

/-! ### Below and above a complement

`Mathlib/Order/Heyting/Basic.lean` -/

-- (Mathlib: `Order/Heyting/Basic.lean`)
theorem le_compl_iff_disjoint_right {a b : α} : a ≤ bᶜ ↔ Disjoint a b := by
  apply Iff.intro
  · exact λ h => Disjoint.mono_left h disjoint_compl_left
  · exact λ hd => Disjoint.le_of_codisjoint hd codisjoint_compl_right

-- (Mathlib: `Order/Heyting/Basic.lean`)
theorem le_compl_iff_disjoint_left {a b : α} : a ≤ bᶜ ↔ Disjoint b a := by
  rw [disjoint_comm]
  exact le_compl_iff_disjoint_right

-- (Mathlib: in `Order/BooleanAlgebra/Basic.lean`)
theorem codisjoint_iff_compl_le_right : Codisjoint x y ↔ xᶜ ≤ y := by
  apply Iff.intro
  · exact λ hd => Disjoint.le_of_codisjoint disjoint_compl_left hd
  · exact λ h => Codisjoint.mono_right h codisjoint_compl_right

-- (Mathlib: `Order/BooleanAlgebra/Basic.lean`)
theorem codisjoint_iff_compl_le_left : Codisjoint x y ↔ yᶜ ≤ x := by
  rw [codisjoint_comm]
  exact codisjoint_iff_compl_le_right

-- complements are unique: anything disjoint and codisjoint with `a` is `aᶜ`
-- (Mathlib: `Mathlib/Order/Heyting/Basic.lean`, for Heyting algebras)
theorem IsCompl.compl_eq {a b : α} (h : IsCompl a b) : aᶜ = b := by
  apply le_antisymm
  · exact codisjoint_iff_compl_le_right.mp h.codisjoint
  · exact le_compl_iff_disjoint_left.mpr h.disjoint

-- complements are unique: anything meeting `a` in `⊥` and joining it to `⊤` is `aᶜ`
-- (Mathlib: `Mathlib/Order/Heyting/Basic.lean`, for Heyting algebras)
theorem compl_unique {a b : α} (h₀ : a ⊓ b = ⊥) (h₁ : a ⊔ b = ⊤) : aᶜ = b :=
  IsCompl.compl_eq <| IsCompl.of_eq h₀ h₁

-- (Mathlib: `Order/BooleanAlgebra/Basic.lean`)
theorem compl_compl (x : α) : xᶜᶜ = x :=
  compl_unique compl_inf_eq_bot compl_sup_eq_top

-- (Mathlib: `Order/Heyting/Basic.lean`)
theorem compl_bot : (⊥ : α)ᶜ = ⊤ := by
  have h : (⊥ : α)ᶜ ⊔ ⊥ = ⊤ := compl_sup_eq_top
  rw [sup_bot_eq] at h
  exact h

-- (Mathlib: `Order/Heyting/Basic.lean`)
theorem compl_top : (⊤ : α)ᶜ = ⊥ := by
  have h : (⊥ : α)ᶜ = ⊤ := compl_bot
  replace h := congrArg compl h
  rw [compl_compl] at h
  exact Eq.symm h

-- (Mathlib: `Order/BooleanAlgebra/Basic.lean`)
theorem compl_involutive : Function.Involutive (compl : α → α) :=
  compl_compl

-- (Mathlib: `Order/BooleanAlgebra/Basic.lean`)
theorem compl_injective : Function.Injective (compl : α → α) :=
  Function.Involutive.injective compl_involutive

-- (Mathlib: `Order/BooleanAlgebra/Basic.lean`)
theorem compl_inj_iff : xᶜ = yᶜ ↔ x = y := by
  apply Iff.intro
  exact λ h => compl_injective h
  exact λ h => congrArg compl h

-- (Mathlib: `Order/Heyting/Basic.lean`)
theorem compl_le_compl (h : x ≤ y) : yᶜ ≤ xᶜ := by
  rw [@le_compl_iff_disjoint_left]
  rw [← @le_compl_iff_disjoint_right]
  rw [@compl_compl]
  exact h

-- (Mathlib: `Order/BooleanAlgebra/Basic.lean`)
theorem compl_le_compl_iff_le : yᶜ ≤ xᶜ ↔ x ≤ y := by
  refine Iff.intro ?_ compl_le_compl
  intro h
  replace h := compl_le_compl h
  rw [compl_compl, compl_compl] at h
  exact h

-- (Mathlib: `Order/BooleanAlgebra/Basic.lean`)
theorem compl_le_iff_compl_le : xᶜ ≤ y ↔ yᶜ ≤ x := by
  rw [← @codisjoint_iff_compl_le_left]
  rw [← @codisjoint_iff_compl_le_left]
  exact codisjoint_comm

/-! ### De Morgan -/

-- (Mathlib: `Order/Heyting/Basic.lean`)
theorem compl_sup : (x ⊔ y)ᶜ = xᶜ ⊓ yᶜ := by
  apply IsCompl.compl_eq
  apply IsCompl.mk
  · have hx : Disjoint x (xᶜ ⊓ yᶜ) := le_compl_iff_disjoint_left.mp inf_le_left
    have hy : Disjoint y (xᶜ ⊓ yᶜ) := le_compl_iff_disjoint_left.mp inf_le_right
    exact Disjoint.sup_left hx hy
  · have hx : Codisjoint (x ⊔ y) xᶜ := Codisjoint.mono_left le_sup_left codisjoint_compl_right
    have hy : Codisjoint (x ⊔ y) yᶜ := Codisjoint.mono_left le_sup_right codisjoint_compl_right
    exact Codisjoint.inf_right hx hy

-- (Mathlib: `Order/BooleanAlgebra/Basic.lean`)
theorem compl_inf : (x ⊓ y)ᶜ = xᶜ ⊔ yᶜ :=
  calc
    (x ⊓ y)ᶜ
    _ = (xᶜᶜ ⊓ yᶜᶜ)ᶜ := by rw [compl_compl x, compl_compl y]
    _ = (xᶜ ⊔ yᶜ)ᶜᶜ := by rw [@compl_sup]
    _ = xᶜ ⊔ yᶜ := by rw [compl_compl]

-- (Mathlib: in `Order/BooleanAlgebra/Basic.lean`)
instance (priority := 100) BooleanAlgebra.toGeneralizedBooleanAlgebra : GeneralizedBooleanAlgebra α
    where
  toDistribLattice := toDistribLattice
  toSDiff := toSDiff
  toBot := OrderBot.toBot
  sup_inf_sdiff _ _ := by
    rw [@sdiff_eq]
    rw [← @inf_sup_left]
    rw [@sup_compl_eq_top]
    rw [inf_top_eq]
  inf_inf_sdiff a b := by
    rw [sdiff_eq]
    have h : Disjoint (a ⊓ b) (a ⊓ bᶜ) :=
      Disjoint.mono inf_le_right inf_le_right disjoint_compl_right
    exact disjoint_iff.mp h

end My
