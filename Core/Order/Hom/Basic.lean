import Core.Order.Monotone.Defs
import Core.Order.Basic
import Core.Logic.Equiv
import Core.Data.Set

/-! # Order isomorphisms, order homs

Mathlib: `Mathlib/Order/Hom/Basic.lean`. The order on subtypes is in `Order/Basic`, `Set.Ici` and
`Set.Icc` in `Order/Interval/Set/Defs`.

An order isomorphism `α ≃o β` is a bijection with `e a ≤ e b ↔ a ≤ b`. Mathlib defines it
as `RelIso (· ≤ ·) (· ≤ ·)`, a bijection preserving any relation; here it is its own
structure, extending `α ≃ β` (not in Mathlib), with Mathlib's field name `map_rel_iff'`.

An order hom `α →o β` is a monotone map, bundled with its proof (Mathlib's `OrderHom`). -/

universe u v

namespace My

/-! ### Order isomorphisms -/

structure OrderIso (α : Type u) (β : Type v) [LE α] [LE β] extends α ≃ β where
  map_rel_iff' : ∀ {a b : α}, toFun a ≤ toFun b ↔ a ≤ b

infixl:25 " ≃o " => OrderIso

namespace OrderIso

variable {α : Type u} {β : Type v} [LE α] [LE β]

instance : CoeFun (α ≃o β) (λ _ => α → β) :=
  sorry

theorem le_iff_le (e : α ≃o β) {x y : α} : e x ≤ e y ↔ x ≤ y :=
  sorry

end OrderIso

/-! ### Monotone maps, bundled -/

structure OrderHom (α : Type u) (β : Type v) [Preorder α] [Preorder β] where
  toFun : α → β
  monotone' : Monotone toFun

infixr:25 " →o " => OrderHom

namespace OrderHom

variable {α : Type u} {β : Type v} [Preorder α] [Preorder β]

instance : CoeFun (α →o β) (λ _ => α → β) :=
  sorry

theorem coe_mk (f : α → β) (hf : Monotone f) : ((⟨f, hf⟩ : α →o β) : α → β) = f :=
  sorry

protected theorem monotone (f : α →o β) : Monotone f :=
  sorry

theorem ext (f g : α →o β) (h : (f : α → β) = g) : f = g :=
  sorry

end OrderHom

end My
