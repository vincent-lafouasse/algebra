import Core.Data.Set.Lattice
import Core.Data.Set.Image

/-! # Topological spaces

Mathlib: [`Mathlib/Topology/Defs/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/81afe3a0946c01d15986110352287a067ed4f2e4/Mathlib/Topology/Defs/Basic.lean).

A topology on `X` is a collection of *open* sets containing `univ` and closed under binary
intersections and arbitrary unions `⋃₀`. No distance and no ℝ: neighbourhoods, continuity and
closure are all said through open sets.

- `IsClosed s`: the complement is open (a class in Mathlib, so instances can find it);
- `interior s`: the largest open subset of `s`; `closure s`: the smallest closed superset;
  `frontier s`: their difference;
- `IsLocallyClosed s`: an open set intersected with a closed one; `coborder s`: the largest
  set in which `s` is closed;
- `Dense s`: every point is in `closure s`;
- `Continuous f`: preimages of open sets are open (a structure, so it is never unfolded);
- `IsOpenMap f`, `IsClosedMap f`: images of open (closed) sets are open (closed).

`IsOpen` is the root-namespace name for the class field; `isOpen_univ`, `IsOpen.inter` and
`isOpen_sUnion` are its interface. -/

universe u v

namespace My

open Set

class TopologicalSpace (X : Type u) where
  protected IsOpen : Set X → Prop
  protected isOpen_univ : IsOpen univ
  protected isOpen_inter : ∀ s t, IsOpen s → IsOpen t → IsOpen (s ∩ t)
  protected isOpen_sUnion : ∀ s, (∀ t ∈ s, IsOpen t) → IsOpen (⋃₀ s)

/-! ### Open sets -/

def IsOpen {X : Type u} [TopologicalSpace X] (s : Set X) : Prop :=
  TopologicalSpace.IsOpen s

section Defs

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] {s t : Set X}

theorem isOpen_univ : IsOpen (univ : Set X) :=
  TopologicalSpace.isOpen_univ

theorem IsOpen.inter (hs : IsOpen s) (ht : IsOpen t) : IsOpen (s ∩ t) :=
  TopologicalSpace.isOpen_inter s t hs ht

theorem isOpen_sUnion {s : Set (Set X)} (h : ∀ t ∈ s, IsOpen t) : IsOpen (⋃₀ s) :=
  TopologicalSpace.isOpen_sUnion s h

/-! ### Closed sets, interior, closure -/

class IsClosed (s : Set X) : Prop where
  isOpen_compl : IsOpen sᶜ

end Defs

def IsClopen {X : Type u} [TopologicalSpace X] (s : Set X) : Prop :=
  IsClosed s ∧ IsOpen s

-- an open set cut down by a closed one
def IsLocallyClosed {X : Type u} [TopologicalSpace X] (s : Set X) : Prop :=
  ∃ (U Z : Set X), IsOpen U ∧ IsClosed Z ∧ s = U ∩ Z

def interior {X : Type u} [TopologicalSpace X] (s : Set X) : Set X :=
  sUnion {u : Set X | IsOpen u ∧ u ⊆ s}

def closure {X : Type u} [TopologicalSpace X] (s : Set X) : Set X :=
  sInter {u : Set X | IsClosed u ∧ s ⊆ u}

def frontier {X : Type u} [TopologicalSpace X] (s : Set X) : Set X :=
  closure s \ interior s

-- everything except the points of `closure s` outside `s`: `s` is closed in it
-- (`coborder_def` is the interface)
def coborder {X : Type u} [TopologicalSpace X] (s : Set X) : Set X :=
  (closure s \ s)ᶜ

theorem coborder_def {X : Type u} [TopologicalSpace X] (s : Set X) :
    coborder s = (closure s \ s)ᶜ :=
  rfl

def Dense {X : Type u} [TopologicalSpace X] (s : Set X) : Prop :=
  ∀ x, x ∈ closure s

def DenseRange {α : Type v} {X : Type u} [TopologicalSpace X] (f : α → X) : Prop :=
  Dense (range f)

/-! ### Maps -/

structure Continuous {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) : Prop where
  isOpen_preimage : ∀ s, IsOpen s → IsOpen (f ⁻¹' s)

def IsOpenMap {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) :
    Prop :=
  ∀ U : Set X, IsOpen U → IsOpen (f '' U)

def IsClosedMap {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) :
    Prop :=
  ∀ U : Set X, IsClosed U → IsClosed (f '' U)

/-! ### Notation for a topology other than the instance -/

namespace Topology

/-- `IsOpen[t] s`: `s` is open for the topology `t` -/
scoped notation (name := IsOpen_of) "IsOpen[" t "]" => @IsOpen _ t

/-- `IsClosed[t] s`: `s` is closed for the topology `t` -/
scoped notation (name := IsClosed_of) "IsClosed[" t "]" => @IsClosed _ t

/-- `closure[t] s`: the closure of `s` for the topology `t` -/
scoped notation (name := closure_of) "closure[" t "]" => @closure _ t

/-- `Continuous[t₁, t₂] f`: `f` is continuous from `t₁` to `t₂` -/
scoped notation (name := Continuous_of) "Continuous[" t₁ ", " t₂ "]" => @Continuous _ _ t₁ t₂

end Topology

end My
