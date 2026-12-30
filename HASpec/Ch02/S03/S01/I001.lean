module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter2.CocartesianEdges
public import LeanFormalizations.Quasicategories.ComponentSubcomplex
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
public import LeanFormalizations.Quasicategories.WeakContractibility

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open HigherToposTheory (IsCocartesianEdge)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse componentSubcomplex
  IsWeaklyContractible rightMappingSpace rightMappingSpacePostcompose
  rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec


/-- Higher Algebra, Definition 2.3.1.1. An ∞-operad is unital if for every color `y` the
space of operations with empty input and output `y` is contractible.

As in 2.1.1.16, form this space from a sum `s` of the empty family by taking the components
over the unique pointed map `β : ⟨0⟩ ⟶ ⟨1⟩`. The data of this sum reduce to an object over
`⟨0⟩`, since there are no projections. Such an object exists. For any one choice, the
condition agrees with contractibility of the mapping space over `β` for every such object.
These spaces are Kan, so weak contractibility suffices. The three hypotheses are 2.1.1.10. -/
def unitalInfinityOperad : Prop :=
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
  let ρ (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) : N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
  ∀ (X : SSet.{u}) [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u}),
    let over (x : X _⦋0⦌) (M : FinitePointed.{u}) : Prop :=
      p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M
    let edgeOver {x y : X _⦋0⦌} (e : Edge x y) {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
      p.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ f
    let cocartesian {x y : X _⦋0⦌} (e : Edge x y) : Prop :=
      IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge)
    let mapOver (x y : X _⦋0⦌) {M N : FinitePointed.{u}} (f : M ⟶ N) :
        (rightMappingSpace x y).Subcomplex :=
      { obj n := {s | ∀ v : ⦋0⦌ ⟶ n.unop,
          edgeOver (rightMappingSpaceVertexEquiv x y ((rightMappingSpace x y).map v.op s)) f}
        map g s hs v := by simpa using hs (v ≫ g.unop) }
    let comparison {M N : FinitePointed.{u}} (f : M ⟶ N) (x y : X _⦋0⦌)
        (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)) : Prop :=
      ∃ φ : (mapOver x y f : SSet.{u}) ⟶ ∏ᶜ fun i ↦ (mapOver x (z i) (f ≫ ρ N i) : SSet.{u}),
        (∀ i, φ ≫ Pi.π _ i ≫ (mapOver x (z i) (f ≫ ρ N i)).ι =
          (mapOver x y f).ι ≫ rightMappingSpacePostcompose x (e i)) ∧
        HasSimplicialHomotopyInverse φ
    let one : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N), inert f →
      ∀ x, over x M → ∃ (y : X _⦋0⦌) (e : Edge x y), edgeOver e f ∧ cocartesian e
    let twoForAll : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N) (x y : X _⦋0⦌),
      over x M → over y N → ∀ (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        (∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)) → comparison f x y z e
    let three : Prop := ∀ (N : FinitePointed.{u}) (z : ULift.{u} (Fin N.arity) → X _⦋0⦌),
      (∀ i, over (z i) (FinitePointed.obj 1)) → ∃ (y : X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        over y N ∧ ∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)
    let empty := FinitePointed.obj.{u} 0
    let color := FinitePointed.obj.{u} 1
    let β : empty ⟶ color := ⟨Option.map fun _ ↦ ⟨0⟩, rfl⟩
    let nullary (s y : X _⦋0⦌) : (rightMappingSpace s y).Subcomplex :=
      componentSubcomplex fun c ↦
        ∃ a, π₀.mk a = c ∧ edgeOver (rightMappingSpaceVertexEquiv s y a) β
    one → twoForAll → three →
      (∃ s, over s empty) ∧
      ∀ s, over s empty →
        ((∀ y, over y color → IsWeaklyContractible (nullary s y : SSet.{u})) ↔
          ∀ t, over t empty → ∀ y, over y color → IsWeaklyContractible (mapOver t y β : SSet.{u}))

end HASpec
