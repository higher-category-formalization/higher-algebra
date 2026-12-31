module

public import HigherAlgebra.FinitePointed.Defs
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
public import HigherToposTheory.Chapter2.CartesianFibrations
public import HigherToposTheory.Chapter2.CocartesianEdges

open CategoryTheory HigherAlgebra Limits Opposite SSet
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

/-- Higher Algebra, Definition 4.8.3.1 (September 2017, p. 724).

For an ∞-operad `O`, a coCartesian `S`-family is a coCartesian fibration over
`O ⨯ S` whose projection from the actual fiber over each vertex of `S` is a
coCartesian fibration of ∞-operads. The operad structure on this fiber is
its projection to `O` followed by the structure map of `O`. The fiber
projection is a base change, so its coCartesian condition follows from the
global condition. The associative operad gives the monoidal case. The three
operad conditions use the same expanded specification as HA 2.1.2.12. -/
@[expose] public def HASpec.cocartesianMonoidalFamilyCharacterization : Prop :=
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
  let ρ (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) : N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
  let isInfinityOperad (X : SSet.{u}) [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u}) : Prop :=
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
    let two : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N) (x y : X _⦋0⦌),
      over x M → over y N → ∀ (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        (∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)) → comparison f x y z e
    let three : Prop := ∀ (N : FinitePointed.{u}) (z : ULift.{u} (Fin N.arity) → X _⦋0⦌),
      (∀ i, over (z i) (FinitePointed.obj 1)) → ∃ (y : X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        over y N ∧ ∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)
    one ∧ two ∧ three
  ∀ (S O C : SSet.{u}) [O.Quasicategory]
    (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O ⨯ S),
    isInfinityOperad O r →
    let vertex (s : S _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ S := SSet.const s
    let fiber (s : S _⦋0⦌) : SSet.{u} := pullback (q ≫ prod.snd) (vertex s)
    let projection (s : S _⦋0⦌) : fiber s ⟶ O :=
      pullback.fst (q ≫ prod.snd) (vertex s) ≫ q ≫ prod.fst
    let IsOperadFiber (s : S _⦋0⦌) : Prop :=
      ∃ h : (fiber s).Quasicategory, @isInfinityOperad (fiber s) h (projection s ≫ r)
    (IsCocartesianFibration q ∧
        ∀ s : S _⦋0⦌, IsCocartesianFibration (projection s) ∧ IsOperadFiber s) ↔
      (IsCocartesianFibration q ∧ ∀ s : S _⦋0⦌, IsOperadFiber s)
