module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter5.FactorizationSystems
public import HigherToposTheory.Chapter5.LocallyCocartesianCriterion
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits Opposite SSet
open HigherToposTheory (IsCartesianEdge IsCocartesianEdge IsLocallyCocartesianEdge nerveEdge)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence IsCategoricalFibration)

universe u

namespace HASpec

/-- Higher Algebra, Remark 2.3.3.9 (September 2017, p. 260).
For an approximation `f : C ⟶ O` and a fibration of ∞-operads `g : O' ⟶ O`, the projection
`f' : P ⟶ O'` from the pullback of `f` along `g` is an approximation to `O'`.

The operad and fibration conditions follow Definitions 2.1.1.10, 2.1.2.3, 2.1.2.7 and 2.1.2.10.
The local predicate expands the approximation of Definition 2.3.3.6, including its factorization
for an arbitrary functor. The two lift conditions use the structure map of the target operad. -/
def operadApproximationBaseChange : Prop :=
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
  let inertEdge {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
    (∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ inert f) ∧
      IsCocartesianEdge p e
  let isOperadMap {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
    F ≫ q = p ∧ ∀ e : (Δ[1] : SSet.{u}) ⟶ X, inertEdge p e → inertEdge q (e ≫ F)
  let isOperadFibration {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
    isOperadMap p q F ∧ IsCategoricalFibration F
  let isApproximation {C O : SSet.{u}} (p : O ⟶ FinitePointed.nerve.{u}) (f : C ⟶ O) : Prop :=
    ∃ (D : SSet.{u}) (_ : D.Quasicategory) (i : C ⟶ D) (q : D ⟶ O),
      i ≫ q = f ∧ IsCategoricalEquivalence i ∧ IsCategoricalFibration q ∧
      (∀ (d : D _⦋0⦌) (N : FinitePointed.{u}),
        (q ≫ p).app (op ⦋0⦌) d = ComposableArrows.mk₀ N →
        ∀ j : ULift.{u} (Fin N.arity),
          ∃ e : (Δ[1] : SSet.{u}) ⟶ D,
            stdSimplex.δ 1 ≫ e = SSet.const d ∧
            e ≫ q ≫ p = nerveEdge (ρ N j) ∧
            IsLocallyCocartesianEdge (q ≫ p) e ∧ inertEdge p (e ≫ q)) ∧
      (∀ (d : D _⦋0⦌) (α : (Δ[1] : SSet.{u}) ⟶ O),
        stdSimplex.δ 0 ≫ α = SSet.const (q.app (op ⦋0⦌) d) →
        (∃ (M N : FinitePointed.{u}) (a : M ⟶ N), α ≫ p = nerveEdge a ∧
          a.toFun ⁻¹' {none} = {none}) →
        ∃ e : (Δ[1] : SSet.{u}) ⟶ D,
          stdSimplex.δ 0 ≫ e = SSet.const d ∧ e ≫ q = α ∧ IsCartesianEdge q e)
  ∀ (C O O' : SSet.{u}) [C.Quasicategory] [O.Quasicategory] [O'.Quasicategory]
    (p : O ⟶ FinitePointed.nerve.{u}) (p' : O' ⟶ FinitePointed.nerve.{u})
    (f : C ⟶ O) (g : O' ⟶ O),
    isInfinityOperad O p → isInfinityOperad O' p' → isOperadFibration p' p g →
    isApproximation p f →
    ∀ (P : SSet.{u}) (a : P ⟶ C) (f' : P ⟶ O'),
      IsPullback a f' f g → isApproximation p' f'

end HASpec
