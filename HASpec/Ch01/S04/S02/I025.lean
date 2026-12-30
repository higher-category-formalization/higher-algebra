module

public import HigherAlgebra.Spectra.Defs
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter4.FiniteColimits
public import HigherToposTheory.Chapter5.AmbientTowerHomotopyEqualizer
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import HigherToposTheory.Chapter7.PointedObjects
public import LeanFormalizations.Quasicategories.InitialObjects
public import Mathlib.CategoryTheory.Functor.OfSequence

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsZero)
open HigherAlgebra.Spectra
open scoped Simplicial

universe u

/-- Higher Algebra, Remark 1.4.2.25 (p. 147). If `C` admits finite limits,
`Sp(C)` is equivalent to the homotopy limit of the loop tower on `C∗`.
A functorial choice of loop squares exists in `C∗`, and any such choice
gives the comparison.

For the comparison obtained from Proposition 1.4.2.24 and Remark 1.4.2.18,
projection to degree zero followed by `pointedObjectsTarget C` recovers
evaluation at the pointed zero-sphere up to homotopy. -/
@[expose] public def HASpec.spectrumObjectsPointedLoopTower : Prop :=
  ∀ (C : SSet.{u + 1}) [C.Quasicategory],
    (∀ (J : SSet.{u + 1}) [J.Finite] (p : J ⟶ C), ∃ q : simplicialLeftCone J ⟶ C,
      simplicialLeftConeDiagram.app J ≫ q = p ∧ IsLimitDiagram q) →
    let D : SSet.{u + 1} := pointedObjects C
    let Q := (Δ[1] : SSet.{u + 1}) ⊗ Δ[1]
    let Squares := (ihom Q).obj D
    let LoopSection (t : D ⟶ Squares) : Prop :=
      t ≫ evalAtVertex (squareShapeVertex 1 1) D = 𝟙 D ∧
        ∀ x : D _⦋0⦌,
          let σ := (functionSpaceVertexEquiv Q D).symm (t.app (op ⦋0⦌) x)
          IsZero D (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)) ∧
          IsZero D (σ.app (op ⦋0⦌) (squareShapeVertex 0 1)) ∧
          IsPullbackSquare σ
    (∃ t, LoopSection t) ∧
      ∀ t : D ⟶ Squares, LoopSection t →
        let Ω : D ⟶ D := t ≫ evalAtVertex (squareShapeVertex 0 0) D
        let Y : ℕᵒᵖ ⥤ SSet.{u + 1} := Functor.ofOpSequence (X := fun _ => D) (fun _ => Ω)
        ∃ e : (spectrumObjects C : SSet.{u + 1}) ⟶ AmbientTower.towerHomotopyEqualizer Y,
          SimplicialMap.IsCategoricalEquivalence e
