module

public import HigherAlgebra.Spectra.Defs
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter4.FiniteColimits
public import HigherToposTheory.Chapter5.AmbientTowerHomotopyEqualizer
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects
public import Mathlib.CategoryTheory.Functor.OfSequence

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareRightEdge)
open LeanFormalizations.Quasicategories (IsFinal IsInitial IsPointed IsZero)
open HigherAlgebra.FiniteSpaces HigherAlgebra.Spectra
open scoped Simplicial

universe u

/-- Higher Algebra, Proposition 1.4.2.24 (p. 147). Let `C` be a pointed
quasicategory admitting finite limits. Then `Ω^∞ : Sp(C) → C` lifts up to
homotopy to a categorical equivalence between `Sp(C)` and the homotopy limit
of the loop tower `⋯ → C --Ω→ C --Ω→ C`.

The loop functor `Ω` is given by any loop section `t : C ⟶ Fun(Δ¹ × Δ¹, C)`
evaluating to pullback squares with zero off-diagonal corners, matching
Notation 1.1.2.7. The homotopy limit of the tower is modeled by the Joyal
homotopy equalizer `AmbientTower.towerHomotopyEqualizer`, with `proj₀`
projecting to degree `0`. -/
@[expose] public def HASpec.spectrumObjectsLoopTower : Prop :=
  let Sfin : SSet.{u + 1} := finiteSpaces.{u}
  let Spt : SSet.{u + 1} := pointedFiniteSpaces.{u}
  let FiniteLimits (X : SSet.{u + 1}) : Prop :=
    ∀ (J : SSet.{u + 1}) [J.Finite] (p : J ⟶ X), ∃ q : simplicialLeftCone J ⟶ X,
      simplicialLeftConeDiagram.app J ≫ q = p ∧ IsLimitDiagram q
  let IsZeroSphere (s0 : Spt _⦋0⦌) : Prop :=
    ∃ σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ Sfin,
      IsInitial Sfin (σ.app (op ⦋0⦌) (squareShapeVertex 0 0)) ∧
      IsFinal Sfin (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)) ∧
      IsFinal Sfin (σ.app (op ⦋0⦌) (squareShapeVertex 0 1)) ∧
      IsPushoutSquare σ ∧
      squareRightEdge σ = (functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) Sfin).symm s0.val
  ∀ (C : SSet.{u + 1}) [C.Quasicategory], IsPointed C → FiniteLimits C →
    let Squares : SSet.{u + 1} := (ihom ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1])).obj C
    let square (S : Squares _⦋0⦌) : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ C :=
      (functionSpaceVertexEquiv _ C).symm S
    let LoopSection (t : C ⟶ Squares) : Prop :=
      t ≫ evalAtVertex (squareShapeVertex 1 1) C = 𝟙 C ∧
        ∀ x : C _⦋0⦌,
          IsZero C ((square (t.app (op ⦋0⦌) x)).app (op ⦋0⦌) (squareShapeVertex 1 0)) ∧
          IsZero C ((square (t.app (op ⦋0⦌) x)).app (op ⦋0⦌) (squareShapeVertex 0 1)) ∧
          IsPullbackSquare (square (t.app (op ⦋0⦌) x))
    ∀ s0 : Spt _⦋0⦌, IsZeroSphere s0 →
      ∀ t : C ⟶ Squares, LoopSection t →
        let Ωinf : (spectrumObjects C : SSet.{u + 1}) ⟶ C :=
          (spectrumObjects C).ι ≫ evalAtVertex s0 C
        let Ω : C ⟶ C := t ≫ evalAtVertex (squareShapeVertex 0 0) C
        let Y : ℕᵒᵖ ⥤ SSet.{u + 1} := Functor.ofOpSequence (X := fun _ => C) (fun _ => Ω)
        let T : SSet.{u + 1} := AmbientTower.towerHomotopyEqualizer Y
        let proj₀ : T ⟶ C :=
          pullback.fst (AmbientTower.towerDiagShift Y) (AmbientTower.towerCoherentEval Y) ≫
            Pi.π (fun m : ULift.{u + 1} ℕ => Y.obj (op m.down)) ⟨0⟩
        ∃ e : (spectrumObjects C : SSet.{u + 1}) ⟶ T,
          SimplicialMap.IsCategoricalEquivalence e ∧ AreHomotopic (e ≫ proj₀) Ωinf
