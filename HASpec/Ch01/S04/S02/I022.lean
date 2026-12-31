module

public import HigherAlgebra.Spectra.Defs
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter4.FiniteColimits
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareRightEdge)
open LeanFormalizations.Quasicategories (IsFinal IsInitial IsPointed)
open HigherAlgebra.Excision HigherAlgebra.FiniteSpaces HigherAlgebra.Spectra
open scoped Simplicial

universe u

/-- Higher Algebra, Proposition 1.4.2.22 (p. 147). Let `C` be a pointed
quasicategory admitting finite colimits and `D` a quasicategory admitting
finite limits. Then composition with `Ω^∞ : Sp(D) → D` (evaluation at the
pointed 0-sphere `S⁰` in pointed finite spaces) induces a categorical
equivalence `Exc_*(C, Sp(D)) → Exc_*(C, D)`.

The pointed 0-sphere `s0` is characterized as the right edge `* → * ⨿ *` of a
pushout square of `* ← ∅ → *` in `finiteSpaces`. -/
@[expose] public def HASpec.excisiveSpectrumObjects : Prop :=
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
  ∀ (C D : SSet.{u + 1}) [C.Quasicategory] [D.Quasicategory],
    IsPointed C → AdmitsFiniteColimits C → FiniteLimits D →
    ∀ s0 : Spt _⦋0⦌, IsZeroSphere s0 →
      let Ωinf : (spectrumObjects D : SSet.{u + 1}) ⟶ D :=
        (spectrumObjects D).ι ≫ evalAtVertex s0 D
      let E₁ := reducedExcisiveFunctors C (spectrumObjects D : SSet.{u + 1})
      let E₂ := reducedExcisiveFunctors C D
      ∃ θ : (E₁ : SSet.{u + 1}) ⟶ (E₂ : SSet.{u + 1}),
        θ ≫ E₂.ι = E₁.ι ≫ (ihom C).map Ωinf ∧
        SimplicialMap.IsCategoricalEquivalence θ
