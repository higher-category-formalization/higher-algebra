module

public import HigherAlgebra.Spectra.Defs
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SlicePresentability
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects
public import LeanFormalizations.Quasicategories.StableQuasicategories

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareRightEdge)
open LeanFormalizations.Quasicategories (IsFinal IsInitial IsStableQuasicategory)
open HigherAlgebra.FiniteSpaces HigherAlgebra.Spectra
open scoped Simplicial

universe u

/-- Higher Algebra, Corollary 1.4.4.5 (p. 157). Let `C` and `D` be presentable
quasicategories with `D` stable. Then precomposition with any left adjoint
`Σ^∞_+ : C → Sp(C)` to `Ω^∞ : Sp(C) → C` induces a categorical equivalence
`Fun^L(Sp(C), D) → Fun^L(C, D)` between full subcategories of left adjoint
functors.

Here `Ω^∞` is evaluation at any pointed 0-sphere `s0` in `pointedFiniteSpaces`,
characterized as the right edge `* → * ⨿ *` of a pushout square of
`* ← ∅ → *` in `finiteSpaces`. -/
@[expose] public def HASpec.leftAdjointSpectrumObjects : Prop :=
  let Sfin : SSet.{u + 1} := finiteSpaces.{u}
  let Spt : SSet.{u + 1} := pointedFiniteSpaces.{u}
  let IsZeroSphere (s0 : Spt _⦋0⦌) : Prop :=
    ∃ σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ Sfin,
      IsInitial Sfin (σ.app (op ⦋0⦌) (squareShapeVertex 0 0)) ∧
      IsFinal Sfin (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)) ∧
      IsFinal Sfin (σ.app (op ⦋0⦌) (squareShapeVertex 0 1)) ∧
      IsPushoutSquare σ ∧
      squareRightEdge σ = (functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) Sfin).symm s0.val
  let FunL (A B : SSet.{u + 1}) : ((ihom A).obj B).Subcomplex :=
    fullSubcategory ((ihom A).obj B) fun x =>
      ∃ G : B ⟶ A, IsQuasicategoryLeftAdjoint
        ((functionSpaceVertexEquiv A B).symm (HomotopyCategory.objEquiv x)) G
  ∀ (C D : SSet.{u + 1}) [C.Quasicategory] [D.Quasicategory],
    IsPresentableQuasicategory.{u, u + 1} C →
    IsPresentableQuasicategory.{u, u + 1} D →
    IsStableQuasicategory D →
    ∀ s0 : Spt _⦋0⦌, IsZeroSphere s0 →
      let Ωinf : (spectrumObjects C : SSet.{u + 1}) ⟶ C :=
        (spectrumObjects C).ι ≫ evalAtVertex s0 C
      ∀ suspInf : C ⟶ (spectrumObjects C : SSet.{u + 1}),
        IsQuasicategoryLeftAdjoint suspInf Ωinf →
        let L₁ := FunL (spectrumObjects C : SSet.{u + 1}) D
        let L₂ := FunL C D
        ∃ θ : (L₁ : SSet.{u + 1}) ⟶ (L₂ : SSet.{u + 1}),
          θ ≫ L₂.ι = L₁.ι ≫ (pre suspInf).app D ∧
          SimplicialMap.IsCategoricalEquivalence θ
