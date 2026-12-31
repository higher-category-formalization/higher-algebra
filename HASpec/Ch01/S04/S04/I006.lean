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

/-- Higher Algebra, Corollary 1.4.4.6 (p. 157). Let `D` be a presentable stable
quasicategory. Then evaluation on the sphere spectrum `𝕊 ∈ Sp` induces a
categorical equivalence `Fun^L(Sp, D) → D`, where `Fun^L(Sp, D)` is the full
subcategory of `Fun(Sp, D)` spanned by functors admitting right adjoints.

Here `Sp = Sp(S)` is `spectrumObjects spaces.{u}`, `Ω^∞ : Sp → S` is evaluation
at any pointed 0-sphere `s0` in `pointedFiniteSpaces`, `Σ^∞_+ : S → Sp` is any
left adjoint to `Ω^∞`, and the sphere spectrum is the image of any final object
of `spaces.{u}` under `Σ^∞_+`. -/
@[expose] public def HASpec.spectraUniversalProperty : Prop :=
  let Sfin : SSet.{u + 1} := finiteSpaces.{u}
  let Spt : SSet.{u + 1} := pointedFiniteSpaces.{u}
  let Sp : SSet.{u + 1} := spectrumObjects spaces.{u}
  let IsZeroSphere (s0 : Spt _⦋0⦌) : Prop :=
    ∃ σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ Sfin,
      IsInitial Sfin (σ.app (op ⦋0⦌) (squareShapeVertex 0 0)) ∧
      IsFinal Sfin (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)) ∧
      IsFinal Sfin (σ.app (op ⦋0⦌) (squareShapeVertex 0 1)) ∧
      IsPushoutSquare σ ∧
      squareRightEdge σ = (functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) Sfin).symm s0.val
  ∀ (D : SSet.{u + 1}) [D.Quasicategory],
    IsPresentableQuasicategory.{u, u + 1} D →
    IsStableQuasicategory D →
    ∀ s0 : Spt _⦋0⦌, IsZeroSphere s0 →
      let Ωinf : Sp ⟶ spaces.{u} := (spectrumObjects spaces.{u}).ι ≫ evalAtVertex s0 spaces.{u}
      ∀ suspInf : spaces.{u} ⟶ Sp, IsQuasicategoryLeftAdjoint suspInf Ωinf →
        ∀ t : spaces.{u} _⦋0⦌, IsFinal spaces.{u} t →
          let sphereSpectrum : Sp _⦋0⦌ := suspInf.app (op ⦋0⦌) t
          let FunLSpD := fullSubcategory ((ihom Sp).obj D) fun x =>
            ∃ G : D ⟶ Sp, IsQuasicategoryLeftAdjoint
              ((functionSpaceVertexEquiv Sp D).symm (HomotopyCategory.objEquiv x)) G
          SimplicialMap.IsCategoricalEquivalence (FunLSpD.ι ≫ evalAtVertex sphereSpectrum D)
