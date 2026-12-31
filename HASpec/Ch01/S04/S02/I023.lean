module

public import HigherAlgebra.Spectra.Defs
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter4.FiniteColimits
public import HigherToposTheory.Chapter5.RightExact
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects
public import LeanFormalizations.Quasicategories.StableQuasicategories

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareRightEdge)
open LeanFormalizations.Quasicategories (IsFinal IsInitial IsStableQuasicategory)
open HigherAlgebra.FiniteSpaces HigherAlgebra.Spectra
open scoped Simplicial

universe u

/-- Higher Algebra, Corollary 1.4.2.23 (p. 147). Let `C` be a stable
quasicategory and `D` a quasicategory admitting finite limits. Then composition
with `Ω^∞ : Sp(D) → D` (evaluation at the pointed 0-sphere `S⁰`) induces a
categorical equivalence from the full subcategory of left-exact functors
`C → Sp(D)` to the full subcategory of left-exact functors `C → D`.

Left exactness is `HigherToposTheory.IsLeftExact` (HTT Definition 5.3.2.1 /
Remark 5.3.2.2), and the pointed 0-sphere `s0` is characterized as the right
edge `* → * ⨿ *` of a pushout square of `* ← ∅ → *` in `finiteSpaces`. -/
@[expose] public def HASpec.leftExactSpectrumObjects : Prop :=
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
    IsStableQuasicategory C → FiniteLimits D →
    ∀ s0 : Spt _⦋0⦌, IsZeroSphere s0 →
      let Ωinf : (spectrumObjects D : SSet.{u + 1}) ⟶ D :=
        (spectrumObjects D).ι ≫ evalAtVertex s0 D
      let L₁ := fullSubcategory ((ihom C).obj (spectrumObjects D : SSet.{u + 1})) fun x =>
        IsLeftExact ((functionSpaceVertexEquiv C (spectrumObjects D : SSet.{u + 1})).symm
          (HomotopyCategory.objEquiv x))
      let L₂ := fullSubcategory ((ihom C).obj D) fun x =>
        IsLeftExact ((functionSpaceVertexEquiv C D).symm (HomotopyCategory.objEquiv x))
      ∃ θ : (L₁ : SSet.{u + 1}) ⟶ (L₂ : SSet.{u + 1}),
        θ ≫ L₂.ι = L₁.ι ≫ (ihom C).map Ωinf ∧
        SimplicialMap.IsCategoricalEquivalence θ
