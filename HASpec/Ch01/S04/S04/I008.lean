module

public import HigherAlgebra.Spectra.Defs
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter4.FiniteColimits
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects
public import LeanFormalizations.Quasicategories.StableQuasicategories

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareRightEdge)
open LeanFormalizations.Quasicategories (IsFinal IsInitial IsStableQuasicategory IsZero)
open HigherAlgebra.FiniteSpaces HigherAlgebra.Spectra
open scoped Simplicial

universe u

/-- Higher Algebra, Lemma 1.4.4.8 (p. 158). Let `C` be a stable quasicategory,
`D` a quasicategory admitting finite limits, and `G : C → Sp(D)` an exact
functor. If `Ω^∞ ∘ G : C → D` is fully faithful, then `G` is fully faithful.

Exactness is the printed definition before Proposition 1.1.4.1 (preserving
zero objects and fiber sequences), and `Ω^∞` is evaluation at any pointed
0-sphere `s0` in `pointedFiniteSpaces`. -/
@[expose] public def HASpec.fullyFaithfulToSpectrumObjects : Prop :=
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
  let FiberSequence {A : SSet.{u + 1}} (σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ A) : Prop :=
    IsZero A (σ.app (op ⦋0⦌) (squareShapeVertex 0 1)) ∧ IsPullbackSquare σ
  let Exact {A B : SSet.{u + 1}} (F : A ⟶ B) : Prop :=
    (∀ x : A _⦋0⦌, IsZero A x → IsZero B (F.app (op ⦋0⦌) x)) ∧
    ∀ σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ A, FiberSequence σ → FiberSequence (σ ≫ F)
  ∀ (C D : SSet.{u + 1}) [C.Quasicategory] [D.Quasicategory],
    IsStableQuasicategory C → FiniteLimits D →
    ∀ s0 : Spt _⦋0⦌, IsZeroSphere s0 →
      let Ωinf : (spectrumObjects D : SSet.{u + 1}) ⟶ D :=
        (spectrumObjects D).ι ≫ evalAtVertex s0 D
      ∀ G : C ⟶ (spectrumObjects D : SSet.{u + 1}),
        Exact G → SimplicialMap.IsFullyFaithful (G ≫ Ωinf) → SimplicialMap.IsFullyFaithful G
