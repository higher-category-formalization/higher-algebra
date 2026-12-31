module

public import HigherAlgebra.Spectra.Evaluation.Defs
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter6.SlicePresentability
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.StableQuasicategories

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherAlgebra.FiniteSpaces HigherAlgebra.Spectra
open LeanFormalizations.Quasicategories (IsStableQuasicategory IsZero)
open scoped Simplicial

universe u

/-- Higher Algebra, Proposition 1.4.4.4 (pp. 156–157). For presentable `C`,
the quasicategory `Sp(C)` is presentable and evaluation `Ω∞` at the pointed
zero-sphere admits a left adjoint `Σ∞₊`. If `D` is stable and presentable,
an exact functor `G : D ⟶ Sp(C)` admits a left adjoint precisely when its
composite with `Ω∞` does.

Smallness is relative to `u`. We require a pointed zero-sphere to exist
and allow every representative. Exactness means preservation of zero
objects and fiber sequences, as in the definition preceding HA 1.1.4.1.
A fiber sequence is a pullback square with a zero vertex at 01. -/
@[expose] public def HASpec.presentableSpectrumObjects : Prop :=
  let Sphere := {z : (pointedFiniteSpaces.{u} : SSet.{u+1}) _⦋0⦌ // IsZeroSphere z}
  let Fiber {X : SSet.{u+1}} (σ : (Δ[1] : SSet.{u+1}) ⊗ Δ[1] ⟶ X) :=
    IsZero X (σ.app (op ⦋0⦌) (squareShapeVertex 0 1)) ∧ IsPullbackSquare σ
  let Exact {X Y : SSet.{u+1}} (G : X ⟶ Y) :=
    (∀ x, IsZero X x → IsZero Y (G.app (op ⦋0⦌) x)) ∧
    ∀ σ : (Δ[1] : SSet.{u+1}) ⊗ Δ[1] ⟶ X, Fiber σ → Fiber (σ ≫ G)
  Nonempty Sphere ∧
  ∀ (C : SSet.{u+1}) [C.Quasicategory], IsPresentableQuasicategory.{u, u+1} C →
    let E := (spectrumObjects C : SSet.{u+1})
    E.Quasicategory ∧ IsPresentableQuasicategory.{u, u+1} E ∧
    ∀ z : Sphere,
      (∃ L : C ⟶ E, IsQuasicategoryLeftAdjoint L (omegaInfinity C z)) ∧
      ∀ (D : SSet.{u+1}) [D.Quasicategory], IsPresentableQuasicategory.{u, u+1} D →
        IsStableQuasicategory D → ∀ G : D ⟶ E, Exact G →
          ((∃ F : E ⟶ D, IsQuasicategoryLeftAdjoint F G) ↔
            ∃ H : C ⟶ D, IsQuasicategoryLeftAdjoint H (G ≫ omegaInfinity C z))
