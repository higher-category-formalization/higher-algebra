module

public import HigherAlgebra.Spectra.Evaluation.Defs
public import LeanFormalizations.Quasicategories.StableQuasicategories

open CategoryTheory SSet HigherToposTheory
open HigherAlgebra.FiniteSpaces HigherAlgebra.Spectra
open LeanFormalizations.Quasicategories (IsStableQuasicategory)
open scoped Simplicial

universe u

/-- Higher Algebra, Proposition 1.4.2.21 (p. 146). For a quasicategory `D`
admitting finite limits, stability is equivalent to the evaluation functor
`Ω∞ : Sp(D) ⟶ D` being an equivalence.

The first conjunct witnesses the choice of a pointed zero-sphere in
Notation 1.4.2.20. The criterion holds for every such choice. -/
@[expose] public def HASpec.stabilityBySpectrumEvaluation : Prop :=
  let Sphere := {s : (pointedFiniteSpaces.{u} : SSet.{u+1}) _⦋0⦌ // IsZeroSphere s}
  Nonempty Sphere ∧
    ∀ (D : SSet.{u+1}) [D.Quasicategory],
      (∀ (J : SSet.{u+1}) [J.Finite] (p : J ⟶ D), ∃ q : simplicialLeftCone J ⟶ D,
        simplicialLeftConeDiagram.app J ≫ q = p ∧ IsLimitDiagram q) →
      ∀ s : Sphere, IsStableQuasicategory D ↔
        SimplicialMap.IsCategoricalEquivalence (omegaInfinity D s)
