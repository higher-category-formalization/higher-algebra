module

public import HigherAlgebra.Spectra.Defs
public import HigherToposTheory.Chapter7.PointedObjects

open CategoryTheory SSet HigherToposTheory
open HigherAlgebra.FiniteSpaces HigherAlgebra.Spectra

universe u

/-- Higher Algebra, Remark 1.4.2.18 (p. 146). If `C` admits finite limits,
forgetting the point induces an equivalence from the spectrum objects of
`C∗` to those of `C`.

The equality after inclusion identifies the functor in every simplicial
degree with postcomposition by the target projection from pointed objects. -/
@[expose] public def HASpec.spectrumObjectsForgetPoint : Prop :=
  ∀ (C : SSet.{u+1}) [C.Quasicategory],
    (∀ (J : SSet.{u+1}) [J.Finite] (p : J ⟶ C), ∃ q : simplicialLeftCone J ⟶ C,
      simplicialLeftConeDiagram.app J ≫ q = p ∧ IsLimitDiagram q) →
    ∃ f : (spectrumObjects (pointedObjects C) : SSet.{u+1}) ⟶ (spectrumObjects C : SSet.{u+1}),
      f ≫ (spectrumObjects C).ι = (spectrumObjects (pointedObjects C)).ι ≫
        (ihom (pointedFiniteSpaces.{u} : SSet.{u+1})).map (pointedObjectsTarget C) ∧
      SimplicialMap.IsCategoricalEquivalence f
