module

public import HigherAlgebra.Spectra.Defs
public import HigherToposTheory.Chapter7.CoefficientSheafIntersection

open CategoryTheory MonoidalClosed SSet HigherToposTheory
open HigherAlgebra.FiniteSpaces HigherAlgebra.Spectra
open HigherToposTheory.CoefficientSheafIntersection

universe u

/-- Higher Algebra, Remark 1.4.2.9 (p. 142). If `C` admits finite limits, then
spectrum objects in the category of `K`-diagrams in `C` are canonically isomorphic
as a simplicial set to `K`-diagrams of spectrum objects in `C`.

The equality specifies the canonical map after inclusion into the ambient
functor category. It exchanges the pointed finite space and the parameter
in `K`. The parameter may be any simplicial set, including the empty one. -/
@[expose] public def HASpec.spectrumObjectsFunctorCategory : Prop :=
  ∀ (K C : SSet.{u+1}) [C.Quasicategory],
    (∀ (J : SSet.{u+1}) [J.Finite] (p : J ⟶ C), ∃ q : simplicialLeftCone J ⟶ C,
      simplicialLeftConeDiagram.app J ≫ q = p ∧ IsLimitDiagram q) →
    ∃ e : (spectrumObjects ((ihom K).obj C) : SSet.{u+1}) ≅
        (ihom K).obj (spectrumObjects C : SSet.{u+1}),
      e.hom ≫ (ihom K).map (spectrumObjects C).ι =
        (spectrumObjects ((ihom K).obj C)).ι ≫ (functorSwapIso pointedFiniteSpaces.{u} K C).hom
