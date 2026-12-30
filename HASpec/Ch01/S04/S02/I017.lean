module

public import HigherAlgebra.Spectra.Defs
public import LeanFormalizations.Quasicategories.StableQuasicategories

open CategoryTheory SSet HigherToposTheory
open HigherAlgebra.Spectra
open LeanFormalizations.Quasicategories (IsStableQuasicategory)

universe u

/-- Higher Algebra, Corollary 1.4.2.17 (p. 146). If `C` admits finite limits,
the quasicategory of spectrum objects of `C` is stable.

The limit hypothesis includes the empty diagram. The conclusion uses the
shared stability criterion of 1.1.3.4 for the full subcategory of 1.4.2.8. -/
@[expose] public def HASpec.stableSpectrumObjects : Prop :=
  ∀ (C : SSet.{u+1}) [C.Quasicategory],
    (∀ (J : SSet.{u+1}) [J.Finite] (p : J ⟶ C), ∃ q : simplicialLeftCone J ⟶ C,
      simplicialLeftConeDiagram.app J ≫ q = p ∧ IsLimitDiagram q) →
    IsStableQuasicategory (spectrumObjects C : SSet.{u+1})
