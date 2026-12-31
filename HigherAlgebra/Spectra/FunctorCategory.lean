module

public import HigherAlgebra.Excision.FunctorCategory
public import HigherAlgebra.Spectra.Defs
import HigherToposTheory.Chapter4.FiniteProductDiagrams

/-!
# Spectrum objects in a functor category

When `C` admits finite limits (in particular, a final object and pullbacks),
spectrum objects in the functor category `Fun(K, C)` are canonically isomorphic
as a simplicial set to `K`-diagrams of spectrum objects in `C`.
-/

public section

open CategoryTheory Limits MonoidalClosed SSet HigherToposTheory
open HigherAlgebra.Excision HigherAlgebra.FiniteSpaces
open HigherToposTheory.CoefficientSheafIntersection
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

namespace HigherAlgebra.Spectra

private theorem exists_isFinal_of_finiteLimits {C : SSet.{u}}
    (hfin : ∀ (J : SSet.{u}) [J.Finite] (p : J ⟶ C), ∃ q : simplicialLeftCone J ⟶ C,
      simplicialLeftConeDiagram.app J ≫ q = p ∧ IsLimitDiagram q) :
    ∃ t, IsFinal C t := by
  have : Mono (initial.to (Δ[0] : SSet.{u})) := inferInstance
  have : (⊥_ SSet.{u}).Finite := SSet.finite_of_mono (initial.to (Δ[0] : SSet.{u}))
  obtain ⟨q, -, hq⟩ := hfin (⊥_ SSet.{u}) (initial.to C)
  exact ⟨SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) (⊥_ SSet.{u}) ≫ q),
    (isLimitDiagram_iff_isFinal_of_isInitial (K := ⊥_ SSet.{u}) initialIsInitial q).mp hq⟩

private theorem admitsPullbacks_of_finiteLimits {C : SSet.{u}}
    (hfin : ∀ (J : SSet.{u}) [J.Finite] (p : J ⟶ C), ∃ q : simplicialLeftCone J ⟶ C,
      simplicialLeftConeDiagram.app J ≫ q = p ∧ IsLimitDiagram q) :
    AdmitsPullbacks C := fun p => by
  have : (Λ[2, 2] : SSet.{u}).Finite := SSet.finite_of_mono (SSet.horn.{u} 2 2).ι
  exact hfin (Λ[2, 2] : SSet.{u}) p

/-- Spectrum objects in a functor category `Fun(K, C)` are canonically isomorphic
to `K`-diagrams of spectrum objects in `C`. -/
noncomputable def spectrumObjectsFunctorCategoryIso (K : SSet.{u+1}) {C : SSet.{u+1}}
    [C.Quasicategory] (ht : ∃ t, IsFinal C t) (hp : AdmitsPullbacks C) :
    (spectrumObjects ((ihom K).obj C) : SSet.{u+1}) ≅
      (ihom K).obj (spectrumObjects C : SSet.{u+1}) :=
  reducedExcisiveFunctorCategoryIso pointedFiniteSpaces.{u} K ht hp

/-- On the ambient functor categories the comparison isomorphism is the exchange of variables. -/
theorem spectrumObjectsFunctorCategoryIso_hom_ι (K : SSet.{u+1}) {C : SSet.{u+1}}
    [C.Quasicategory] (ht : ∃ t, IsFinal C t) (hp : AdmitsPullbacks C) :
    (spectrumObjectsFunctorCategoryIso K ht hp).hom ≫ (ihom K).map (spectrumObjects C).ι =
      (spectrumObjects ((ihom K).obj C)).ι ≫ (functorSwapIso pointedFiniteSpaces.{u} K C).hom :=
  reducedExcisiveFunctorCategoryIso_hom_ι pointedFiniteSpaces.{u} K ht hp

/-- Evaluation of the resulting diagram at a parameter is postcomposition
by evaluation at that parameter. -/
theorem spectrumObjectsFunctorCategoryIso_hom_evalAtVertex (K : SSet.{u+1}) {C : SSet.{u+1}}
    [C.Quasicategory] (ht : ∃ t, IsFinal C t) (hp : AdmitsPullbacks C) (k : K _⦋0⦌) :
    (spectrumObjectsFunctorCategoryIso K ht hp).hom ≫
        evalAtVertex k (spectrumObjects C : SSet.{u+1}) ≫ (spectrumObjects C).ι =
      (spectrumObjects ((ihom K).obj C)).ι ≫
        (ihom (pointedFiniteSpaces.{u} : SSet.{u+1})).map (evalAtVertex k C) :=
  reducedExcisiveFunctorCategoryIso_hom_evalAtVertex pointedFiniteSpaces.{u} K ht hp k

/-- If `C` admits finite limits, then spectrum objects in `Fun(K, C)` are canonically
isomorphic as a simplicial set to `K`-diagrams of spectrum objects in `C`, compatibly
with the exchange of variables on the ambient functor categories. -/
theorem exists_spectrumObjectsFunctorCategoryIso (K C : SSet.{u+1}) [C.Quasicategory]
    (hfin : ∀ (J : SSet.{u+1}) [J.Finite] (p : J ⟶ C), ∃ q : simplicialLeftCone J ⟶ C,
      simplicialLeftConeDiagram.app J ≫ q = p ∧ IsLimitDiagram q) :
    ∃ e : (spectrumObjects ((ihom K).obj C) : SSet.{u+1}) ≅
        (ihom K).obj (spectrumObjects C : SSet.{u+1}),
      e.hom ≫ (ihom K).map (spectrumObjects C).ι =
        (spectrumObjects ((ihom K).obj C)).ι ≫ (functorSwapIso pointedFiniteSpaces.{u} K C).hom :=
  ⟨spectrumObjectsFunctorCategoryIso K
      (exists_isFinal_of_finiteLimits hfin) (admitsPullbacks_of_finiteLimits hfin),
    spectrumObjectsFunctorCategoryIso_hom_ι K
      (exists_isFinal_of_finiteLimits hfin) (admitsPullbacks_of_finiteLimits hfin)⟩

end HigherAlgebra.Spectra
