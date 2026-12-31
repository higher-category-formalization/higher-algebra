module

public import HigherToposTheory.Chapter5.CompactlyGeneratedCategories
public import HigherToposTheory.Chapter7.FunctorFilteredColimits
import HigherToposTheory.Chapter5.AccessiblePresheafLocalization
import HigherToposTheory.Chapter5.AccessibleQuasicategoryComparison
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter6.LeftExactLocalizations.LocalizationLimitReflection
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter7.FilteredDiagonalBaseChange
import HigherToposTheory.Chapter7.OrdinaryNerveFilteredColimits
import HigherToposTheory.Chapter7.PresentableLeftExactFilteredColimits
import HigherToposTheory.Chapter7.ToposFilteredColimits

/-!
# Filtered colimits in compactly generated quasicategories

The Ind presentation gives a fully faithful right adjoint to a presheaf category
which preserves filtered colimits. We compare the two colimit functors after
this embedding. This avoids imposing left exactness on the reflector.
-/

open CategoryTheory SSet HigherToposTheory HigherToposTheory.FunctorFilteredColimits
open HigherToposTheory.FilteredDiagonalBaseChange

universe u

namespace HigherAlgebra

/-- A fully faithful right adjoint preserving filtered colimits reflects
left exactness of filtered colimits. -/
private theorem hasLeftExactFilteredColimits_of_preservingRightAdjoint
    {C P : SSet.{u + 1}} [C.Quasicategory] [P.Quasicategory]
    (hCol : PresheafAmbient.AdmitsSmallColimits.{u} C) (hLim : AdmitsFiniteColimits C.op)
    {L : P ⟶ C} {R : C ⟶ P} (hAdj : IsQuasicategoryLeftAdjoint L R)
    (hR : SimplicialMap.IsFullyFaithful R)
    (hCont : PreservesSmallKappaFilteredColimits.{u + 1, u, u} R Cardinal.aleph0)
    (hP : HasLeftExactFilteredColimits.{u + 1, u} P) :
    HasLeftExactFilteredColimits.{u + 1, u} C := by
  apply hasLeftExactFilteredColimits_of_admitsSmallColimits hCol
  intro I _ hI s hs
  obtain ⟨M⟩ := hP I hI
  have hI' : IsKappaFiltered I Cardinal.aleph0.{u} :=
    (isKappaFiltered_lift_iff.{u + 1, u, u + 1} I Cardinal.aleph0).1 (by
      rw [Cardinal.lift_aleph0]
      exact hI)
  -- Compare colimit functors via the identity on the indexing simplicial set.
  have hcomp := areHomotopic_colimitFunctorFromSection_comp (𝟙 I) R
    (fun q hq => by
      erw [simplicialRightConeFunctor.map_id, Category.id_comp]
      exact hCont hI' q hq)
    hs M.restrict_chooseCone
  erw [MonoidalClosed.pre_id, NatTrans.id_app, Category.id_comp] at hcomp
  let : (functorSimplicialSet I C).Quasicategory := functorSimplicialSet_quasicategory I C
  apply (isLeftExact_iff_preservesFiniteLimitDiagrams
    (admitsFiniteColimits_op_ihom I C hLim) _).2
  intro K hK q hq
  -- Postcomposition by R is itself a right adjoint on functor categories.
  apply isLimitDiagram_of_fullyFaithful hR
  erw [Category.assoc, isLimitDiagram_iff_of_areHomotopic (hcomp.comp_left q), ← Category.assoc]
  exact M.leftExact.isLimitDiagram_postcomp hK
    ((isQuasicategoryLeftAdjoint_ihom_map hAdj I).isLimitDiagram_comp q hq)

/-- In a compactly generated quasicategory, small filtered colimits commute
with finite limits. -/
public theorem hasLeftExactFilteredColimits_of_compactlyGenerated
    {C : SSet.{u + 1}} [C.Quasicategory] (h : IsCompactlyGeneratedQuasicategory.{u, u + 1} C) :
    HasLeftExactFilteredColimits.{u + 1, u} C := by
  obtain ⟨A, hA, e, he⟩ :=
    IsKappaAccessibleQuasicategory.isKappaAccessibleQuasicategoryInAmbient.{u, u, u + 1} h.2
  let : A.Quasicategory := hA
  obtain ⟨g, -, -, L, hAdj, hG, hCont⟩ :=
    exists_accessiblePresheafReflector_of_indPresentation Cardinal.isRegular_aleph0 he h.1.2
  let : (PresheafAmbient.presheaves.{u, u + 1} A).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2
      (functorSimplicialSet_quasicategory _ _)
  exact hasLeftExactFilteredColimits_of_preservingRightAdjoint h.1.2 h.1.admitsFiniteLimits
    hAdj hG hCont (PresheafAmbient.hasLeftExactFilteredColimits_presheaves A)

end HigherAlgebra
