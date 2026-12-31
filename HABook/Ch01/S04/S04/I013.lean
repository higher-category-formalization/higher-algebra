module

public import HASpec.Ch01.S04.S04.I013
import HigherAlgebra.Stable.ConnectiveColimits
import HigherToposTheory.Chapter5.AccessibleLocalizations
import HigherToposTheory.Chapter5.LiteralAccessibleProducts

open CategoryTheory HigherToposTheory
open HigherAlgebra.Stable

universe u

namespace HABook

private theorem accessible_iff_presentable_left {C : SSet.{u + 1}} [C.Quasicategory]
    (st : IsStable C) (hc : IsPresentableQuasicategory.{u, u + 1} C)
    {A B : ObjectProperty C.HomotopyCategory} (pair : IsTruncationPair A B) :
    IsAccessibleQuasicategory.{u, u + 1} (fullSubcategory C A : SSet.{u + 1}) ↔
      IsPresentableQuasicategory.{u, u + 1} (fullSubcategory C A : SSet.{u + 1}) := by
  refine ⟨fun h ↦ ⟨h, ?_⟩, And.left⟩
  intro K _ p
  exact pair.hasColimitsOfShape_fullSubcategory_left st (fun q ↦ hc.2 q) p

private theorem accessible_iff_presentable_right {C : SSet.{u + 1}} [C.Quasicategory]
    (hc : IsPresentableQuasicategory.{u, u + 1} C) {B : ObjectProperty C.HomotopyCategory}
    {L : C ⟶ (fullSubcategory C B : SSet.{u + 1})}
    (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory C B).ι) :
    IsAccessibleQuasicategory.{u, u + 1} (fullSubcategory C B : SSet.{u + 1}) ↔
      IsPresentableQuasicategory.{u, u + 1} (fullSubcategory C B : SSet.{u + 1}) := by
  let := fullSubcategory_quasicategory B
  exact ⟨IsPresentableQuasicategory.of_isLocalizationFunctor hL
    (isFullyFaithful_fullSubcategory_ι B) hc, And.left⟩

private theorem accessible_reflection_iff {C : SSet.{u + 1}} [C.Quasicategory]
    (hc : IsPresentableQuasicategory.{u, u + 1} C) {B : ObjectProperty C.HomotopyCategory}
    {L : C ⟶ (fullSubcategory C B : SSet.{u + 1})}
    (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory C B).ι) :
    AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} (L ≫ (fullSubcategory C B).ι) ↔
      IsAccessibleQuasicategory.{u, u + 1} (fullSubcategory C B : SSet.{u + 1}) := by
  let := fullSubcategory_quasicategory B
  have hff := isFullyFaithful_fullSubcategory_ι B
  have hCind : IsIndAccessible.{u} C := ((isPresentableQuasicategory_iff_isIndAccessible (C := C)).1 hc).1
  rw [AccessibleFunctorsDefinition.isAccessibleFunctor_iff_of_isIndAccessible hCind]
  refine ⟨fun ⟨_, cont⟩ ↦
    IsAccessibleQuasicategory.of_isLocalizationFunctor_isSmallKappaContinuous hL hff hc.1 cont,
    fun hB ↦ ?_⟩
  obtain ⟨κ, cont, col⟩ :=
    exists_isSmallKappaContinuous_rightAdjoint_of_isLocalizationAdjunction hL hff hc.1 hB
  exact ⟨κ, (hL.isSmallKappaContinuous col).comp cont⟩

end HABook
