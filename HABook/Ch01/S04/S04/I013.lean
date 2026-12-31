module

public import HASpec.Ch01.S04.S04.I013
import HigherAlgebra.Limits.ColimitPreservation
import HigherAlgebra.Pointed.FiberPullbacks
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.Stable.ConnectiveColimits
import HigherAlgebra.Stable.TStructureColimits
import HigherAlgebra.Stable.TruncationColimits
import HigherAlgebra.Stable.TruncationSequence
import HigherToposTheory.Chapter5.PresentableJoyalPullbacks
import HigherToposTheory.Chapter5.SiftedPresheafGeneration
import HigherToposTheory.Chapter6.PresheafMappingContractibility
import HigherToposTheory.Chapter6.StronglySaturatedReflections
import HigherToposTheory.Chapter7.ClosedComplementSubtopos
import HigherToposTheory.Chapter5.AccessibleLocalizations
import HigherToposTheory.Chapter5.LiteralAccessibleProducts

open CategoryTheory Opposite HigherToposTheory
open HigherAlgebra.Limits HigherAlgebra.Stable HigherAlgebra.Pointed
open LeanFormalizations.Quasicategories (IsZero)
open SSet.HomotopyCategory (mk)
open scoped Simplicial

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

private theorem isZero_coreflection_iff {C : SSet.{u + 1}} [C.Quasicategory]
    (st : IsStable C) {A B : ObjectProperty C.HomotopyCategory} (pair : IsTruncationPair A B)
    {R : C ⟶ (fullSubcategory C A : SSet.{u + 1})}
    (hR : IsQuasicategoryLeftAdjoint (fullSubcategory C A).ι R) (x : C _⦋0⦌) :
    IsZero C ((R ≫ (fullSubcategory C A).ι).app (op ⦋0⦌) x) ↔ B (mk x) := by
  obtain ⟨a, b, f, g, hfg, ha, hb⟩ := pair.exists_hasFiberSequence x
  obtain ⟨e⟩ := pair.nonempty_iso_rightAdjoint st hfg ha hb hR
  constructor
  · intro hz
    obtain ⟨i⟩ := hfg.nonempty_iso_of_isZero_left st (isZero_of_nonempty_iso hz ⟨e.symm⟩)
    exact pair.isClosedUnderIsomorphisms_right.of_iso i.symm hb
  · intro hx
    have h := (pair.bijective_comp_homMk st hfg ha hb (w := a) ha).1
    let := pair.subsingleton_hom ha hx
    exact isZero_of_nonempty_iso (st.isZero_of_subsingleton h.subsingleton) ⟨e⟩

private theorem stableUnderColimitsOfShape_of_coreflection {C : SSet.{u + 1}} [C.Quasicategory]
    (st : IsStable C) {A B : ObjectProperty C.HomotopyCategory} (pair : IsTruncationPair A B)
    {R : C ⟶ (fullSubcategory C A : SSet.{u + 1})}
    (hR : IsQuasicategoryLeftAdjoint (fullSubcategory C A).ι R) {K : SSet.{u + 1}}
    (h : PreservesColimitsOfShape K (R ≫ (fullSubcategory C A).ι)) :
    StableUnderColimitsOfShape B K := by
  rw [stableUnderColimitsOfShape_iff]
  intro q hq hk
  let F := R ≫ (fullSubcategory C A).ι
  apply (isZero_coreflection_iff st pair hR _).1
  refine isZero_of_isInitial st.1 ((isInitial_iff_isWeaklyContractible_leftMappingSpace _).2 ?_)
  intro y
  have vertex : (simplicialJoinInr K Δ[0]).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) =
      simplicialRightConeVertex K := by
    change _ = (simplicialJoinInr K Δ[0]).app (op ⦋0⦌)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
    exact congrArg ((simplicialJoinInr K Δ[0]).app (op ⦋0⦌))
      (SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))
  have e := (congrArg ((q ≫ F).app (op ⦋0⦌)) vertex).trans
    ((app_simplicialRightConeVertex (q ≫ F)).trans (colimitConeApex_comp_app q F))
  refine e ▸ ClosedComplementSubtopos.isWeaklyContractible_leftMappingSpace_of_colimitDiagram
    (q ≫ F) (h q hq) y fun k ↦ ?_
  rw [← Category.assoc]
  exact (isInitial_iff_isWeaklyContractible_leftMappingSpace _).1
    ((isZero_coreflection_iff st pair hR _).2 (hk k)).1 y

private theorem accessible_truncations_iff {C : SSet.{u + 1}} [C.Quasicategory]
    (st : IsStable C) (hc : IsPresentableQuasicategory.{u, u + 1} C)
    {P Q : ObjectProperty C.HomotopyCategory} (ht : IsTStructure P Q)
    {L : C ⟶ (fullSubcategory C Q : SSet.{u + 1})}
    {R : C ⟶ (fullSubcategory C P : SSet.{u + 1})}
    (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory C Q).ι)
    (hR : IsQuasicategoryLeftAdjoint (fullSubcategory C P).ι R) :
    AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} (L ≫ (fullSubcategory C Q).ι) ↔
      AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} (R ≫ (fullSubcategory C P).ι) := by
  let := fullSubcategory_quasicategory Q
  let left := ht.isTruncationPair_left st
  let right := ht.isTruncationPair_right st
  have hCind : IsIndAccessible.{u} C := ((isPresentableQuasicategory_iff_isIndAccessible
    (C := C)).1 hc).1
  constructor
  · intro h
    have hQ := (accessible_reflection_iff hc hL).1 h
    obtain ⟨κ, hi, hcol⟩ := exists_isSmallKappaContinuous_rightAdjoint_of_isLocalizationAdjunction
      hL (isFullyFaithful_fullSubcategory_ι Q) hc.1 hQ
    apply (AccessibleFunctorsDefinition.isAccessibleFunctor_iff_of_isIndAccessible hCind).2
    refine ⟨κ, ⟨hcol, inferInstance, ?_⟩⟩
    intro K _ hK
    have hKC : HasColimitsOfShape K C := fun p ↦ hc.2 p
    have hKQ := HasColimitsOfShape.of_isReflectiveSubcategory
      (show IsReflectiveSubcategory Q from ⟨L, hL⟩) hKC
    have stableQ := (stableUnderColimitsOfShape_iff_preservesColimitsOfShape ht.2.1 hKC hKQ).2
      (hi.preserves_colimit hK)
    have stableQ' := stableUnderColimitsOfShape_shift st ht.2.1 stableQ (-1)
    exact (left.preservesColimitsOfShape_rightAdjoint st hKC stableQ' hR).comp
      (left.preservesColimitsOfShape_left_ι st)
  · intro h
    obtain ⟨κ, cont⟩ := (AccessibleFunctorsDefinition.isAccessibleFunctor_iff_of_isIndAccessible
      hCind).1 h
    apply (AccessibleFunctorsDefinition.isAccessibleFunctor_iff_of_isIndAccessible hCind).2
    refine ⟨κ, ⟨cont.domain, inferInstance, ?_⟩⟩
    intro K _ hK
    have stableQ' := stableUnderColimitsOfShape_of_coreflection st left hR
      (cont.preserves_colimit hK)
    have stableQ := stableUnderColimitsOfShape_shift st left.isClosedUnderIsomorphisms_right
      stableQ' 1
    rw [shift_shift st ht.2.1, neg_add_cancel, shift_zero st ht.2.1] at stableQ
    have hKC : HasColimitsOfShape K C := fun p ↦ hc.2 p
    exact right.preservesColimitsOfShape_leftAdjoint_comp_ι st hKC stableQ hL

end HABook
