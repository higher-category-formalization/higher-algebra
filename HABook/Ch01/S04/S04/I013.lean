module

public import HASpec.Ch01.S04.S04.I013
import HigherAlgebra.Limits.ColimitPreservation
import HigherAlgebra.Localization.InvertedEdges
import HigherAlgebra.Localization.InvertingEdgeClasses
import HigherAlgebra.Pointed.FiberPullbacks
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.Stable.ConnectiveColimits
import HigherAlgebra.Stable.FiniteLimits
import HigherAlgebra.Stable.Generation.Presentability
import HigherAlgebra.Stable.Generation.Recognition
import HigherAlgebra.Stable.PointwiseTruncationPair
import HigherAlgebra.Stable.TStructureColimits
import HigherAlgebra.Stable.TruncationColimits
import HigherAlgebra.Stable.TruncationExchange
import HigherAlgebra.Stable.TruncationFunctors
import HigherAlgebra.Stable.TruncationSequence
import HigherToposTheory.Chapter5.PresentableJoyalPullbacks
import HigherToposTheory.Chapter5.SiftedPresheafGeneration
import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherToposTheory.Chapter6.LiteralAccessibility
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import HigherToposTheory.Chapter6.InvertedArrowsSmallGeneration
import HigherToposTheory.Chapter6.LocalizationAccessibilityCriterion
import HigherToposTheory.Chapter6.PresheafMappingContractibility
import HigherToposTheory.Chapter6.TruncationFiniteProducts
import HigherToposTheory.Chapter6.StronglySaturatedReflections
import HigherToposTheory.Chapter7.ClosedComplementSubtopos
import HigherAlgebra.Quasicategories.SimplexVertices
import HigherToposTheory.Chapter5.AccessibilityOfAdjoints
import HigherToposTheory.Chapter5.AccessibleLocalizations
import HigherToposTheory.Chapter5.AccessibleLocalizationGenerators
import HigherToposTheory.Chapter5.SmallSetLocalizations
import HigherToposTheory.Chapter5.LiteralAccessibleProducts
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.LocalEquivalences
open HigherToposTheory.SliceClassification (homEdge homEdge_naturality)
open HigherAlgebra.Localization HigherAlgebra.Quasicategories
open HigherAlgebra.Stable.Generation
open HigherAlgebra.Limits HigherAlgebra.Stable HigherAlgebra.Pointed
open LeanFormalizations.Quasicategories (IsZero)
open SSet.HomotopyCategory (homMk mk)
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

/-- Small generation of the inverted arrows gives a small family of connective objects.
Use the fibers of the reflection units at the endpoints of the generating arrows. -/
private theorem presentable_connective_of_continuous_reflection {C : SSet.{u + 1}} [C.Quasicategory]
    (st : IsStable C) (hc : IsPresentableQuasicategory.{u, u + 1} C)
    {P Q : ObjectProperty C.HomotopyCategory} (ht : IsTStructure P Q)
    {L : C ⟶ (fullSubcategory C (shift Q (-1)) : SSet.{u + 1})}
    (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory C (shift Q (-1))).ι)
    (hCont : ∃ κ : Cardinal.{u}, IsSmallKappaContinuous.{u + 1, u, u}
      (L ≫ (fullSubcategory C (shift Q (-1))).ι) κ) :
    IsPresentableQuasicategory.{u, u + 1} (fullSubcategory C P : SSet.{u + 1}) := by
  classical
  let B := shift Q (-1)
  let pair : IsTruncationPair P B := ht.isTruncationPair_left st
  let := pair.isClosedUnderIsomorphisms_right
  let := fullSubcategory_quasicategory B
  let F := L ≫ (fullSubcategory C B).ι
  have loc : IsLocalizationEndofunctor F := isLocalizationEndofunctor_of_leftAdjoint_fullSubcategory hL
  have image : essentialImageProperty F = B := essentialImageProperty_of_leftAdjoint_fullSubcategory hL
  have inverted : invertedEdges F = arrowsInvertedBy B := by
    rw [invertedEdges_eq_arrowsInvertedBy loc, image]
  obtain ⟨S, hsmall, hS, hclosure⟩ :=
    isSmallGeneratedStronglySaturated_of_mem_iff_isEquivalenceEdge_comp hc hc.1
      (G := F) (hCont.imp fun _ h ↦ h.toIsKappaContinuousOfSize)
      (fun m ↦ by rw [← inverted]; rfl) (isStronglySaturated_arrowsInvertedBy hc.2 B)
  let := hsmall
  obtain ⟨η, hη⟩ := ((localizationUnitCriterion F).out 1 3).1 loc
  have units (x) : IsLocalizationMorphism B (SSet.yonedaEquiv.symm (η.app x).edge) :=
    image ▸ η.isLocalizationMorphism_app hη x
  choose a f hf using fun x ↦ st.exists_hasFiberSequence_left (η.app x)
  have ha (x) : P (mk (a x)) := pair.left_of_isLocalizationMorphism st (hf x) (units x)
  let J := Shrink.{u} S × Fin 2
  let endpoint (i : J) : C _⦋0⦌ :=
    ((equivShrink.{u} S).symm i.1).val.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm i.2)
  let X (i : J) : C _⦋0⦌ := a (endpoint i)
  obtain ⟨D, hD, -⟩ := Generation.least X
  have presD := Generation.presentable hc st X D hD
  have leP : D ≤ P := hD.2 ⟨fun i ↦ ha (endpoint i), by
    intro σ hσ h₁ h₂
    obtain ⟨f₁, f₂, hf₁₂⟩ := hσ.exists_hasFiberSequence
    exact pair.left_of_hasFiberSequence st hf₁₂ h₁ h₂, by
    rw [isStableUnderSmallColimits_iff]
    intro K _ q hq hbase
    exact (stableUnderColimitsOfShape_iff.1 (pair.stableUnderColimitsOfShape_left st)) q hq
      hbase⟩
  obtain ⟨Q', ht', -⟩ := Generation.recognition hc st D presD hD.1.2.2 hD.1.2.1
  let B' := shift Q' (-1)
  have pair' : IsTruncationPair D B' := ht'.isTruncationPair_left st
  have hBB' : B ≤ B' := by
    intro Z hZ
    induction Z using SSet.HomotopyCategory.rec with
    | mk z => exact (pair'.right_iff st).2 fun x hx ↦ pair.subsingleton_hom (leP _ hx) hZ
  have hunit (i : J) : SSet.yonedaEquiv.symm (η.app (endpoint i)).edge ∈ arrowsInvertedBy B' :=
    ((isLocalizationMorphism_iff_mem_arrowsInvertedBy _ _).1
      (pair'.isLocalizationMorphism st (hf (endpoint i)) (hD.1.1 i)
        (hBB' _ ((mem_fullSubcategory_obj_zero B _).1
          (L.app (op ⦋0⦌) (endpoint i)).property)))).2
  have hgen : S ⊆ arrowsInvertedBy B' := by
    intro m hm
    let e := SSet.Edge.mk' (SSet.yonedaEquiv m)
    have em : SSet.yonedaEquiv.symm e.edge = m := Equiv.symm_apply_apply _ _
    have he : IsIso (homMk (e.map F)) :=
      (isEquivalenceEdge_yonedaEquiv_symm_comp_iff e F).1 (by rw [em]; exact (show m ∈ invertedEdges F from inverted.symm ▸ hS hm))
    have hIso := (EdgeClass.isEquivalenceEdge_edge_iff (e.map F)).2 he
    have hSat := isQuasisaturated_arrowsInvertedBy
      (isStable_iff_admitsPullbacks_and_admitsPushouts.1 st).2.2.1 B'
    let i := equivShrink.{u} S ⟨m, hm⟩
    have src : endpoint (i, 0) = C.δ 1 (SSet.yonedaEquiv m) := by
      dsimp only [endpoint, i]
      rw [Equiv.symm_apply_apply]
      exact (congrArg (fun w : Δ[1] ⟶ C ↦ w.app (op ⦋0⦌)
        (SSet.stdSimplex.obj₀Equiv.symm 0)) em.symm).trans (edge_app_zero e)
    have tgt : endpoint (i, 1) = C.δ 0 (SSet.yonedaEquiv m) := by
      dsimp only [endpoint, i]
      rw [Equiv.symm_apply_apply]
      exact (congrArg (fun w : Δ[1] ⟶ C ↦ w.app (op ⦋0⦌)
        (SSet.stdSimplex.obj₀Equiv.symm 1)) em.symm).trans (edge_app_one e)
    have h₀ := hunit (i, 0)
    have h₁ := hunit (i, 1)
    rw [src] at h₀
    rw [tgt] at h₁
    have square := homEdge_naturality η e
    have idEdge : e.map (𝟙 C) = e := SSet.Edge.ext rfl
    rw [idEdge] at square
    have naturality : homMk e ≫ homMk (η.app _) = homMk (η.app _) ≫ homMk (e.map F) := by
      simpa only [LocalizationUnit.app] using square
    obtain ⟨k, hk⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
      (homMk (η.app _) ≫ homMk (e.map F))
    have hm₀ := (hSat.mem_of_comp_eq hk.symm).1 h₀ (hSat.mem_of_isEquivalenceEdge _ hIso)
    rw [← em]
    exact (hSat.mem_of_comp_eq (naturality.trans hk.symm)).2.2 h₁ hm₀
  have hInv : invertedArrows F = arrowsInvertedBy B :=
    (Set.ext fun _ ↦ (isIso_homMk_iff_nonempty_invStruct _).symm).trans inverted
  have hB'B : B' ≤ B := by
    intro Z hZ
    induction Z using SSet.HomotopyCategory.rec with
    | mk z =>
      rw [← image, ← loc.isLocal_invertedArrows_iff z, hInv, isLocal_iff_nativePrecomposition]
      intro m hm
      have localS : IsLocal S z := (isLocal_iff_nativePrecomposition _ _).2
        fun n hn ↦ (isIso_nativePrecomposition_iff_representedEdge z n).2 (hgen hn z hZ)
      exact (isLocalEquivalence_iff_nativePrecomposition _ _).1
        ((IsPresentableQuasicategory.isLocalEquivalence_iff_mem_stronglySaturatedClosure.{u + 1, u}
          hc S m).2 (hclosure.symm ▸ hm))
        z ((isLocal_iff_nativePrecomposition _ _).1 localS)
  have same : D = P := by
    ext Z
    induction Z using SSet.HomotopyCategory.rec with
    | mk z => rw [pair'.left_iff st, pair.left_iff st, le_antisymm hB'B hBB']
  exact same ▸ presD

/-- Higher Algebra, Proposition 1.4.4.13. Both truncation adjoints exist, and the six
accessibility and presentability criteria agree for every choice of these adjoints. -/
public theorem accessibleTStructureEquivalences : HASpec.accessibleTStructureEquivalences.{u} := by
  unfold HASpec.accessibleTStructureEquivalences
  intro vertex FiberSequence CofiberSequence Stable Suspension shift IsTStructure
    C _ hc (st : IsStable C) P Q (ht : HigherAlgebra.Stable.IsTStructure P Q)
  let left := ht.isTruncationPair_left st
  let right := ht.isTruncationPair_right st
  refine ⟨right.isReflectiveSubcategory st, left.exists_isQuasicategoryLeftAdjoint_ι st, ?_⟩
  intro L R hL hR
  tfae_have 1 ↔ 2 := (accessible_iff_presentable_left st hc left).symm
  tfae_have 3 ↔ 4 := (accessible_iff_presentable_right hc hL).symm
  tfae_have 3 ↔ 5 := (accessible_iff_presentable_right hc hL).symm.trans
    (accessible_reflection_iff hc hL).symm
  tfae_have 5 ↔ 6 := accessible_truncations_iff st hc ht hL hR
  tfae_have 1 → 6 := by
    intro hP
    let := fullSubcategory_quasicategory P
    obtain ⟨-, κC, hκC⟩ := hc.1
    obtain ⟨-, κP, hκP⟩ := hP.1
    have regC := hκC.1.isRegular
    have regP := hκP.1.isRegular
    obtain ⟨κ, -, -, cont⟩ := hR.exists_isSmallKappaContinuous_rightAdjoint.{u, u + 1} regC regP
      ((isKappaAccessibleQuasicategory_iff_inAmbient.{u, u, u + 1} regC).1 hκC)
      ((isKappaAccessibleQuasicategory_iff_inAmbient.{u, u, u + 1} regP).1 hκP)
    apply (AccessibleFunctorsDefinition.isAccessibleFunctor_iff_of_isIndAccessible
      (isIndAccessible_iff.2 hc.1)).2
    exact ⟨κ, ⟨cont.domain, inferInstance, fun hK ↦
      (PreservesColimitsOfShape.comp (cont.preserves_colimit hK)
        (left.preservesColimitsOfShape_left_ι st))⟩⟩
  tfae_have 3 → 1 := by
    intro hQ
    have accessibleR := (accessible_truncations_iff st hc ht hL hR).1
      ((accessible_reflection_iff hc hL).2 hQ.1)
    obtain ⟨κ, cont⟩ := (AccessibleFunctorsDefinition.isAccessibleFunctor_iff_of_isIndAccessible
      (isIndAccessible_iff.2 hc.1)).1 accessibleR
    obtain ⟨Lneg, hLneg⟩ := left.isReflectiveSubcategory st
    apply presentable_connective_of_continuous_reflection st hc ht hLneg
    refine ⟨κ, ⟨cont.domain, inferInstance, ?_⟩⟩
    intro K _ hK
    have hKC : HasColimitsOfShape K C := fun p ↦ hc.2 p
    exact left.preservesColimitsOfShape_leftAdjoint_comp_ι st hKC
      (stableUnderColimitsOfShape_of_coreflection st left hR (cont.preserves_colimit hK)) hLneg
  tfae_finish

end HABook
