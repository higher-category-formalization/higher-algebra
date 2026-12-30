module

public import HigherToposTheory.Chapter1.WeakContractibility
public import HigherToposTheory.Chapter5.CompactlyGeneratedCategories
public import HigherToposTheory.Chapter5.Filtered
public import HigherToposTheory.Chapter5.LiteralPresentableSections
public import HigherToposTheory.Chapter5.LocalObjectsAndEquivalences
public import HigherToposTheory.Chapter5.PrintedPresheafDensity
public import LeanFormalizations.Quasicategories.InitialObjects
import HigherAlgebra.Pointed.Presheaves
import HigherAlgebra.Presentable.CompactGeneration
import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter4.FiniteProductDiagrams
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.FilteredContractible
import HigherToposTheory.Chapter5.HomotopicCones
import HigherToposTheory.Chapter5.LocalizationMorphismColimits
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.PresheafPresentability
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter5.RepresentableEvaluationFunctors
import HigherToposTheory.Chapter6.EssentialImageClosure
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.LeftFibrationUniqueness
import HigherToposTheory.Chapter6.PresheafConnectivity
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import HigherToposTheory.Chapter7.PresheafHomotopyDimension

/-!
# Structural properties of pointed presheaves

Let `C` be a small pointed quasicategory and let `E ⊆ P(C)` be the full
subcategory of presheaves taking every zero object of `C` to a final space.
We establish the structural properties of `E` from Lemma 1.4.2.26 of Higher
Algebra:

* `E` coincides with the localization of `P(C)` at any edge from an initial
  presheaf to a final presheaf, hence is an accessible localization and is
  presentable.
* `E` is closed in `P(C)` under small limits and under small colimits
  indexed by weakly contractible (in particular, filtered) simplicial sets.
* Any lift of the Yoneda embedding through `E` preserves all small limits.
* `E` is compactly generated, via the conservative right adjoint inclusion
  `E ↪ P(C)` which preserves small filtered colimits.
-/

public section

open CategoryTheory MonoidalClosed Opposite SSet HigherToposTheory
open HigherToposTheory.LiteralPresentableSections
open LeanFormalizations.Quasicategories (IsZero IsPointed IsInitial IsFinal)
open scoped Simplicial

universe u w

namespace HigherAlgebra.Pointed

private theorem const_app_zero {K Y : SSet.{w}} (y : Y _⦋0⦌) (k : K _⦋0⦌) :
    (SSet.const y : K ⟶ Y).app (op ⦋0⦌) k = y := by
  have e := congrArg SSet.yonedaEquiv (SSet.const_comp (X := Δ[0]) k (SSet.const y : K ⟶ Y))
  rw [SSet.comp_const, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at e
  exact e.symm

private theorem areHomotopic_const_of_forall_isFinal {K Y : SSet.{w}} [Y.Quasicategory]
    {t : Y _⦋0⦌} (ht : IsFinal Y t) {d : K ⟶ Y} (hd : ∀ k, IsFinal Y (d.app (op ⦋0⦌) k)) :
    AreHomotopic d (SSet.const t) := by
  have : ((ihom K).obj Y).Quasicategory := functorSimplicialSet_quasicategory K Y
  have hf₁ : IsFinal ((ihom K).obj Y) (functionSpaceVertexEquiv K Y d) :=
    SliceClassification.isFinal_functor_of_pointwise fun k => by
      rw [evalAtVertex_app_functionSpaceVertexEquiv]
      exact hd k
  have hf₂ : IsFinal ((ihom K).obj Y) (functionSpaceVertexEquiv K Y (SSet.const t)) :=
    SliceClassification.isFinal_functor_of_pointwise fun k => by
      rw [evalAtVertex_app_functionSpaceVertexEquiv, const_app_zero]
      exact ht
  obtain ⟨a⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).mpr hf₁).isTerminal_homotopyCategory
  obtain ⟨b⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).mpr hf₂).isTerminal_homotopyCategory
  exact (areHomotopic_iff_nonempty_iso d (SSet.const t)).mpr ⟨a.uniqueUpToIso b⟩

private theorem isFinal_of_areHomotopic_const {K Y : SSet.{w}} [Y.Quasicategory]
    {t : Y _⦋0⦌} (ht : IsFinal Y t) {q : K ⟶ Y} (h : AreHomotopic q (SSet.const t))
    (v : K _⦋0⦌) : IsFinal Y (q.app (op ⦋0⦌) v) := by
  obtain ⟨e⟩ := h.iso_app_zero v
  exact isFinal_of_nonempty_iso ht
    ⟨eqToIso (congrArg HomotopyCategory.mk (const_app_zero t v).symm) ≪≫ e.symm⟩

variable {C : SSet.{u}} [C.Quasicategory]

private theorem mem_iff_isSLocalObject (hC : IsPointed C)
    (R : ObjectProperty (printedPresheaves C).HomotopyCategory)
    (hR : ∀ F : (printedPresheaves C) _⦋0⦌, R (HomotopyCategory.mk F) ↔
      ∀ x : C _⦋0⦌, IsZero C x → IsFinal spaces.{u}
        ((evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u}).app (op ⦋0⦌) F))
    {f : (Δ[1] : SSet.{u+1}) ⟶ printedPresheaves C}
    (hi : IsInitial (printedPresheaves C) (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
    (ht : IsFinal (printedPresheaves C) (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))
    (F : (printedPresheaves C) _⦋0⦌) :
    R (HomotopyCategory.mk F) ↔ IsSLocalObject {f} F := by
  obtain ⟨x₀, hx₀⟩ := hC
  rw [hR]
  constructor
  · intro hF
    exact (isLocal_iff_isFinal_evaluation hx₀.2 hi ht F).mpr (hF x₀ hx₀)
  · intro hloc x hx
    exact (isLocal_iff_isFinal_evaluation hx.2 hi ht F).mp hloc

/-- Pointed presheaves form the full subcategory of local objects for any edge
from an initial presheaf to a final presheaf. -/
theorem pointedPresheaves_eq_localObjectsSubcategory (hC : IsPointed C)
    (R : ObjectProperty (printedPresheaves C).HomotopyCategory)
    (hR : ∀ F : (printedPresheaves C) _⦋0⦌, R (HomotopyCategory.mk F) ↔
      ∀ x : C _⦋0⦌, IsZero C x → IsFinal spaces.{u}
        ((evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u}).app (op ⦋0⦌) F))
    {f : (Δ[1] : SSet.{u+1}) ⟶ printedPresheaves C}
    (hi : IsInitial (printedPresheaves C) (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
    (ht : IsFinal (printedPresheaves C) (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) :
    fullSubcategory (printedPresheaves C) R = localObjectsSubcategory {f} := by
  have hEq : R = localObjectProperty {f} := by
    funext z
    induction z using HomotopyCategory.rec with
    | mk F => exact propext (mem_iff_isSLocalObject hC R hR hi ht F)
  exact congrArg (fullSubcategory (printedPresheaves C)) hEq

/-- Pointed presheaves form an accessible localization of `printedPresheaves C`,
and in particular a presentable quasicategory. -/
theorem isAccessibleLocalization_pointedPresheaves (hC : IsPointed C)
    (R : ObjectProperty (printedPresheaves C).HomotopyCategory)
    (hR : ∀ F : (printedPresheaves C) _⦋0⦌, R (HomotopyCategory.mk F) ↔
      ∀ x : C _⦋0⦌, IsZero C x → IsFinal spaces.{u}
        ((evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u}).app (op ⦋0⦌) F)) :
    IsAccessibleLocalization.{u} R ∧
      IsPresentableQuasicategory.{u, u+1} (fullSubcategory (printedPresheaves C) R : SSet.{u+1}) := by
  have : (printedPresheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hP := isPresentableQuasicategory_printedPresheaves C
  obtain ⟨f, hi, ht⟩ := exists_initialToFinal_presheaves C
  have hAcc : IsAccessibleLocalization.{u} R :=
    (isAccessibleLocalization_iff_exists_small_isLocal hP R).mpr
      ⟨{f}, inferInstance, fun F => mem_iff_isSLocalObject hC R hR hi ht F⟩
  have hStrong := (isAccessibleLocalization_iff_isStronglyReflectiveSubcategory hP R).mp hAcc
  exact ⟨hAcc, hStrong.2.2⟩

omit [C.Quasicategory] in
/-- Pointed presheaves are closed under all small limits in `printedPresheaves C`. -/
theorem closedUnderSmallLimits_pointedPresheaves
    (R : ObjectProperty (printedPresheaves C).HomotopyCategory)
    (hR : ∀ F : (printedPresheaves C) _⦋0⦌, R (HomotopyCategory.mk F) ↔
      ∀ x : C _⦋0⦌, IsZero C x → IsFinal spaces.{u}
        ((evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u}).app (op ⦋0⦌) F))
    {K : SSet.{u+1}} [FunctorToTypes.Small.{u} K]
    (q : simplicialLeftCone K ⟶ printedPresheaves C) (hq : IsLimitDiagram q)
    (hbase : Subcomplex.range (simplicialLeftConeDiagram.app K ≫ q) ≤
      fullSubcategory (printedPresheaves C) R) :
    Subcomplex.range q ≤ fullSubcategory (printedPresheaves C) R := by
  apply range_le_fullSubcategory_of_vertices
  intro v
  apply (hR _).mpr
  intro x hx
  let ev := evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u}
  have hqe : IsLimitDiagram (q ≫ ev) := (presheaves.isLimitDiagram_functorSpaces_iff q).mp hq _
  obtain ⟨t, ht⟩ := exists_isFinal_spaces.{u}
  have hce : IsLimitDiagram (SSet.const t : simplicialLeftCone K ⟶ spaces.{u}) :=
    isLimitDiagram_of_forall_isFinal _ fun v' => by
      rw [const_app_zero]
      exact ht
  have hbase_hom : AreHomotopic (simplicialLeftConeDiagram.app K ≫ (q ≫ ev))
      (simplicialLeftConeDiagram.app K ≫ (SSet.const t : simplicialLeftCone K ⟶ spaces.{u})) := by
    rw [SSet.comp_const]
    refine areHomotopic_const_of_forall_isFinal ht fun k => ?_
    have hk : (simplicialLeftConeDiagram.app K ≫ q).app (op ⦋0⦌) k ∈
        (fullSubcategory (printedPresheaves C) R).obj (op ⦋0⦌) :=
      hbase (op ⦋0⦌) ⟨k, rfl⟩
    exact (hR _).mp ((mem_fullSubcategory_obj_zero R _).mp hk) x hx
  exact isFinal_of_areHomotopic_const ht (hqe.areHomotopic hce hbase_hom) v

omit [C.Quasicategory] in
/-- Pointed presheaves are closed under all small colimits indexed by weakly
contractible simplicial sets. -/
theorem closedUnderWeaklyContractibleColimits_pointedPresheaves
    (R : ObjectProperty (printedPresheaves C).HomotopyCategory)
    (hR : ∀ F : (printedPresheaves C) _⦋0⦌, R (HomotopyCategory.mk F) ↔
      ∀ x : C _⦋0⦌, IsZero C x → IsFinal spaces.{u}
        ((evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u}).app (op ⦋0⦌) F))
    {K : SSet.{u+1}} [FunctorToTypes.Small.{u} K] (hK : IsWeaklyContractible K)
    (q : simplicialRightCone K ⟶ printedPresheaves C) (hq : IsColimitDiagram q)
    (hbase : Subcomplex.range (simplicialRightConeDiagram.app K ≫ q) ≤
      fullSubcategory (printedPresheaves C) R) :
    Subcomplex.range q ≤ fullSubcategory (printedPresheaves C) R := by
  apply range_le_fullSubcategory_of_vertices
  intro v
  apply (hR _).mpr
  intro x hx
  let ev := evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u}
  have hqe : IsColimitDiagram (q ≫ ev) := (isColimitDiagram_functorSpaces_iff q).mp hq _
  obtain ⟨t, ht⟩ := exists_isFinal_spaces.{u}
  have hce : IsColimitDiagram (SSet.const t : simplicialRightCone K ⟶ spaces.{u}) :=
    isColimitDiagram_const_of_isWeaklyContractible hK t
  have hbase_hom : AreHomotopic (simplicialRightConeDiagram.app K ≫ (q ≫ ev))
      (simplicialRightConeDiagram.app K ≫
        (SSet.const t : simplicialRightCone K ⟶ spaces.{u})) := by
    rw [SSet.comp_const]
    refine areHomotopic_const_of_forall_isFinal ht fun k => ?_
    have hk : (simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k ∈
        (fullSubcategory (printedPresheaves C) R).obj (op ⦋0⦌) :=
      hbase (op ⦋0⦌) ⟨k, rfl⟩
    exact (hR _).mp ((mem_fullSubcategory_obj_zero R _).mp hk) x hx
  exact isFinal_of_areHomotopic_const ht (hqe.areHomotopic hce hbase_hom) v

omit [C.Quasicategory] in
/-- Pointed presheaves are closed under all small filtered colimits in
`printedPresheaves C`. -/
theorem closedUnderFilteredColimits_pointedPresheaves
    (R : ObjectProperty (printedPresheaves C).HomotopyCategory)
    (hR : ∀ F : (printedPresheaves C) _⦋0⦌, R (HomotopyCategory.mk F) ↔
      ∀ x : C _⦋0⦌, IsZero C x → IsFinal spaces.{u}
        ((evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u}).app (op ⦋0⦌) F))
    {K : SSet.{u+1}} [FunctorToTypes.Small.{u} K] (hK : HigherToposTheory.IsFiltered K)
    (q : simplicialRightCone K ⟶ printedPresheaves C) (hq : IsColimitDiagram q)
    (hbase : Subcomplex.range (simplicialRightConeDiagram.app K ≫ q) ≤
      fullSubcategory (printedPresheaves C) R) :
    Subcomplex.range q ≤ fullSubcategory (printedPresheaves C) R :=
  closedUnderWeaklyContractibleColimits_pointedPresheaves R hR hK.isWeaklyContractible q hq hbase

/-- Any factorization of the printed Yoneda embedding through a full subcategory
of `printedPresheaves C` preserves all small limits. -/
theorem preservesSmallLimitDiagrams_pointedYoneda
    (R : ObjectProperty (printedPresheaves C).HomotopyCategory)
    (j : (SSet.uliftFunctor.{u+1, u}).obj C ⟶
      (fullSubcategory (printedPresheaves C) R : SSet.{u+1}))
    (hj : j ≫ (fullSubcategory (printedPresheaves C) R).ι = printedYonedaEmbedding C) :
    PreservesSmallLimitDiagrams.{u} j := by
  intro K _ q hq
  apply isLimitDiagram_of_fullSubcategory R (q ≫ j)
  rw [Category.assoc, hj]
  apply isLimitDiagram_functor_of_pointwise
  intro x
  obtain ⟨y, rfl⟩ : ∃ y : C _⦋0⦌, x = printedYonedaEvaluationVertex y :=
    ⟨SSet.opObjEquiv x.down,
      congrArg ULift.up (Equiv.symm_apply_apply SSet.opObjEquiv x.down).symm⟩
  rw [Category.assoc]
  exact (isLimitDiagram_iff_of_areHomotopic
    ((areHomotopic_printedYonedaEmbedding_evalAtVertex y).comp_left q)).mpr
      (isLimitDiagram_comp_printedCovariantYonedaRestriction y q hq)

/-- The quasicategory of pointed presheaves on a small pointed quasicategory is
compactly generated. -/
theorem isCompactlyGeneratedQuasicategory_pointedPresheaves (hC : IsPointed C)
    (R : ObjectProperty (printedPresheaves C).HomotopyCategory)
    (hR : ∀ F : (printedPresheaves C) _⦋0⦌, R (HomotopyCategory.mk F) ↔
      ∀ x : C _⦋0⦌, IsZero C x → IsFinal spaces.{u}
        ((evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u}).app (op ⦋0⦌) F)) :
    IsCompactlyGeneratedQuasicategory.{u, u+1}
      (fullSubcategory (printedPresheaves C) R : SSet.{u+1}) := by
  let E := fullSubcategory (printedPresheaves C) R
  have : (printedPresheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : (E : SSet.{u+1}).Quasicategory := fullSubcategory_quasicategory R
  obtain ⟨hAcc, hPres⟩ := isAccessibleLocalization_pointedPresheaves hC R hR
  obtain ⟨L, hAdj, _⟩ := hAcc.2
  have hCont : IsSmallKappaContinuous.{u+1, u, u} E.ι Cardinal.aleph0.{u} := by
    refine ⟨⟨inferInstance, Cardinal.isRegular_aleph0, fun _ d => hPres.2 d⟩, inferInstance, ?_⟩
    intro K _ hK q hq
    have hP : ∀ c : simplicialRightCone K ⟶ printedPresheaves C, IsColimitDiagram c →
        (∀ k, R (HomotopyCategory.mk ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k))) →
          R (HomotopyCategory.mk (colimitConeApex c)) := by
      intro c hc hbase
      have hr : Subcomplex.range (simplicialRightConeDiagram.app K ≫ c) ≤ E :=
        range_le_fullSubcategory_of_vertices R _ hbase
      have hrc := closedUnderWeaklyContractibleColimits_pointedPresheaves R hR
        hK.isWeaklyContractible c hc hr
      exact (mem_fullSubcategory_obj_zero R _).mp
        (hrc (op ⦋0⦌) ⟨SSet.yonedaEquiv (simplicialRightConePoint.app K),
          (SSet.yonedaEquiv_comp _ c).symm⟩)
    exact LocalizationMorphismColimits.isColimitDiagram_fullSubcategory_ι hP hq
      (admitsSmallColimits_printedPresheaves C (K := K)
        (simplicialRightConeDiagram.app K ≫ q ≫ E.ι))
  have hff : SimplicialMap.IsFullyFaithful E.ι := isFullyFaithful_fullSubcategory_ι R
  obtain ⟨ff⟩ := hff.ordinary
  let : (mapHomotopyCategory E.ι).Full := ff.full
  let : (mapHomotopyCategory E.ι).Faithful := ff.faithful
  exact Presentable.isKappaCompactlyGenerated_of_jointlyConservative
    (I := PUnit.{1}) (A := fun _ => printedPresheaves C)
    hPres Cardinal.isRegular_aleph0
    (fun _ => isKappaAccessibleQuasicategory_printedPresheaves C Cardinal.isRegular_aleph0)
    (fun _ => E.ι) (fun _ => ⟨L, hAdj⟩) (fun _ => hCont)
    (fun f hf => by
      have := hf PUnit.unit
      exact isIso_of_fully_faithful (mapHomotopyCategory E.ι) f)

end HigherAlgebra.Pointed
