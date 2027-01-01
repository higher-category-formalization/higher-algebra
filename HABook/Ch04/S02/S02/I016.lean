module

public import HASpec.Ch04.S02.S02.I016
import HABook.Ch04.S01.S03.I019
import all HABook.Ch04.S02.S02.I012
import all HABook.Ch04.S02.S02.I020
import all HASpec.Ch04.S05.S01.I003
import HigherAlgebra.Operad.OperadFibrationCriterion
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.MapsOverBaseChange
import HigherToposTheory.Chapter2.NerveSimplices
import HigherToposTheory.Chapter5.LocallyCocartesianCriterion
import HigherAlgebra.Quasicategory.NerveCocartesianEdges
import HigherToposTheory.Chapter2.CocartesianEdges
import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
import HigherAlgebra.Quasicategory.MapsOver
import HigherAlgebra.Quasicategory.MapsOverPrecompositionFibers
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration
import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure

open CategoryTheory Limits HigherAlgebra HigherToposTheory Opposite SSet MonoidalClosed
open HASpec.Ch04S05S01 HASpec.WeaklyEnriched HigherAlgebra.Quasicategory
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence IsCategoricalFibration)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open scoped Simplicial

universe u

namespace HABook.ModuleFiber

private theorem retractAssoc : assocToLMMap.{u} ≫ lmToAssocMap = 𝟙 _ := by
  ext n x
  rfl

private theorem reflectInert (e : (Δ[1] : SSet.{u}) ⟶ assocNerve)
    (he : isInertEdge lmProj (e ≫ assocToLMMap)) : isInertEdge assocProj e := by
  refine ⟨?_, (isCocartesianEdge_iff_hasLift_firstOuterHorn _ _).2 ?_⟩
  · obtain ⟨M, N, f, hf, hi⟩ := he.1
    rw [Category.assoc, assocToLMMap_comp_lmProj] at hf
    exact ⟨M, N, f, hf, hi⟩
  intro n d c sq hd
  have t : CommSq (d ≫ assocToLMMap) (horn (0 + n + 2) 0).ι lmProj c :=
    ⟨by rw [Category.assoc, assocToLMMap_comp_lmProj, sq.w]⟩
  have := (isCocartesianEdge_iff_hasLift_firstOuterHorn _ _).1 he.2 n t
    (by rw [← Category.assoc, hd])
  exact ⟨⟨⟨t.lift ≫ lmToAssocMap, by rw [← Category.assoc, t.fac_left, Category.assoc,
    retractAssoc, Category.comp_id], by rw [Category.assoc]; exact t.fac_right⟩⟩⟩

private theorem cutAlgebra {C : SSet.{u}} (p : C ⟶ assocNerve) (A : assocNerve ⟶ C)
    (hA : isOperadMap assocProj (p ≫ assocProj) A) :
    IsAInfAlgebra (p ≫ assocProj) (cutMap ≫ A) := by
  rintro e ⟨m, n, α, rfl, hα⟩
  rw [← Category.assoc]
  apply hA.2
  apply reflectInert
  rw [show cutMap.{u} = nerveMap cutFunctor by rfl,
    show assocToLMMap.{u} = nerveMap assocToLM by rfl]
  rw [Quasicategory.nerveEdge_comp_nerveMap cutFunctor, Quasicategory.nerveEdge_comp_nerveMap assocToLM]
  exact ModuleFamilyProof.inertOperator _ (isInertFinStar_cutHom α hα)

private theorem assocInclusion : isOperadMap assocProj.{u} lmProj assocToLMMap := by
  refine ⟨assocToLMMap_comp_lmProj, fun e he ↦ ?_⟩
  obtain ⟨x, y, f, rfl⟩ := NerveSimplices.edge_exists e
  obtain ⟨⟨M, N, g, hg, hi⟩, _⟩ := he
  have eq := NerveSimplices.arrow_eq_of_edge_eq
    ((NerveSimplices.edge_map assocForget f).symm.trans hg)
  obtain rfl : M = assocForget.obj x := (congrArg Arrow.left eq).symm
  obtain rfl : N = assocForget.obj y := (congrArg Arrow.right eq).symm
  obtain rfl := (Arrow.mk_inj _ _).1 eq
  rw [show assocToLMMap.{u} = nerveMap assocToLM by rfl, NerveSimplices.edge_map]
  exact ModuleFamilyProof.inertOperator _ hi

variable {C O : SSet.{u}} [C.Quasicategory] [O.Quasicategory]
  {p : C ⟶ assocNerve} {q : O ⟶ lmNerve} {j : C ⟶ O}

private theorem inertOverAssoc (hp : IsOperadFibration assocProj p)
    (hq : IsOperadFibration lmProj q) (sq : IsPullback j p q assocToLMMap)
    (e : (Δ[1] : SSet.{u}) ⟶ C) :
    isInertEdge (p ≫ assocProj) e ↔ isInertEdge (q ≫ lmProj) (e ≫ j) := by
  have fp : Operad.IsOperadFibration (p ≫ assocProj) assocProj p := hp.2
  have fq : Operad.IsOperadFibration (q ≫ lmProj) lmProj q := hq.2
  have : InnerFibration q := IsCategoricalFibration.innerFibration hq.2.2
  obtain ⟨x, y, d, rfl⟩ : ∃ (x y : C _⦋0⦌) (d : Edge x y), SSet.yonedaEquiv.symm d.edge = e :=
    ⟨_, _, Edge.mk' (SSet.yonedaEquiv e), SSet.yonedaEquiv.symm_apply_apply e⟩
  change Operad.IsInertEdge (p ≫ assocProj) (SSet.yonedaEquiv.symm d.edge) ↔
    Operad.IsInertEdge (q ≫ lmProj) (SSet.yonedaEquiv.symm d.edge ≫ j)
  rw [fp.isInertEdge_iff, fq.isInertEdge_iff, Category.assoc, sq.w, ← Category.assoc]
  constructor
  · rintro ⟨hd, hi⟩
    have h := assocInclusion.2 _ hi
    refine ⟨?_, h⟩
    rw [Category.assoc, ← sq.w, ← Category.assoc, SSet.yonedaEquiv_symm_comp,
      SSet.yonedaEquiv_symm_comp] at h
    obtain ⟨_, l, hl, hw⟩ := fq.exists_inertLift hq.1.1 _ ((d.map j).map q) h
    rw [SSet.yonedaEquiv_symm_comp]
    exact isCocartesianEdge_map_of_isPullback sq d hd l ((fq.isInertEdge_iff _).1 hl).1
      (hw.trans (ConcreteCategory.congr_hom (congr_app sq.w _) d.edge))
  · exact fun ⟨hd, hi⟩ ↦ ⟨isCocartesianEdge_of_isPullback sq _ hd, reflectInert _ hi⟩

private theorem algebraBaseChange (hp : IsOperadFibration assocProj p)
    (hq : IsOperadFibration lmProj q) (sq : IsPullback j p q assocToLMMap) :
    ∃ e : (mapsOverSubcomplex (𝟙 assocNerve) p (isOperadMap assocProj (p ≫ assocProj)) : SSet.{u}) ≅
        (mapsOverSubcomplex assocToLMMap q (isOperadMap assocProj (q ≫ lmProj)) : SSet.{u}),
      e.hom ≫ Quasicategory.mapsOverInclusion _ _ _ =
        Quasicategory.mapsOverInclusion _ _ _ ≫ (ihom assocNerve).map j := by
  refine exists_mapsOverSubcomplex_iso_of_isPullback sq (Category.id_comp _) ?_
  intro F hF
  have w : F ≫ p ≫ assocProj = assocProj := by rw [← Category.assoc, hF, Category.id_comp]
  have w' : (F ≫ j) ≫ q ≫ lmProj = assocProj := by
    rw [Category.assoc, ← Category.assoc j, sq.w, Category.assoc p, assocToLMMap_comp_lmProj]
    exact w
  refine ⟨fun h ↦ ⟨w', fun e he ↦ ?_⟩, fun h ↦ ⟨w, fun e he ↦ ?_⟩⟩
  · rw [← Category.assoc]
    exact (inertOverAssoc hp hq sq _).1 (h.2 e he)
  · apply (inertOverAssoc hp hq sq _).2
    rw [Category.assoc]
    exact h.2 e he

private theorem aInfBaseChange (hp : IsOperadFibration assocProj p)
    (hq : IsOperadFibration lmProj q) (sq : IsPullback j p q assocToLMMap) :
    ∃ e : (mapsOverSubcomplex cutMap p (IsAInfAlgebra (p ≫ assocProj)) : SSet.{u}) ≅
        (mapsOverSubcomplex (cutMap ≫ assocToLMMap) q (IsAInfAlgebra (q ≫ lmProj)) : SSet.{u}),
      e.hom ≫ Quasicategory.mapsOverInclusion _ _ _ =
        Quasicategory.mapsOverInclusion _ _ _ ≫ (ihom deltaOpNerve).map j := by
  refine exists_mapsOverSubcomplex_iso_of_isPullback sq rfl ?_
  intro F _
  constructor
  · intro h e he
    rw [← Category.assoc]
    exact (inertOverAssoc hp hq sq _).1 (h e he)
  · intro h e he
    apply (inertOverAssoc hp hq sq _).2
    rw [Category.assoc]
    exact h e he

/-- Transport the bottom arrow of the square to the two categories of diagrams in O. -/
private theorem bottom (hp : IsOperadFibration assocProj p)
    (hq : IsOperadFibration lmProj q) (sq : IsPullback j p q assocToLMMap)
    {g : (mapsOverSubcomplex (𝟙 assocNerve) p (isOperadMap assocProj (p ≫ assocProj)) : SSet.{u}) ⟶
      (mapsOverSubcomplex cutMap p (IsAInfAlgebra (p ≫ assocProj)) : SSet.{u})}
    (hg : g ≫ Quasicategory.mapsOverInclusion _ _ _ =
      Quasicategory.mapsOverInclusion _ _ _ ≫ (pre cutMap).app C)
    (eg : IsCategoricalEquivalence g) :
    ∃ G : (mapsOverSubcomplex assocToLMMap q (isOperadMap assocProj (q ≫ lmProj)) : SSet.{u}) ⟶
        (mapsOverSubcomplex (cutMap ≫ assocToLMMap) q (IsAInfAlgebra (q ≫ lmProj)) : SSet.{u}),
      G ≫ Quasicategory.mapsOverInclusion _ _ _ =
        Quasicategory.mapsOverInclusion _ _ _ ≫ (pre cutMap).app O ∧
      IsCategoricalEquivalence G := by
  obtain ⟨a, ha⟩ := algebraBaseChange hp hq sq
  obtain ⟨b, hb⟩ := aInfBaseChange hp hq sq
  refine ⟨a.inv ≫ g ≫ b.hom, ?_, (IsCategoricalEquivalence.of_isIso a.inv).comp
    (eg.comp (IsCategoricalEquivalence.of_isIso b.hom))⟩
  rw [Category.assoc, Category.assoc, hb, reassoc_of% hg,
    ← (pre cutMap).naturality j, ← Category.assoc _ ((ihom assocNerve).map j),
    ← ha, Category.assoc a.hom, Iso.inv_hom_id_assoc]

private theorem square :
    deltaOpInclOne.{u} ≫ γMap = cutMap ≫ assocToLMMap :=
  deltaOpInclOne_comp_γMap

private theorem monoOne : Mono deltaOpInclOne.{u} := by
  exact mono_of_mono_fac (show deltaOpInclOne.{u} ≫ CartesianMonoidalCategory.fst _ _ = 𝟙 _ from
    CartesianMonoidalCategory.lift_fst _ _)

private theorem repleteSections (hq : IsOperadFibration lmProj q) :
    ObjectProperty.IsClosedUnderIsomorphisms
      fun F : (overMappingSpace (Over.mk (𝟙 lmNerve)) (Over.mk q)).HomotopyCategory ↦
        isOperadMap lmProj (q ≫ lmProj)
          (overMappingSpaceVertexEquiv _ _ (HomotopyCategory.objEquiv F)).left := by
  have : InnerFibration (Over.mk q).hom := IsCategoricalFibration.innerFibration hq.2.2
  have : (Over.mk q).left.Quasicategory := ‹O.Quasicategory›
  have : (overMappingSpace (Over.mk (𝟙 lmNerve)) (Over.mk q)).Quasicategory :=
    PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ _
  have : InnerFibration (q ≫ lmProj) :=
    (innerFibration_nerve_iff_quasicategory.{u,u} _).2 inferInstance
  refine ⟨fun {A B} i hA ↦ ?_⟩
  obtain ⟨H, -, hH⟩ := exists_homotopy_of_iso (F := HomotopyCategory.objEquiv A)
    (G := HomotopyCategory.objEquiv B) i
  have w : (overMappingSpaceVertexEquiv (Over.mk (𝟙 lmNerve)) (Over.mk q)
      (HomotopyCategory.objEquiv B)).left ≫ q = 𝟙 lmNerve := Over.w _
  refine ⟨by rw [← Category.assoc, w, Category.id_comp], fun e he ↦ ⟨?_, ?_⟩⟩
  · rw [Category.assoc, ← Category.assoc _ q, w, Category.id_comp]
    exact he.1
  · exact (isCocartesianEdge_comp_iff_of_homotopy (q := q ≫ lmProj) H hH e).1 (hA.2 e he).2

/-- The prescribed vertex of the strict fiber, expressed in the ambient category of diagrams. -/
private theorem algebraPoint (hp : IsOperadFibration assocProj p)
    (hq : IsOperadFibration lmProj q) (sq : IsPullback j p q assocToLMMap)
    {A : assocNerve ⟶ C} (hA : A ≫ p = 𝟙 _) (hAlg : isOperadMap assocProj (p ≫ assocProj) A) :
    (A ≫ j) ≫ q = assocToLMMap ∧ isOperadMap assocProj (q ≫ lmProj) (A ≫ j) := by
  constructor
  · rw [Category.assoc, sq.w, ← Category.assoc, hA, Category.id_comp]
  · refine Operad.IsOperadMap.comp hAlg ⟨?_, fun e he ↦ (inertOverAssoc hp hq sq e).1 he⟩
    rw [← Category.assoc, sq.w, Category.assoc, assocToLMMap_comp_lmProj]

end HABook.ModuleFiber

open HABook.ModuleFiber in
set_option maxHeartbeats 1200000 in
/-- Higher Algebra, Corollary 4.2.2.16. Restriction along γ induces an equivalence
on the fibers over an algebra and its restriction along Cut. -/
public theorem HABook.leftModulesFiberComparison : HASpec.leftModulesFiberComparison.{u} := by
  intro C M O _ _ _ p q j _ hp hq sq _ A hA hAlg
  refine ⟨cutAlgebra p A hAlg, ?_⟩
  obtain ⟨f, hf, ef⟩ := HABook.leftModulesAInfinityComparison O q hq
  obtain ⟨g, hg, eg⟩ := HABook.algebrasAInfinityComparison C p hp
  obtain ⟨G, hG, eG⟩ := bottom hp hq sq hg eg
  have : Mono assocToLMMap.{u} := mono_of_mono_fac retractAssoc
  have : Mono deltaOpInclOne.{u} := monoOne
  have hq' := (SimplicialMap.isCategoricalFibration_iff_categoricalFibrations _).1 hq.2.2
  obtain ⟨w, hj⟩ := algebraPoint hp hq sq hA hAlg
  obtain ⟨θ, hθ, eθ⟩ := @Quasicategory.exists_categoricalEquivalences_precompositionFibers
    assocNerve lmNerve deltaOpNerve _ O lmNerve q assocToLMMap (𝟙 lmNerve)
    (cutMap ≫ assocToLMMap) γMap
    (isOperadMap lmProj (q ≫ lmProj)) (isOperadMap assocProj (q ≫ lmProj))
    (IsAInfModule q) (IsAInfAlgebra (q ≫ lmProj))
    (repleteSections hq) ⟨fun i hF ↦ HABook.GammaRestriction.aInf_of_equivalent q hq i hF⟩
    hq' assocToLMMap deltaOpInclOne _ _ cutMap γMap square (Category.comp_id _) square
    (fun _ _ hF ↦ Operad.IsOperadMap.comp assocInclusion hF) (fun _ _ hF ↦ hF.1)
    f G hf hG ef.categoricalEquivalences eG.categoricalEquivalences (A ≫ j) w
    hj
  exact ⟨θ, hθ, IsCategoricalEquivalence.of_categoricalEquivalences θ eθ⟩
