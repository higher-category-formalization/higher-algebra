module

public import HASpec.Ch04.S02.S02.I010
import all HigherToposTheory.Chapter1.MappingSpaces
import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherAlgebra.Quasicategory.FullSubcategory
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.LimitClosedSectionCategories
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration

open CategoryTheory HigherToposTheory Limits Opposite SSet
open HASpec.Ch04S05S01
open HASpec.WeaklyEnriched (IsAInfAlgebra mapsOver)
open LeanFormalizations.Quasicategories (sectionSpaceHomEquiv)
open scoped Simplicial

universe u

namespace HABook

-- Identify the specification's simplexwise restriction with restriction of sections.
private theorem restriction_eq {S A B X : SSet.{u}} (p : X ⟶ S)
    (f : A ⟶ B) {q : B ⟶ S} {r : A ⟶ S} (w : f ≫ q = r) :
    overMappingSpacePrecomp r q f w p = sectionSpaceRestrictTo p f w := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  apply SSet.yonedaEquiv.symm.injective
  apply sectionSpace_hom_ext
  change (sectionSpaceHomEquiv p r (stdSimplex.obj n.unop)
    (SSet.yonedaEquiv.symm ((overMappingSpacePrecomp r q f w p).app n x))).val =
      (sectionSpaceHomEquiv p r (stdSimplex.obj n.unop)
        (SSet.yonedaEquiv.symm ((sectionSpaceRestrictTo p f w).app n x))).val
  rw [← SSet.yonedaEquiv_symm_comp (f := sectionSpaceRestrictTo p f w),
    sectionSpaceHomEquiv_restrictTo]
  change (sectionSpaceHomEquiv p r (stdSimplex.obj n.unop)
    (SSet.yonedaEquiv.symm (SSet.yonedaEquiv
      ((sectionSpaceHomEquiv p r (stdSimplex.obj n.unop)).symm _)))).val = _
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]

-- The strict fiber can also be computed in the ambient relative mapping space,
-- since the inclusion of the algebra subcomplex is monic.
private theorem fiber_square {X Y Z : SSet.{u}} (f : X ⟶ Y) (i : Y ⟶ Z) [Mono i]
    (v : (Δ[0] : SSet.{u}) ⟶ Y) :
    IsPullback (strictPullbackFst f v) (strictPullbackSnd f v) (f ≫ i) (v ≫ i) := by
  have w : strictPullbackFst f v ≫ f = strictPullbackSnd f v ≫ v := by
    ext n x
    exact x.2
  refine ⟨⟨by rw [← Category.assoc, w, Category.assoc]⟩,
    ⟨PullbackCone.IsLimit.mk _ (fun c ↦ strictPullbackLift c.fst c.snd ?_)
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun c m h₁ h₂ ↦ ?_)⟩⟩
  · rw [← cancel_mono i, Category.assoc, Category.assoc]
    exact c.condition
  · apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    apply Prod.ext
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ n) x
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₂ n) x

/-- Higher Algebra, Definition 4.2.2.10. Restriction at 1 and its fibers. -/
public theorem aInfLeftModulesOverWeakEnrichment :
    HASpec.AInfLeftModulesOverWeakEnrichment.{u} := by
  intro O _ q hq
  let M := HASpec.WeaklyEnriched.aInfLeftModules q
  let A := mapsOver (cutMap ≫ assocToLMMap) q (IsAInfAlgebra (q ≫ lmProj))
  have : InnerFibration q := SimplicialMap.IsCategoricalFibration.innerFibration hq.2.2
  have : (overMappingSpace (Over.mk γMap) (Over.mk q)).Quasicategory :=
    PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration q _
  have : (overMappingSpace (Over.mk (cutMap ≫ assocToLMMap)) (Over.mk q)).Quasicategory :=
    PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration q _
  let R : (M : SSet.{u}) ⟶ (A : SSet.{u}) :=
    overMappingSpacePrecompLift _ _ deltaOpInclOne deltaOpInclOne_comp_γMap q _ _ (by
      intro z hz
      change IsAInfAlgebra (q ≫ lmProj) (overVertexMap _ q
        ((overMappingSpacePrecomp _ _ deltaOpInclOne deltaOpInclOne_comp_γMap q).app (op ⦋0⦌) z))
      rw [overVertexMap_precomp]
      exact hz.1)
  have hw : R ≫ A.ι = M.ι ≫
      overMappingSpacePrecomp _ _ deltaOpInclOne deltaOpInclOne_comp_γMap q := by
    unfold R overMappingSpacePrecompLift
    exact Subcomplex.lift_ι _ _
  refine ⟨⟨fullSubcategory_quasicategory _⟩, ⟨fullSubcategory_quasicategory _⟩, R, hw, ?_⟩
  intro a
  let v : (Δ[0] : SSet.{u}) ⟶ (A : SSet.{u}) := SSet.const a
  let : Mono deltaOpInclOne.{u} := by delta deltaOpInclOne; infer_instance
  have hR : InnerFibration (R ≫ A.ι) := by
    rw [hw, restriction_eq]
    have h := categoricalFibrations_sectionSpaceRestrictTo
      ((SimplicialMap.isCategoricalFibration_iff_categoricalFibrations q).1 hq.2.2)
      deltaOpInclOne deltaOpInclOne_comp_γMap
    have := SimplicialMap.IsCategoricalFibration.innerFibration
      ((SimplicialMap.isCategoricalFibration_iff_categoricalFibrations _).2 h)
    exact HigherAlgebra.Quasicategory.innerFibration_fullSubcategory_ι_comp
  have : InnerFibration (strictPullbackSnd R v) :=
    (innerFibration_iff _).2 (innerFibrations.of_isPullback (fiber_square R A.ι v)
      ((innerFibration_iff _).1 hR))
  exact ⟨SSet.quasicategory_of_innerFibration (strictPullbackSnd R v)⟩

end HABook
