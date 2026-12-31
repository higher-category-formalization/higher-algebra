module

public import HigherToposTheory.Chapter6.SplitAugmentedSimplicialColimits
public import Mathlib.AlgebraicTopology.SimplexCategory.Rev
import HigherToposTheory.Chapter4.CofinalUndercategories
import HigherToposTheory.Chapter4.NerveHomotopyTheorems

/-!
# Absolute colimits from split simplicial extensions

HA 4.7.2.3–4 uses a least endpoint, whereas HTT 6.1.3.16 uses a greatest endpoint.
Reversing the ordinary ordinals as well as the marked ordinals recovers the original
simplicial diagram. The same cone construction commutes with postcomposition.
-/

open CategoryTheory HigherToposTheory SSet
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherAlgebra.Limits

noncomputable section

private def reversal : (simplexCategoryNerve.{u}).op ⟶ (simplexCategoryNerve.{u}).op :=
  opFunctor.map (nerveMap (AsSmall.down ⋙ SimplexCategory.rev ⋙ AsSmall.up))

private theorem reversal_involutive : reversal.{u} ≫ reversal = 𝟙 _ := by
  let r : AsSmall.{u} SimplexCategory ⥤ AsSmall.{u} SimplexCategory :=
    AsSmall.down ⋙ SimplexCategory.rev ⋙ AsSmall.up
  have h : r ⋙ r = 𝟭 _ := by
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ f ↦ ?_)
    change (r ⋙ r).map f = 𝟙 _ ≫ f ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    exact ULift.ext (SimplexCategory.rev_map_rev_map f.down)
  change opFunctor.map (nerveMap r) ≫ opFunctor.map (nerveMap r) = _
  rw [← Functor.map_comp]
  change opFunctor.map (nerveMap (r ⋙ r)) = _
  rw [h]
  exact opFunctor.map_id _

private theorem cofinal_reversal : IsCofinal reversal.{u} := by
  let : IsIso reversal.{u} := ⟨reversal, reversal_involutive, reversal_involutive⟩
  exact isCofinal_of_isIso _

variable {D : Type} [SmallCategory D]

private def endpointMap (R : EndpointSimplexCategory ⥤ D) :
    EndpointSimplexCategory.index.{u} ⟶ (nerve (AsSmall.{u} D)).op :=
  (nerveOpIso _).hom ≫ opFunctor.map (nerveMap (AsSmall.down ⋙ R ⋙ AsSmall.up))

private theorem endpointMap_base (R : EndpointSimplexCategory ⥤ D) :
    reversal.{u} ≫ simplicialObjectAugmentationInclusion ≫
      EndpointSimplexCategory.augmentationInclusion ≫ endpointMap R =
    opFunctor.map (nerveMap (AsSmall.down ⋙ SimplexCategory.rev ⋙
      EndpointSimplexCategory.ordinaryInclusion ⋙ R ⋙ AsSmall.up)) := by
  erw [simplicialObjectAugmentationInclusion_eq, EndpointSimplexCategory.augmentationInclusion,
    endpointMap, Category.assoc, nerveMap_op_comp_nerveOpIso_hom_assoc,
    nerveMap_op_comp_nerveOpIso_hom_assoc, Iso.inv_hom_id_assoc]
  rfl

/-- If the indexing functor factors through the ordinary endpoint inclusion after reversal,
the restricted diagram has a colimit cone preserved by every functor. -/
public theorem exists_absoluteColimit_of_reversedEndpointExtension
    (J : SimplexCategory ⥤ D) (R : EndpointSimplexCategory ⥤ D)
    (h : SimplexCategory.rev ⋙ EndpointSimplexCategory.ordinaryInclusion ⋙ R = J)
    {C : SSet.{u}} [C.Quasicategory] (W : (nerve (AsSmall.{u} D)).op ⟶ C) :
    ∃ c : simplicialRightCone (simplexCategoryNerve.{u}).op ⟶ C,
      simplicialJoinInl _ Δ[0] ≫ c =
        opFunctor.map (nerveMap (AsSmall.down ⋙ J ⋙ AsSmall.up)) ≫ W ∧
      IsColimitDiagram c ∧
      ∀ (B : SSet.{u}) [B.Quasicategory] (F : C ⟶ B), IsColimitDiagram (c ≫ F) := by
  let q := simplicialJoinBifunctor.map (reversal.{u} ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
    simplicialObjectAugmentationIso.hom ≫ EndpointSimplexCategory.augmentationInclusion ≫
      endpointMap R
  have colim {B : SSet.{u}} [B.Quasicategory] (V : (nerve (AsSmall.{u} D)).op ⟶ B) :
      IsColimitDiagram (q ≫ V) := by
    simp only [q, Category.assoc]
    apply (isColimitDiagram_restrict_iff cofinal_reversal _).1
    rw [← augmentedSimplicialObjectConeEquiv_apply]
    exact (AugmentedSimplicialObjectIn.isGeometricRealization_of_endpointExtension _
      (endpointMap R ≫ V) rfl).2
  refine ⟨q ≫ W, ?_, colim W, fun B _ F ↦ colim (W ≫ F)⟩
  subst J
  erw [← Category.assoc]
  apply congrArg (· ≫ W)
  dsimp only [q]
  erw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
    simplicialObjectAugmentationIso_inl_assoc]
  exact endpointMap_base R

end

end HigherAlgebra.Limits
