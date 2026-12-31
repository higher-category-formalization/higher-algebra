module

public import HigherToposTheory.Chapter4.KappaSmallColimitStableSubcategory
public import HigherToposTheory.Chapter5.SiftedSimplicialSets
public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter7.PointedGroupObjects
import HigherToposTheory.Chapter5.SiftedPresheafGeneration
import HigherToposTheory.Chapter6.GroupoidResolutionReflectivity
import HigherToposTheory.Chapter7.GroupObjects
import HigherToposTheory.Chapter7.InfinityToposSiftedColimits

/-!
# Sifted colimits of group objects

The product criterion of HTT 7.2.2.4 expresses the group object condition
by an empty product in degree zero and binary products for pairs of faces.
Both pass to sifted colimits by HTT 5.5.8.11 and 5.5.8.12.
-/

public section

open CategoryTheory Opposite SSet HigherToposTheory
open scoped Simplicial

universe u

namespace HigherAlgebra.PointedObjects

/-- The group objects of an ∞-topos are closed under small sifted colimits
in the ∞-category of simplicial objects. -/
theorem stableUnderColimitsOfShape_groupObjectProperty {X K : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) [FunctorToTypes.Small.{u} K]
    (hK : HigherToposTheory.IsSifted K) : StableUnderColimitsOfShape (groupObjectProperty X) K := by
  let S := (simplexCategoryNerve.{u + 1}).op
  have group_iff (x : (simplicialObjectCategory X) _⦋0⦌) :
      groupObjectProperty X (SSet.HomotopyCategory.mk x) ↔
        IsGroupObject ((functionSpaceVertexEquiv S X).symm x) := by
    obtain ⟨U, rfl⟩ := (functionSpaceVertexEquiv S X).surjective x
    change IsGroupObject (simplicialObjectVertexEquiv X (functionSpaceVertexEquiv S X U)) ↔ _
    rw [GroupoidResolutionReflectivity.simplicialObjectVertexEquiv_functionSpaceVertexEquiv,
      Equiv.symm_apply_apply]
  refine stableUnderColimitsOfShape_iff.mpr fun c hc h => ?_
  have hv (k : K _⦋0⦌) := (isGroupObject_iff_isProductDiagram _).mp ((group_iff _).mp (h k))
  refine (group_iff _).mpr ((isGroupObject_iff_isProductDiagram _).mpr ⟨?_, ?_⟩)
  · rw [SimplicialObjectIn.yonedaEquiv_degree, isFinal_iff_isProductDiagram_emptyProductCone,
      ← emptyProductCone_comp]
    refine hX.isProductDiagram_colimitConeApex_of_sifted hK hc _ fun k => ?_
    rw [emptyProductCone_comp, ← isFinal_iff_isProductDiagram_emptyProductCone]
    rw [← SimplicialObjectIn.yonedaEquiv_degree]
    exact (hv k).1
  · intro n A B s hAB hs
    have hface (U : SimplicialObjectIn X) :
        faceProductDiagram (𝟙 S) A B s hs ≫ U = faceProductDiagram U A B s hs := by
      rw [← faceProductDiagram_comp, Category.id_comp]
    rw [← hface]
    refine hX.isProductDiagram_colimitConeApex_of_sifted hK hc _ fun k => ?_
    rw [hface]
    exact (hv k).2 n A B s hAB hs

end HigherAlgebra.PointedObjects
