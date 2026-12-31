module

public import HASpec.Ch07.S03.S01.I014
import HigherAlgebra.Excision.NExcisive.ApproximationPostcomposition
import HigherAlgebra.Excision.NExcisive.TransfiniteExcision
import HigherAlgebra.FiniteSpaces.Colimits
import HigherAlgebra.Limits.FilteredFiniteLimits
import HigherAlgebra.Localization.InvertingEdgeClasses
import HigherAlgebra.Localization.PointwiseReflections
import HigherAlgebra.Quasicategories.Triangles
import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms
import HigherToposTheory.Chapter7.PresentableLeftExactFilteredColimits
import HigherToposTheory.Chapter7.SheafStalks

/-!
# Postcomposition on tangent bundles

The printed proof cites 7.3.1.13 and 6.2.1.24. Here we extend the excisive
approximation argument of 6.1.1.26, 6.1.1.33 and 6.2.1.20 to towers of
sufficiently large regular length. This avoids assuming that sequential
colimits commute with finite limits in a general presentable category.
-/

universe u

namespace HABook

open CategoryTheory MonoidalClosed Opposite SSet HigherToposTheory
open HigherAlgebra.Excision HigherAlgebra.FiniteSpaces HigherAlgebra.Localization
open HigherAlgebra.Quasicategories
open scoped Simplicial

open HigherAlgebra.Limits

/-- On pointed finite spaces every starting functor admits a comparison of any ordinal length
inverted by the source reflector. The target reflector inverts the same comparison after
postcomposition since each successor step passes the test against excisive functors. -/
private theorem commonComparison (α : Ordinal.{u}) (C D : SSet.{u + 1})
    [C.Quasicategory] [D.Quasicategory] (hC : IsPresentableQuasicategory.{u, u + 1} C)
    (hD : IsPresentableQuasicategory.{u, u + 1} D) (f : C ⟶ D)
    (hf : ∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K], IsFiltered K →
      ∀ c : simplicialRightCone K ⟶ C, IsColimitDiagram c → IsColimitDiagram (c ≫ f)) :
    let A : SSet.{u + 1} := pointedFiniteSpaces.{u}
    ∀ (L : (ihom A).obj C ⟶ (excisiveFunctors A C : SSet.{u + 1}))
      (L' : (ihom A).obj D ⟶ (excisiveFunctors A D : SSet.{u + 1})),
      IsQuasicategoryLeftAdjoint L (excisiveFunctors A C).ι →
      IsQuasicategoryLeftAdjoint L' (excisiveFunctors A D).ι →
      ∀ x : ((ihom A).obj C) _⦋0⦌,
      ∃ (J : nerve (Set (ULift.{u + 1} (Fin 2))) ⟶ (ihom A).obj A)
        (X : nerve (Set.Iic α) ⟶ (ihom A).obj C),
        let e := nerveIicEdge (α := α) (β := ⊥) (γ := ⊤) bot_le ≫ X
        IsJoinCube J ∧ IsTransfiniteApproximationTower J X ∧
        IsArrow e x (X.app (op ⦋0⦌) (nerveIicVertex α ⊤)) ∧ IsEquivalenceEdge (e ≫ L) ∧
        IsEquivalenceEdge (e ≫ (ihom A).map f ≫ L') := by
  intro A L L' hL hL' x
  have : A.Quasicategory := pointedFiniteSpaces_quasicategory
  have : ((ihom A).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : ((ihom A).obj D).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨t, ht⟩ := isPointed_pointedFiniteSpaces.{u}
  obtain ⟨J, hJ⟩ := exists_isJoinCube (S := ULift.{u + 1} (Fin 2))
    admitsFiniteColimits_pointedFiniteSpaces ht.2
  obtain ⟨F, rfl⟩ := (functionSpaceVertexEquiv A C).surjective x
  obtain ⟨X, hX, h₀⟩ := hJ.exists_isTransfiniteApproximationTower hC.admitsFiniteLimits hC.2 α F
  refine ⟨J, X, hJ, hX, ?_, ?_, ?_⟩
  · rw [← h₀]
    exact ⟨edgeSource_nerveIicEdge_comp _ _, edgeTarget_nerveIicEdge_comp _ _⟩
  · refine (isEquivalenceEdge_comp_leftAdjoint_iff hL _).2 ?_
    intro z hz
    obtain ⟨G, rfl⟩ := (functionSpaceVertexEquiv A C).surjective z
    change IsExcisive ((functionSpaceVertexEquiv A C).symm (functionSpaceVertexEquiv A C G)) at hz
    rw [Equiv.symm_apply_apply] at hz
    exact hX.isEquivalenceEdge_representedEdge hJ hC.admitsFiniteLimits hC.2
      (isNExcisive_one_iff.2 hz)
  · rw [← Category.assoc]
    refine (isEquivalenceEdge_comp_leftAdjoint_iff hL' _).2 ?_
    intro z hz
    obtain ⟨G, rfl⟩ := (functionSpaceVertexEquiv A D).surjective z
    change IsExcisive ((functionSpaceVertexEquiv A D).symm (functionSpaceVertexEquiv A D G)) at hz
    rw [Equiv.symm_apply_apply] at hz
    exact hX.isEquivalenceEdge_representedEdge_postcomp hD.2 hf fun β hβ ↦
      (hX.step β hβ).isEquivalenceEdge_representedEdge_postcomp hJ hC.admitsFiniteLimits f
        (isNExcisive_one_iff.2 hz)

/-- Higher Algebra, Proposition 7.3.1.14. Postcomposition by a functor preserving small
filtered colimits between presentable ∞-categories preserves excisive equivalences and
induces a functor on tangent bundles. -/
public theorem tangentBundlePostcomposition : HASpec.tangentBundlePostcomposition.{u} := by
  unfold HASpec.tangentBundlePostcomposition
  intro A C D _ _ hC hD f hf L L' hL hL'
  have : A.Quasicategory := pointedFiniteSpaces_quasicategory
  have : ((ihom A).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : (excisiveFunctors A C : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  have : (excisiveFunctors A D : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨κ, hκ, hcomm⟩ := exists_ordinalColimitsCommuteWithFiniteLimits hC
  have hlim : Order.IsSuccLimit κ.ord := Cardinal.isSuccLimit_ord hκ.aleph0_le
  let H := (ihom A).map f ≫ L'
  let T := (excisiveFunctors A C).ι ≫ H
  have ht : AreHomotopic H (L ≫ T) := by
    refine areHomotopic_of_pointwise_reflections hL (isFullyFaithful_fullSubcategory_ι _) H fun x ↦ ?_
    obtain ⟨J, X, hJ, hX, he, h₁, h₂⟩ := commonComparison κ.ord C D hC hD f hf L L' hL hL' x
    have hy : X.app (op ⦋0⦌) (nerveIicVertex κ.ord ⊤) ∈ (excisiveFunctors A C).obj (op ⦋0⦌) := by
      delta excisiveFunctors
      rw [mem_fullSubcategory_obj_zero]
      exact isNExcisive_one_iff.1 (hX.isCubeExcisive hJ hC hlim (hcomm κ hκ le_rfl).2.2)
    exact ⟨⟨_, hy⟩, _, he, h₁, h₂⟩
  refine ⟨fun e he ↦ ?_, T, ht.symm⟩
  apply (isEquivalenceEdge_iff_of_areHomotopic (ht.comp_left e)).2
  rw [← Category.assoc]
  exact UniversalToposSheafMorphisms.IsEquivalenceEdge.comp_functor he T

end HABook
