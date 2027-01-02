module

public import HigherAlgebra.Quasicategories.Collage
public import HigherAlgebra.Quasicategories.LiftMappingSpaces
import HigherAlgebra.Quasicategories.CollageLimits
import HigherAlgebra.Quasicategories.CollageSlices
import HigherAlgebra.Quasicategory.DiscreteCommaLimits
import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration

/-!
# Maps from a diagram on a collage to a diagram on the base

Let `M` be the collage of `i : A ⟶ B` and the identity of `B`. A map `F : B ⟶ C` gives a diagram
on `M` by composition with the projection `M ⟶ B`. Maps from a diagram on `M` to this diagram are
determined by their restriction to `B`.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.PointwiseKanExtension
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherAlgebra.Quasicategory

noncomputable section

variable {A B C O : SSet.{u}} {q : C ⟶ O} {i : A ⟶ B}

/-- Let `F : B ⟶ C` be a map. Then restriction to `B` is a trivial Kan fibration on the space of
maps from a diagram on the collage of `i : A ⟶ B` and the identity to the diagram given by `F`. -/
theorem trivialKanFibrations_liftHomMap_collageInr [A.Quasicategory] [B.Quasicategory]
    [O.Quasicategory] (hq : categoricalFibrations q) {h : collage i (𝟙 B) ⟶ C} (F : B ⟶ C)
    (w : h ≫ q = (collageToBase i (𝟙 B) ≫ F) ≫ q) {y : B ⟶ collage i (𝟙 B)}
    (hy : collageInr i (𝟙 B) ≫ 𝟙 _ = y) :
    trivialKanFibrations (liftHomMap w (collageInr i (𝟙 B)) hy) := by
  have := ((categoricalFibrations_iff_innerFibration_and_liftsEquivalenceEdges _).1 hq).1
  have : C.Quasicategory := quasicategory_of_innerFibration q
  refine trivialKanFibrations_liftHomMap_of_isRelativeLimitDiagram hq w _
    isFullOnVertices_collageInr (fun x hx ↦ ?_) hy
  obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ := collage_vertex_cases x
  swap
  · exact (hx ⟨b, rfl⟩).elim
  have hf : IsFullOnVertices (𝟙 B) :=
    isFullOnVertices_of_exists_lift fun _ s _ ↦ ⟨s, Category.comp_id _⟩
  let κ := rightCommaCone (rangeVertexProperty (𝟙 B)) (i.app _ a)
  have hκ : simplicialJoinInl _ _ ≫ κ = SSet.const a ≫ i :=
    (point_rightCommaCone _ _).trans (SSet.const_comp _ _).symm
  have ha : (SSet.const a : (Δ[0] : SSet.{u}) ⟶ A) ≫ collageInl i (𝟙 B) = SSet.const _ :=
    SSet.const_comp _ _
  let c : simplicialLeftCone _ ⟶ collage i (𝟙 B) :=
    collageOfJoin (g := 𝟙 B) κ (SSet.const a) (simplicialJoinInr _ _ ≫ κ) hκ
      (Category.comp_id _).symm
  have hcκ : c ≫ collageToBase i (𝟙 B) = κ := collageOfJoin_toBase _ _ _ _ _
  refine ⟨_, c, simplicialJoinInr _ _ ≫ κ, (inl_collageOfJoin _ _ _ _ _).trans ha,
    inr_collageOfJoin _ _ _ _ _, fun {Y} d e hd he ↦ ?_, ?_⟩
  · have hd' : simplicialJoinInl (Δ[0] : SSet.{u}) Y ≫ d = SSet.const a ≫ collageInl i (𝟙 B) :=
      hd.trans ha.symm
    have hed : simplicialJoinInr (Δ[0] : SSet.{u}) Y ≫ d ≫ collageToBase i (𝟙 B) = e := by
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) he).trans ?_)
      rw [Category.assoc, collageInr_toBase, Category.comp_id]
    obtain ⟨m, hm, -⟩ := exists_map_comp_rightCommaCone (T := rangeVertexProperty (𝟙 B))
      (x := i.app _ a) (d ≫ collageToBase i (𝟙 B)) (e ≫ (fullOnVerticesIso _ hf).hom) (by
        refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hd').trans ?_)
        rw [Category.assoc, collageInl_toBase, SSet.const_comp]) (by
        rw [Category.assoc, fullOnVerticesIso_hom_ι, Category.comp_id]
        exact hed)
    refine ⟨m, ?_, fun m' hm' ↦ rightCommaLink_hom_ext (Eq.trans ?_ hm.symm)⟩
    · refine collage_hom_ext_of_join (SSet.const a) e ?_ ?_ hd' he ?_
      · exact (simplicialLeftConePoint.naturality_assoc m c).symm.trans
          ((Category.id_comp _).trans (inl_collageOfJoin _ _ _ _ _))
      · refine (simplicialLeftConeDiagram.naturality_assoc m c).symm.trans
          ((congrArg (m ≫ ·) (inr_collageOfJoin _ _ _ _ _)).trans ?_)
        refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ collageInr i (𝟙 B)) ?_)
        refine ((simplicialLeftConeDiagram.naturality_assoc m κ).trans ?_).trans hed
        exact congrArg (simplicialJoinInr _ _ ≫ ·) hm
      · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hcκ).trans hm)
    · rw [← hm', Category.assoc, hcκ]
  · have h := isRelativeLimitDiagram_inducedRightCommaCone_of_included
      (rangeVertexProperty (𝟙 B)) q F (i.app _ a) ⟨_, rfl⟩
    rw [← Category.assoc, hcκ]
    exact h

end

end HigherAlgebra.Quasicategory
