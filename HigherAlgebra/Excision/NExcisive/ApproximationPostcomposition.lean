module

public import HigherAlgebra.Excision.NExcisive.ApproximationTower
import all HigherAlgebra.Excision.NExcisive.ApproximationStep
import HigherAlgebra.Excision.NExcisive.CartesianReplacement
import HigherAlgebra.Localization.InvertedRetracts
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms

/-!
# Postcomposition of excisive approximation maps

For the comparison in [HA 6.2.1.20](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=1079),
consider a single approximation step followed by any functor `g`. Factor the step on the join cube
before applying `g`. The first factor remains an equivalence at all nonempty subsets, and the second
remains an equivalence at the empty set. The cube obtained from the excisive test functor in the
target is Cartesian, so the retraction argument still applies. If `g` preserves sequential colimits,
the result extends to the arrow from the first stage to the colimit of the tower.
-/

public section

open CategoryTheory MonoidalClosed SSet HigherToposTheory
open HigherAlgebra.Limits HigherAlgebra.Localization HigherAlgebra.Quasicategories
open HigherToposTheory.LocalEquivalences (representedEdge)
open HigherToposTheory.LeftExactInfinityCategories (AdmitsFiniteLimits)
open HigherToposTheory.UniversalToposSheafMorphisms (IsEquivalenceEdge.comp_functor)
open scoped Simplicial

universe u

namespace HigherAlgebra.Excision

variable {S : Type u} [Finite S] {C D D' : SSet.{u}}
  [C.Quasicategory] [D.Quasicategory] [D'.Quasicategory]
  {J : nerve (Set S) ⟶ (ihom C).obj C}

/-- After arbitrary postcomposition, every cube-excisive test functor in the target still
inverts an approximation step. -/
theorem IsApproximationStep.isEquivalenceEdge_representedEdge_postcomp
    (hJ : IsJoinCube J) (hD : AdmitsFiniteLimits D) {F : C ⟶ D}
    {θ : (Δ[1] : SSet.{u}) ⟶ (ihom C).obj D} (h : IsApproximationStep J F θ)
    (g : D ⟶ D') {G : C ⟶ D'} (hG : IsCubeExcisive S G) :
    IsEquivalenceEdge (representedEdge (functionSpaceVertexEquiv C D' G)
      (θ ≫ (ihom C).map g)) := by
  obtain ⟨Z, η, hη, rfl⟩ := h
  obtain ⟨f, hf⟩ := hJ.exists_isUnionArrow (R := J) hJ.isStronglyCocartesianCube
  obtain ⟨m, μ, hm, h₁, h₂⟩ := exists_factorization hD hf hη hη.isArrow hη.isEquivalenceEdge
  have t := (isTriangle_evalAtVertex_empty hf h₁ h₂).map ((ihom _).map ((ihom C).map g))
  rw [Category.assoc _ (precompFamily J D), precompFamily_map_map, ← Category.assoc] at t
  refine isEquivalenceEdge_representedEdge_of_retraction (i := precompFamily J D')
    (r := evalAtVertex (nerveVertex ∅) _) ?_ t ?_ ?_
  · rw [precompFamily_evalAtVertex, hJ.empty, Equiv.symm_apply_apply, pre_id]
    rfl
  · rw [Category.assoc, ihom_map_comp_evalAtVertex, ← Category.assoc]
    exact IsEquivalenceEdge.comp_functor
      (isEquivalenceEdge_evalAtVertex_empty hJ hf hη hm h₁ h₂) _
  · rw [precompFamily_app]
    refine IsCartesianCube.isEquivalenceEdge_representedEdge (.of_evalAtVertex fun c ↦ ?_)
      fun T hT ↦ ?_
    · rw [Category.assoc, ihom_map_comp_evalAtVertex, ← Category.assoc]
      exact hG _ (hJ.isStronglyCocartesianCube c)
    · rw [Category.assoc, ihom_map_comp_evalAtVertex, ← Category.assoc]
      exact IsEquivalenceEdge.comp_functor (hη.isEquivalenceEdge T hT) _

/-- If postcomposition preserves sequential colimits, every cube-excisive test functor in the
target inverts the postcomposed comparison from the first stage to the colimit. -/
theorem IsApproximationTower.isEquivalenceEdge_representedEdge_postcomp
    (hJ : IsJoinCube J) (hD : AdmitsFiniteLimits D)
    {X : nerve (WithTop (ULift.{u} ℕ)) ⟶ (ihom C).obj D} (h : IsApproximationTower J X)
    {g : D ⟶ D'} (hg : ∀ q : simplicialRightCone (nerve (ULift.{u} ℕ)) ⟶ D,
      IsColimitDiagram q → IsColimitDiagram (q ≫ g))
    {G : C ⟶ D'} (hG : IsCubeExcisive S G) :
    IsEquivalenceEdge (representedEdge (functionSpaceVertexEquiv C D' G)
      ((nerveLEEdge (le_top : stage 0 ≤ ⊤) ≫ X) ≫ (ihom C).map g)) := by
  rw [Category.assoc]
  refine isEquivalenceEdge_representedEdge_nerveLEEdge_top ?_ fun n ↦ ?_
  · have hc (c : C _⦋0⦌) : IsColimitDiagram (K := nerve (ULift.{u} ℕ))
        (((nerveWithTopIso (ULift.{u} ℕ)).hom ≫ X ≫ (ihom C).map g) ≫ evalAtVertex c D') := by
      refine (congrArg (IsColimitDiagram (K := nerve (ULift.{u} ℕ))) ?_).mpr
        (hg _ (h.isColimitDiagram c))
      refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      exact congrArg ((nerveWithTopIso (ULift.{u} ℕ)).hom ≫ ·) (by
        rw [Category.assoc, Category.assoc, ihom_map_comp_evalAtVertex])
    exact (isColimitDiagram_functorSimplicialSet_iff (K := nerve (ULift.{u} ℕ)) _ fun c ↦
      ⟨_, rfl, hc c⟩).2 hc
  · rw [← Category.assoc]
    exact (h.step n).isEquivalenceEdge_representedEdge_postcomp hJ hD g hG

end HigherAlgebra.Excision
