module

public import HASpec.Ch07.S03.S02.I002
import HABook.Ch07.S03.S02.I001
import HigherAlgebra.Quasicategory.CocartesianHomotopies
import HigherToposTheory.Chapter5.FactorizationHelpers

public section

open CategoryTheory SSet HigherToposTheory
open CartesianMonoidalCategory (fst)
open HigherAlgebra.Quasicategory (app_homEdge_edge_of_comp_eq)
open scoped Simplicial

universe u

namespace HABook

/-- Higher Algebra, Definition 7.3.2.2. A relative left adjoint exists exactly when
some adjunction unit projects componentwise to equivalences in the base. -/
theorem admitsRelativeLeftAdjointIff : HASpec.RelativeLeftAdjointCriterion.{u} := by
  intro C D E _ _ _ q p G hq hp over
  constructor
  · rintro ⟨F, η, hη, hqη, hF⟩
    refine ⟨F, η, hη, fun c ↦ ?_⟩
    have hv : η.h ≫ q = fst C Δ[1] ≫ (F ≫ G) ≫ q := by
      rw [Category.assoc F, over, hF, hqη]
    have he : η.component c = SliceClassification.homEdge η c := by
      apply Edge.ext
      apply SSet.yonedaEquiv.symm.injective
      exact (η.component_yoneda c).trans (SliceClassification.homEdge_yoneda η c).symm
    rw [he]
    exact isIso_homMk_of_edge_eq (Edge.id _) _ (app_homEdge_edge_of_comp_eq η hv c).symm
      (by rw [HomotopyCategory.homMk_id]; infer_instance)
  · exact (relativeAdjointEquivalence C D E q p G hq hp over).mp

end HABook
