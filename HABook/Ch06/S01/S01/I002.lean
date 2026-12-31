module

public import HASpec.Ch06.S01.S01.I002
import HigherAlgebra.Excision.Cubes
import HigherAlgebra.Limits.LimitComparison

public section

open CategoryTheory HigherToposTheory HigherAlgebra.Limits HigherAlgebra.Excision

universe u

namespace HABook

/-- Higher Algebra, Definition 6.1.1.2. The cone on the nonempty subsets of a finite set is the
whole cube, and strongly coCartesian cubes are the pointwise left Kan extensions from the subsets
with at most one element. -/
theorem cartesianCubes : HASpec.cartesianCubes.{u} := by
  intro S _ C _ cube incl IsCone IsCocone Small
  have hT (T : Set S) := existsUnique_rightCone (a := T)
    (R := fun T' : Set S ↦ T' ⊆ T ∧ T'.encard ≤ 1) fun _ h ↦ h.1
  refine ⟨functorSimplicialSet_quasicategory _ _,
    existsUnique_leftCone (fun T _ ↦ Set.empty_subset T), fun c h ↦ isIso_leftCone_empty h.1 h.2,
    fun X c _ p hp ↦ ⟨isLimitDiagram_iff_exists_comparison _ hp,
      fun l hl ↦ nonempty_comparison_and_isLimitDiagram_iff _ hp hl⟩,
    range_subsetInclusion _, hT, fun X ↦ ?_⟩
  refine (isPointwiseLeftKan_iff_isStronglyCocartesianCube X).trans (forall_congr' fun T ↦ ?_)
  refine ⟨fun ⟨c, hl, hr, h⟩ c' hc' ↦ (hT T).unique ⟨hl, hr⟩ hc' ▸ h, fun h ↦ ?_⟩
  obtain ⟨c, hc, -⟩ := hT T
  exact ⟨c, hc.1, hc.2, h c hc⟩

end HABook
