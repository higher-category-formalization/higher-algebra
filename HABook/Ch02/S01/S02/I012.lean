module

public import HASpec.Ch02.S01.S02.I012
import HigherAlgebra.Operad.CocartesianFibrationCriterion

public section

open HigherAlgebra.FinitePointed (isInert_ρ)

universe u

namespace HABook

/-- Higher Algebra, Proposition 2.1.2.12. -/
theorem operadCocartesianCriterion : HASpec.operadCocartesianCriterion.{u} := by
  intro O _ r hr X _ p hp
  have key := HigherAlgebra.Operad.isInfinityOperad_comp_tfae hr hp
  refine ⟨(key.out 1 2).trans ⟨fun h N T hT T' g hg F hF ↦ ?_, fun h N T T' g hT F hF ↦ ?_⟩,
    (key.out 1 3).trans ⟨fun h N T hT ↦ ?_, fun h N T hT ↦ ?_⟩⟩
  · exact h N T T' g ⟨hT, fun i ↦ ⟨(hg i).1, (hg i).2.2⟩⟩ F fun i ↦
      (hF i).imp fun _ ⟨h₀, h₁, h, hc⟩ ↦ ⟨h₀, h₁, h, hc⟩
  · exact h N T hT.1 T' g (fun i ↦ ⟨(hT.2 i).1, isInert_ρ N i, (hT.2 i).2⟩) F fun i ↦
      (hF i).imp fun _ ⟨h₀, h₁, h, hc⟩ ↦ ⟨h₀, h₁, h, hc⟩
  · obtain ⟨T', g, F, hg, hF, hF'⟩ := h N T hT
    exact ⟨T', g, F, fun i ↦ ⟨(hg.2 i).1, isInert_ρ N i, (hg.2 i).2⟩,
      fun i ↦ (hF i).imp fun _ ⟨h₀, h₁, h, hc⟩ ↦ ⟨h₀, h₁, h, hc⟩, hF'⟩
  · obtain ⟨T', g, F, hg, hF, hF'⟩ := h N T hT
    exact ⟨T', g, F, ⟨hT, fun i ↦ ⟨(hg i).1, (hg i).2.2⟩⟩,
      fun i ↦ (hF i).imp fun _ ⟨h₀, h₁, h, hc⟩ ↦ ⟨h₀, h₁, h, hc⟩, hF'⟩

end HABook
