module

public import HASpec.AppB.S00.I027
import HigherAlgebra.MarkedSimplicialSet.CategoricalPattern

public section

universe u w

namespace HABook

/-- Higher Algebra, Remark B.0.27. The induced pattern is a categorical pattern for every marked
simplicial set over `S`. The description of the marked edges uses that the object is fibered. -/
theorem inducedCategoricalPattern : HASpec.inducedCategoricalPattern.{u, w} := by
  unfold HASpec.inducedCategoricalPattern
  intro _ _ _ _ _ _ _ S MS T A K p hp X _ hX
  exact ⟨(HigherAlgebra.HasCocartesianMarking.marked_eq hX.1).trans
    (Set.ext fun _ ↦ and_comm), HigherAlgebra.IsCategoricalPattern.induced hp X⟩

end HABook
