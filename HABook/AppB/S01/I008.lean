module

public import HASpec.AppB.S01.I008
import HigherAlgebra.MarkedSimplicialSet.ProductPattern

public section

open HigherAlgebra

universe u v w

namespace HABook

/-- Higher Algebra, Definition B.1.8. The product of two categorical patterns is a categorical
pattern. -/
theorem categoricalPatternProduct : HASpec.categoricalPatternProduct.{u, v, w} := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ hp hq
  have h := IsCategoricalPattern.prod hp hq
  refine ⟨h.1, h.2.1, ?_⟩
  rintro (i | i)
  · exact h.2.2 (.inl i)
  · exact h.2.2 (.inr i)

end HABook
