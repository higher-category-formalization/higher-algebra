module

public import HASpec.Ch02.S01.S02.I018
import HigherAlgebra.Operad.Examples
import HigherAlgebra.Operad.SymmetricMonoidal

public section

open CategoryTheory HigherAlgebra HigherToposTheory SSet

universe u

namespace HABook

/-- Higher Algebra, Example 2.1.2.18. The operadic definition of a symmetric
monoidal ∞-category agrees with the product condition for every choice of transports. -/
theorem symmetricMonoidalCategory : HASpec.symmetricMonoidalCategory.{u} := by
  refine ⟨Operad.isInfinityOperad_id, fun X _ p => ?_⟩
  change IsCocartesianFibration p ∧ Operad.IsInfinityOperad (p ≫ 𝟙 _) ↔ _
  rw [Category.comp_id]
  exact and_congr_right fun hp => Operad.isInfinityOperad_iff_forall_categoricalEquivalences hp

end HABook
