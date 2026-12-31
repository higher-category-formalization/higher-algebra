module

public import HASpec.Ch01.S02.S04.I019
import HigherAlgebra.Stable.TruncatedKanExtension

public section

universe u

namespace HABook

/-- Higher Algebra, Lemma 1.2.4.19. A functor from the opposite of the category of the ordinals
`[k]` with `-1 ≤ k ≤ n` to a stable quasicategory is a left Kan extension from the objects with
`0 ≤ k` exactly when it is a right Kan extension from the objects with `k ≤ n - 1`. -/
theorem truncatedKanExtension : HASpec.truncatedKanExtension.{u} :=
  fun _ _ hC _ ↦ HigherAlgebra.Stable.isPointwiseLeftKan_iff_isPointwiseRightKan_truncated hC

end HABook
