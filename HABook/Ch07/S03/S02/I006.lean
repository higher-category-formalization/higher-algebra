module

public import HASpec.Ch07.S03.S02.I006
import HigherAlgebra.Adjunction.RelativeLeftAdjoint

public section

open HigherAlgebra.Adjunction

universe u

namespace HABook

/-- Higher Algebra, Proposition 7.3.2.6. A functor `G : D ⟶ C` over `E` between locally
Cartesian categorical fibrations admits a left adjoint relative to `E` if and only if each
fiber functor `G_e : D_e ⟶ C_e` admits a left adjoint and `G` preserves locally Cartesian
morphisms. -/
theorem relativeLeftAdjointCriterion : HASpec.relativeLeftAdjointCriterion.{u} :=
  fun _ _ _ _ _ _ q p G hqLoc hqCat hpLoc hpCat hGq ↦
    exists_relativeLeftAdjoint_iff q p G hqLoc hqCat hpLoc hpCat hGq

end HABook
