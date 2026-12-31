module

public import HASpec.Ch06.S01.S01.I015
import HigherAlgebra.Excision.Cubes

public section

open HigherAlgebra.Excision

universe u

namespace HABook

/-- Higher Algebra, Proposition 6.1.1.15. A cube is strongly coCartesian exactly when its squares on
`T ∩ T'`, `T`, `T'` and `T ∪ T'` are pushout squares, and it is enough to know this for the sets
`T' = {s}` with `s` outside `T`. -/
theorem stronglyCocartesianCubes : HASpec.stronglyCocartesianCubes.{u} := by
  intro _ _ _ _ _ X
  exact isStronglyCocartesianCube_tfae X

end HABook
