module

public import HASpec.Ch06.S01.S01.I013
import HigherAlgebra.Excision.Cubes

public section

open HigherAlgebra.Excision

universe u

namespace HABook

/-- Higher Algebra, Proposition 6.1.1.13. The faces of a strongly coCartesian cube are strongly
coCartesian, and a cube is Cartesian if all its `T`-faces are Cartesian. -/
theorem facesOfCubes : HASpec.facesOfCubes.{u} := by
  intro S _ T C _ X Face
  have hT : Set.range (Subtype.val : T → S) = T := Subtype.range_coe
  exact ⟨fun h A hA ↦ IsStronglyCocartesianCube.face h Subtype.val_injective (hT.symm ▸ hA),
    fun h ↦ IsCartesianCube.of_faces Subtype.val_injective fun A hA ↦ h A (hT ▸ hA)⟩

end HABook
