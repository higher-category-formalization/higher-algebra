module

public import HASpec.Ch06.S01.S01.I016
import HigherAlgebra.Excision.StableCubes

public section

open HigherAlgebra.Excision

universe u

namespace HABook

/-- Higher Algebra, Corollary 6.1.1.16. In a stable quasicategory a cube is strongly coCartesian, or
Cartesian, exactly when the cube of the complements in the opposite quasicategory is. -/
theorem cubesInStableCategories : HASpec.cubesInStableCategories.{u} := by
  intro S _ IsComplement
  refine ⟨⟨complementMap S, complementMap_app, fun _ h ↦ eq_complementMap h⟩,
    fun C _ hC X δ hδ ↦ ?_⟩
  obtain rfl := eq_complementMap hδ
  exact ⟨(isStronglyCocartesianCube_complementaryCube_iff hC X).symm,
    (isCartesianCube_complementaryCube_iff hC X).symm⟩

end HABook
