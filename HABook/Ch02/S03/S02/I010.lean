module

public import HASpec.Ch02.S03.S02.I010
import HigherAlgebra.Operad.Generalized.Families

public section

universe u

namespace HABook

/-- Higher Algebra, Definition 2.3.2.10. -/
theorem familyOfInfinityOperads : HASpec.familyOfInfinityOperads.{u} :=
  fun C _ ↦ ⟨HigherAlgebra.Operad.isOperadFamily_id C, fun _ _ h ↦
    ⟨HigherAlgebra.Operad.IsOperadFamily.quasicategory h,
      HigherAlgebra.Operad.IsOperadFamily.isFamilyInertEdge_const h⟩⟩

end HABook
