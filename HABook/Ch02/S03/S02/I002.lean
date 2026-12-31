module

public import HASpec.Ch02.S03.S02.I002
import HigherAlgebra.Operad.AlgebraCategory
import HigherAlgebra.Operad.NaturalPreoperad

public section

universe u

namespace HABook

/-- Higher Algebra, Definition 2.3.2.2. -/
theorem generalizedOperadMap : HASpec.generalizedOperadMap.{u} :=
  ⟨fun _ _ p _ e ↦
      Set.ext_iff.1 (HigherAlgebra.Operad.marked_naturalPreoperad p) e,
    fun _ _ _ _ p q _ _ ↦ ⟨fun _ ↦ HigherAlgebra.Operad.isOperadMap_iff_exists_mem,
      HigherAlgebra.Operad.isClosedUnderIsomorphisms_operadMapProperty,
      HigherAlgebra.Operad.quasicategory_algebraSubcomplex p q⟩,
    fun _ _ p _ ↦ HigherAlgebra.Operad.IsOperadMap.id p,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ HigherAlgebra.Operad.IsOperadMap.comp⟩

end HABook
