module

public import HASpec.Ch02.S04.S03.I010
import HigherAlgebra.Operad.CocartesianCommutativeAlgebras

public section

universe u

namespace HABook

open HigherAlgebra.Operad.CoproductDiagrams

/-- Higher Algebra, Corollary 2.4.3.10. -/
theorem cocartesianCommutativeAlgebras : HASpec.cocartesianCommutativeAlgebras.{u} :=
  fun _ _ _ _ e he ↦
    exists_isCategoricalEquivalence_commutativeAlgebras e he (Equiv.apply_symm_apply _ _)

end HABook
