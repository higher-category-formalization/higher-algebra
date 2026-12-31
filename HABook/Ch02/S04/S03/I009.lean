module

public import HASpec.Ch02.S04.S03.I009
import HigherAlgebra.Operad.CocartesianOperadAlgebras

public section

universe u

namespace HABook

open HigherAlgebra.Operad.CoproductDiagrams

/-- Higher Algebra, Proposition 2.4.3.9. -/
theorem unitalToCocartesianAlgebras : HASpec.unitalToCocartesianAlgebras.{u} :=
  fun _ _ _ _ _ _ ⟨hr, h₀⟩ ⟨hq, _, _, _, _, ⟨e, he⟩, _, hF, h⟩ ↦
    exists_isCategoricalEquivalence_restriction hr h₀ hq e he hF.1 h

end HABook
