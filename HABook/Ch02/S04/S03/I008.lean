module

public import HASpec.Ch02.S04.S03.I008
import HigherAlgebra.Operad.CocartesianOperadAlgebras
import HigherAlgebra.Operad.CoproductDiagramInitial

public section

universe u

namespace HABook

open HigherAlgebra.Operad.CoproductDiagrams

/-- Higher Algebra, Proposition 2.4.3.8. -/
theorem cocartesianOperadAlgebras : HASpec.cocartesianOperadAlgebras.{u} :=
  fun _ _ _ _ _ _ ⟨hp, _, _, _, _, ⟨e, he⟩, _, hF, h⟩
      ⟨hq, _, _, _, _, ⟨e', he'⟩, _, hF', h'⟩ ↦
    exists_isCategoricalEquivalence_restriction hp
      (fun _ hx ↦ isInitial_of_classify e he hF.1 h hx) hq e' he' hF'.1 h'

end HABook
