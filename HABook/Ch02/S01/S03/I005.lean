module

public import HASpec.Ch02.S01.S03.I005
import HigherAlgebra.Operad.TrivialOperadAlgebras

public section

universe u

namespace HABook

open CategoryTheory HigherAlgebra.Operad
open HigherAlgebra.FinitePointed (inert)

/-- Higher Algebra, Example 2.1.3.5. -/
theorem trivialOperadAlgebras : HASpec.trivialOperadAlgebras.{u} :=
  ⟨inferInstanceAs inert.{u}.IsMultiplicative,
    fun _ _ _ _ _ _ h hr hp ↦ ⟨isPullback_fullSubcategory_overOne hr,
      fun _ hA ↦ isOperadMap_iff_isPointwiseRelativeRightKanExtension h hr hp.1 hp.2 hA,
      exists_trivialKanFibrations_restriction_sections h hr hp.1 hp.2⟩,
    fun _ _ _ hp ↦ IsInfinityOperad.exists_trivialKanFibrations_trivialAlgebras_fiber hp.2⟩

end HABook
