module

public import HASpec.Ch02.S04.S03.I003
import HigherAlgebra.Operad.CoproductDiagramOperad

public section

universe u

namespace HABook

open HigherAlgebra.Operad.CoproductDiagrams

/-- Higher Algebra, Proposition 2.4.3.3. -/
theorem coproductOperadIsOperad : HASpec.coproductOperadIsOperad.{u} :=
  fun C _ ↦ ⟨⟨_, (family C).hom, fun K ↦ classify K.hom C,
      fun {K L} α g ↦ classify_precomp (k := K.hom) (l := L.hom) α g⟩,
    fun _ _ ⟨e, he⟩ ↦ exists_isInfinityOperad_of_classify e he⟩

end HABook
