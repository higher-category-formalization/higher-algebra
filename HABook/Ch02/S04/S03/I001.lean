module

public import HASpec.Ch02.S04.S03.I001
import HigherAlgebra.Operad.CoproductDiagrams

open HigherAlgebra.Operad.CoproductDiagrams

universe u

/-- Higher Algebra, Construction 2.4.3.1. The family of coproduct diagrams
classifies diagrams on the pullback of the chosen-input projection, naturally
in both the parameter and the simplicial set of values. -/
public theorem HABook.coproductDiagramConstruction : HASpec.coproductDiagramConstruction.{u} := by
  unfold HASpec.coproductDiagramConstruction
  refine ⟨family, @map, fun C K ↦ classify K.hom C, ?_, ?_⟩
  · intro C K L i F
    exact classify_precomp (k := K.hom) (l := L.hom) i F
  · intro C D K F q
    exact classify_postcomp (k := K.hom) F q
