module

public import HASpec.AppB.S02.I011
import HigherAlgebra.MarkedSimplicialSet.PatternEquivalences

universe u w

/-- Higher Algebra, Lemma B.2.11 (September 2017, p. 1489). For the
specified categorical pattern, the marking on every fibered object
consists precisely of the equivalences of its underlying quasicategory. -/
public theorem HABook.patternFiberedEquivalenceMarking :
    HASpec.patternFiberedEquivalenceMarking.{u, w} := by
  intro S _ MS T A K p _ hM hT X hX
  exact HigherAlgebra.HasCocartesianMarking.mem_iff_isEquivalenceEdge
    (MS := MS) (T := T) (X := X.obj) hX.1 hM hT
