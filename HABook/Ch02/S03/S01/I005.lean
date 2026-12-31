module

public import HASpec.Ch02.S03.S01.I005
import HigherAlgebra.Operad.FinalObjects

universe u

/-- Higher Algebra, Lemma 2.3.1.5, p. 244. -/
public theorem HABook.finalObjectsOfOperad : HASpec.finalObjectsOfOperad.{u} :=
  HigherAlgebra.Operad.finalObjectsOfOperad
