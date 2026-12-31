module

public import HASpec.Ch02.S03.S01.I001
import HigherAlgebra.Operad.Unitality

universe u

/-- Higher Algebra, Definition 2.3.1.1, p. 244. -/
public theorem HABook.unitalInfinityOperad : HASpec.unitalInfinityOperad.{u} :=
  HigherAlgebra.Operad.unitalInfinityOperad
