module

public import HASpec.Ch07.S02.S04.I013
import HigherAlgebra.Module.LeftCoherent

universe u

/-- Higher Algebra, Definition 7.2.4.13 (p. 1266). Finite generation of a left ideal
is equivalent to finiteness of its induced submodule of the left regular module. -/
public theorem HABook.leftCoherentRingDefinition : HASpec.leftCoherentRingDefinition.{u} :=
  fun _ _ => HigherAlgebra.LeftCoherent.regularModule_iff
