module

public import HASpec.Ch02.S04.S01.I004
import all HigherAlgebra.Operad.Cartesian.SubsetDiagramFibers

open HigherAlgebra HigherAlgebra.Operad

universe u

/-- Higher Algebra, Construction 2.4.1.4. The chosen-subset classifier has the
specified fibers. The Cartesian subcomplex is cut out by the product conditions
on these diagrams, also for the empty subset. -/
public theorem HABook.cartesianSubsetDiagramConstruction :
    HASpec.cartesianSubsetDiagramConstruction.{u} := by
  unfold HASpec.cartesianSubsetDiagramConstruction
  intro Γ π p P i base C _ E classify ev
  refine ⟨?_, FinitePointed.ChosenSubset.isPullback_nerveMap_fiberInclusion, ?_⟩
  · intro K L k l a F
    exact SubsetDiagrams.diagramEquiv_naturality a F
  · intro fiber inc diagram
    exact ⟨(isSubsetDiagramObject_classifier C).isIso_fiberDiagram, _, rfl⟩
