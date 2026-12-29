module

public import HASpec.Ch02.S01.S04.I001
import HigherAlgebra.Operad.OperadEnrichment

public section

open CategoryTheory HigherAlgebra.Operad HigherAlgebra.Operad.SmallOperad

universe u

namespace HABook

/-- Higher Algebra, Definition 2.1.4.1. The simplicial category of ∞-operads and its nerve. -/
theorem infinityCategoryOfOperads : HASpec.infinityCategoryOfOperads.{u} := by
  let _ : EnrichedCategory SSet.{u} SmallOperad.{u} := enrichment
  exact ⟨enrichment, fun P Q ↦ Iso.refl (mappingSpace P Q), identity_inclusion,
    composition_inclusion, kanComplex_mappingSpace, quasicategory_nerve⟩

end HABook
