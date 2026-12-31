module

public import HASpec.Ch04.S08.S01.I001
import HigherAlgebra.Quasicategory.ColimitPreservingSubcategory

public section

universe u

namespace HABook

/-- Higher Algebra, Definition 4.8.1.1. -/
theorem colimitPreservingSubcategory : HASpec.colimitPreservingSubcategory.{u} :=
  HigherAlgebra.Quasicategory.exists_iso_catInfinityColimit_colimitPreservingSubcategory

end HABook
