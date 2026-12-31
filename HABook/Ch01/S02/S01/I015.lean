module

public import HASpec.Ch01.S02.S01.I015
import HigherAlgebra.Stable.ExtensionClosure

public section

open CategoryTheory CategoryTheory.Pretriangulated HigherToposTheory

universe u

namespace HABook

/-- Higher Algebra, Definition 1.2.1.15. Under the comparison with fiber sequences,
the middle-object test describes extension closure. For a replete subcategory
this agrees with Mathlib's closure under extensions up to isomorphism. -/
theorem closedUnderExtensions : HASpec.closedUnderExtensions.{u} := by
  intro C _ P _ _ _ _ _ _ compat
  have test := HigherAlgebra.Stable.closedUnderExtensions_iff_distinguished P compat
  simp only [mem_fullSubcategory_obj_zero]
  refine ⟨test, fun hP => test.trans ?_⟩
  exact ⟨ObjectProperty.IsTriangulatedClosed₂.mk', fun _ => P.ext_of_isTriangulatedClosed₂⟩

end HABook
