module

public import HASpec.AppA.S08.I001
import HigherAlgebra.Recollements.Basic

public section

open HigherAlgebra.Recollements

universe u

namespace HABook

/-- Higher Algebra, Definition A.8.1 (p. 1444). Reflective full subcategories closed under
equivalences inherit limits from the ambient quasicategory; the recollement axioms are independent
of the choice of left adjoints and translate directly to complementary localization endofunctors;
and preserving finite limit diagrams agrees with left exactness out of a quasicategory with finite
limits. -/
theorem recollement : HASpec.recollement.{u} := by
  intro C _ hC
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P hP ⟨L, hL⟩
    exact ⟨fun K c hc hr ↦ range_le_fullSubcategory_of_isLimitDiagram_of_reflective hL c hc hr,
      admitsFiniteLimits_fullSubcategory_of_reflective hC hL⟩
  · intro L₀ L₁ hL₀ hL₁
    exact isRecollement_essentialImage_iff hC hL₀ hL₁
  · intro P₀ P₁ hRec L₀ L₁ hL₀ hL₁
    exact IsRecollement.witness hRec hL₀ hL₁
  · intro D _ F
    exact preservesFiniteLimitDiagrams_iff_isLeftExact hC F

end HABook
