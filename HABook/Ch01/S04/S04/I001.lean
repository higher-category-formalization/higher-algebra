module

public import HASpec.Ch01.S04.S04.I001
import HigherAlgebra.Stable.CompactColimits
import HigherAlgebra.Stable.FiniteLimits

open HigherAlgebra.Stable

universe u

/-- Higher Algebra, Proposition 1.4.4.1 (p. 154). For a stable quasicategory,
small colimits reduce to small coproducts, exact functors preserve small colimits
iff they preserve small coproducts, and an object is compact iff every map from it
to a small coproduct factors in the homotopy category through a finite subcoproduct. -/
public theorem HABook.stableColimitsAndCompactness : HASpec.stableColimitsAndCompactness.{u} := by
  intro C _ hC
  have stC : IsStable C := isStable_iff_isStableQuasicategory.2 hC
  refine ⟨admitsSmallColimits_iff_admitsKappaSmallCoproducts stC, fun hColC => ⟨?_, ?_⟩⟩
  · intro D _ hD _ F hF
    have stD : IsStable D := isStable_iff_isStableQuasicategory.2 hD
    exact preservesSmallColimits_iff_preservesKappaSmallCoproducts stC stD hColC hF
  · intro X
    exact isCompactObject_iff_finite_subcoproduct_factorization stC hColC X
