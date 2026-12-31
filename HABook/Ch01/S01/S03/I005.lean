module

public import HASpec.Ch01.S01.S03.I005
import HigherAlgebra.Stable.DirectSum

public section

open HigherAlgebra.Stable

universe u

namespace HABook

/-- Higher Algebra, Remark 1.1.3.5. A stable quasicategory has finite products and coproducts. The
identity matrix gives an equivalence from the coproduct of a finite family to its product. -/
theorem stableDirectSum : HASpec.stableDirectSum.{u} := by
  intro C _ hC
  refine ⟨fun A _ x => ⟨IsStable.exists_product hC x, IsStable.exists_coproduct hC x⟩,
    HigherAlgebra.Pointed.exists_isZeroEdge hC.1, ?_⟩
  intro A _ x q p M hq hp h₁ h₀
  obtain ⟨i, r, hi, hr, h⟩ := IsStable.exists_identityMatrix hC hq.1 hq.2 hp.1 hp.2 h₁ h₀
  simp only [HigherAlgebra.Quasicategories.HasComponents, hi, hr] at h
  exact h

end HABook
