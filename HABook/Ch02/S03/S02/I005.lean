module

public import HASpec.Ch02.S03.S02.I005
import HigherAlgebra.Operad.Generalized.ContractibleZero

public section

universe u

namespace HABook

/-- Higher Algebra, Proposition 2.3.2.5. -/
theorem operadIffGeneralizedContractibleZero :
    HASpec.operadIffGeneralizedContractibleZero.{u} := by
  intro O p
  constructor
  · rintro ⟨⟨hO, h⟩, h'⟩
    exact ⟨hO, HigherAlgebra.Operad.isInfinityOperad_iff_isGeneralizedOperad.2 ⟨h, h'⟩⟩
  · rintro ⟨hO, h⟩
    obtain ⟨h₁, h₂⟩ := HigherAlgebra.Operad.isInfinityOperad_iff_isGeneralizedOperad.1 h
    exact ⟨⟨hO, h₁⟩, h₂⟩

end HABook
