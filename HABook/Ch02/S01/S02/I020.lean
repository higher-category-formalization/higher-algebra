module

public import HASpec.Ch02.S01.S02.I020
import HigherAlgebra.Operad.HomotopyTensorProduct
import HigherAlgebra.Operad.SymmetricMonoidal

public section

open CategoryTheory

universe u

namespace HABook

/-- Higher Algebra, Remark 2.1.2.20. -/
theorem symmetricMonoidalOperations : HASpec.symmetricMonoidalOperations.{u} := by
  intro X _ p fiber transport induced starForAll h C choice
  have hp : HigherAlgebra.Operad.IsInfinityOperad p :=
    (HigherAlgebra.Operad.isInfinityOperad_iff_forall_categoricalEquivalences h.1).2 h.2
  have hc {N : HigherAlgebra.FinitePointed.{u}} {A : SSet.{u}} {x K H}
      (c : choice N (A := A) x K H) : HigherAlgebra.Operad.IsTensorChoice p N x K H :=
    ⟨fun i ↦ ⟨(c.1 i).1.1, (c.1 i).1.2⟩, fun i ↦ (c.1 i).2.1, fun i ↦ (c.1 i).2.2,
      ⟨c.2.1, c.2.2⟩⟩
  refine ⟨fun N A B j _ x K H c ↦ ?_, fun e T K₀ H₀ K H c₀ he c hT ↦ ?_⟩
  · obtain ⟨K', H', c', hK, hH⟩ := (hc c).exists_extension h.1 hp j x
    exact ⟨K', H', ⟨fun i ↦ ⟨⟨(c'.isCocartesianFamily_ρ i).1, (c'.isCocartesianFamily_ρ i).2⟩,
      c'.ι₀_comp i, c'.ι₁_comp i⟩, c'.isCocartesianFamily.1, c'.isCocartesianFamily.2⟩, hK, hH⟩
  · exact HigherAlgebra.Operad.exists_symmetricCategory_homotopyCategory h.1 hp (hc c₀) he (hc c) hT

end HABook
