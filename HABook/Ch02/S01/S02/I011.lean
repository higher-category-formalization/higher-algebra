module

public import HASpec.Ch02.S01.S02.I011
import HigherAlgebra.Operad.InertLimit

public section

universe u

namespace HABook

/-- Higher Algebra, Remark 2.1.2.11. -/
theorem operadFibrationInertLimit : HASpec.operadFibrationInertLimit.{u} := by
  intro X Y _ _ r s hr hs p hp N m K g x f hx hf ⟨α, hα, hα'⟩
  refine ⟨HigherAlgebra.Quasicategory.existsUnique_discreteCone x f fun i ↦ (hf i).1,
    fun c hc ↦ ?_⟩
  exact HigherAlgebra.Operad.IsOperadFibration.isRelativeLimitDiagram_of_isInertEdge (g := g) hp
    hr.1 hr.2.1 hs.1 hs.2.1 (.ofBijective α hα') (fun s ↦ hα s.1 s.2) hx hc.1
    (fun i ↦ (hc.2 i).symm ▸ (hf i).2.2) fun i ↦ (hc.2 i).symm ▸ (hf i).2.1

end HABook
