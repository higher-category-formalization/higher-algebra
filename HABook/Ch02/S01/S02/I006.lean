module

public import HASpec.Ch02.S01.S02.I006
import HigherAlgebra.Operad.InertLimit

public section

universe u

namespace HABook

/-- Higher Algebra, Remark 2.1.2.6. -/
theorem inertDecompositionLimit : HASpec.inertDecompositionLimit.{u} := by
  intro X _ p hp N m K g x f hx hf ⟨α, hα, hα'⟩
  refine ⟨HigherAlgebra.Quasicategory.existsUnique_discreteCone x f fun i ↦ (hf i).1,
    fun c hc ↦ ?_⟩
  exact HigherAlgebra.Operad.isRelativeLimitDiagram_of_isInertEdge (g := g) hp.1 hp.2.1
    (.ofBijective α hα') (fun s ↦ hα s.1 s.2) hx hc.1 (fun i ↦ (hc.2 i).symm ▸ (hf i).2.2)
    fun i ↦ (hc.2 i).symm ▸ (hf i).2.1

end HABook
