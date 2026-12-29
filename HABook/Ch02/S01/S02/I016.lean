module

public import HASpec.Ch02.S01.S02.I016
import HigherAlgebra.Operad.CocartesianFibrationCriterion
import HigherAlgebra.Operad.TensorFunctor

public section

universe u

namespace HABook

/-- Higher Algebra, Remark 2.1.2.16. -/
theorem monoidalOperations : HASpec.monoidalOperations.{u} := by
  intro O _ r hr X _ p hp
  refine ⟨fun N T' T g hT ↦ ⟨fun F hF ↦ ?_, fun U f _ ↦ ?_⟩, ?_⟩
  · exact HigherAlgebra.Operad.IsInfinityOperad.categoricalEquivalences_lift hr hp.1 hp.2 hT
      fun i ↦ (hF i).imp fun _ ⟨h₀, h₁, h, hc⟩ ↦ ⟨h₀, h₁, h, hc⟩
  · obtain ⟨G, F, L, hF, hL, h⟩ :=
      HigherAlgebra.Operad.IsInfinityOperad.exists_isTensorFunctor hr hp.1 hp.2 hT f
    exact ⟨G, F, L, fun i ↦ (hF i).imp fun _ ⟨h₀, h₁, h, hc⟩ ↦ ⟨h₀, h₁, h, hc⟩,
      hL.imp fun _ ⟨h₀, h₁, h, hc⟩ ↦ ⟨h₀, h₁, h, hc⟩, h⟩
  · intro N T' S T U g h f f' k hS _ _ _ τ σ G G' ⟨F, L, hF, hL, e⟩ ⟨F', L', hF', hL', e'⟩
    exact HigherAlgebra.Operad.IsInfinityOperad.areHomotopic_of_isTensorFunctor hr hp.1 hp.2 hS
      (fun i ↦ (τ i).some) σ.some
      ⟨F, L, fun i ↦ (hF i).imp fun _ ⟨h₀, h₁, h, hc⟩ ↦ ⟨h₀, h₁, h, hc⟩,
        hL.imp fun _ ⟨h₀, h₁, h, hc⟩ ↦ ⟨h₀, h₁, h, hc⟩, e⟩
      ⟨F', L', fun i ↦ (hF' i).imp fun _ ⟨h₀, h₁, h, hc⟩ ↦ ⟨h₀, h₁, h, hc⟩,
        hL'.imp fun _ ⟨h₀, h₁, h, hc⟩ ↦ ⟨h₀, h₁, h, hc⟩, e'⟩

end HABook
