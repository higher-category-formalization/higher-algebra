module

public import HASpec.Ch01.S04.S04.I003
import HigherAlgebra.Stable.CompactObjectCriterion
import HigherAlgebra.Stable.FiniteLimits
import HigherAlgebra.Triangulated.CompactGeneration

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated HigherToposTheory
open HigherAlgebra.Stable HigherAlgebra.Triangulated
open LeanFormalizations.Quasicategories (IsStableQuasicategory)

universe u

/-- Higher Algebra, Remark 1.4.4.3 (p. 156). A stable ∞-category is compactly generated
exactly when its homotopy category is locally small, has small coproducts, and has a
small family of compact objects jointly detecting zero objects; for a triangulated
category this is equivalent to the shift-vanishing formulation. -/
public theorem HABook.triangulatedCompactGeneration : HASpec.triangulatedCompactGeneration.{u} := by
  refine ⟨fun C _ hStab ↦ ?_, fun D _ _ _ _ _ _ _ ↦ ?_⟩
  · exact (IsStable.of_isStableQuasicategory hStab).isCompactlyGeneratedQuasicategory_iff_homotopyCategory
  · exact preadditive_shift_compactGeneration_iff D
