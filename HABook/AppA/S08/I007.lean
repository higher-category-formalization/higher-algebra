module

public import HASpec.AppA.S08.I007
import HigherAlgebra.Quasicategory.CorrespondenceSections
import HigherAlgebra.Recollements.CorrespondenceSections
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian

public section

open HigherToposTheory HigherAlgebra.Quasicategory HigherAlgebra.Recollements

universe u

namespace HABook

/-- Higher Algebra, Proposition A.8.7, compared with the recollement of the sections of a left exact
Cartesian fibration over the interval. -/
theorem recollementOfCorrespondence : HASpec.recollementOfCorrespondence.{u} := by
  intro M _ p ⟨⟨hA, hD⟩, hp, g, ⟨G, hG, hG₀, hG₁, hGc⟩, hg⟩
  have := hp.1
  exact ⟨PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration p _,
    isRecollement_correspondenceSections hp hA hD ⟨⟨G, hG, hG₀, hG₁⟩, hGc⟩ hg (fun _ => Iff.rfl)
      fun _ => iff_of_eq (congrArg (IsCartesianEdge p) (sectionOfVertex_eq p _).symm)⟩

end HABook
