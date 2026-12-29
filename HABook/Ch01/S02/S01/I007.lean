module

public import HASpec.Ch01.S02.S01.I007
import HigherAlgebra.Stable.TruncationFunctors
import HigherToposTheory.Chapter5.RightAdjointUniqueness
import HigherToposTheory.Chapter6.AlgebraicMorphismCategories

public section

open HigherToposTheory
open HigherAlgebra.Stable

universe u

namespace HABook

/-- Higher Algebra, Notation 1.2.1.7. The inclusion of `C≤n` has a left adjoint and the inclusion
of `C≥n` has a right adjoint, and both are unique up to homotopy. -/
theorem truncationFunctors : HASpec.truncationFunctors.{u} := by
  intro C _ P Q (hC : IsStable C) (h : IsTStructure P Q) n
  have (R : CategoryTheory.ObjectProperty C.HomotopyCategory) :
      (fullSubcategory C R : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  exact ⟨⟨IsTruncationPair.isReflectiveSubcategory hC (h.isTruncationPair_add_one hC n),
      fun _ _ h₁ h₂ ↦ h₁.areHomotopic_leftAdjoint_of_universe h₂⟩,
    IsTruncationPair.exists_isQuasicategoryLeftAdjoint_ι hC (h.isTruncationPair hC n),
    fun _ _ h₁ h₂ ↦ h₁.areHomotopic_rightAdjoint h₂⟩

end HABook
