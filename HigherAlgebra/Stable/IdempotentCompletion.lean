module

public import HigherAlgebra.Stable.StableQuasicategory
public import HigherToposTheory.Chapter5.IdempotentCompletion
import HigherAlgebra.Stable.IndObjects
import HigherAlgebra.Stable.UniverseLift
import HigherToposTheory.Chapter1.HomotopyCategoryUniverseLift
import HigherToposTheory.Chapter5.SmallIdempotentCompletion
import HigherToposTheory.Chapter7.SmallProObjects

/-!
# The idempotent completion of a stable quasicategory

Every idempotent completion of a stable quasicategory `C` is stable. For a suitable regular cardinal
`κ` the Yoneda embedding of `C` into its `κ`-Ind-objects is an idempotent completion, and the
quasicategory of `κ`-Ind-objects is stable. Any two idempotent completions are equivalent. The
quasicategory of Ind-objects lives in the next universe, so the comparison is made there.
-/

public section

open CategoryTheory Opposite HigherToposTheory
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]

private instance (X : SSet.{u}) [X.Quasicategory] :
    (SSet.uliftFunctor.{u + 1, u}.obj X).Quasicategory :=
  (LeanFormalizations.Quasicategories.quasicategory_ulift_iff X).2 inferInstance

/-- The lift of an idempotent completion to the next universe is an idempotent completion. -/
private theorem isIdempotentCompletion_ulift {f : C ⟶ D} (hf : IsIdempotentCompletion f) :
    IsIdempotentCompletion (SSet.uliftFunctor.{u + 1, u}.map f) where
  isFullyFaithful := (isFullyFaithful_ulift_iff f).2 hf.isFullyFaithful
  isIdempotentComplete := (isIdempotentComplete_ulift_iff D).2 hf.isIdempotentComplete
  retractDense := by
    rintro ⟨y⟩
    obtain ⟨x, ⟨r⟩⟩ := hf.retractDense y
    exact ⟨ULift.up x, ⟨r.map (homotopyCategoryULiftUp.{u + 1} D)⟩⟩

/-- Every idempotent completion of a stable quasicategory is stable. -/
theorem IsStable.of_isIdempotentCompletion (hC : IsStable C) {f : C ⟶ D}
    (hf : IsIdempotentCompletion f) : IsStable D := by
  obtain ⟨κ, hκ, -, hj⟩ := exists_regular_isIdempotentCompletion_indYonedaEmbedding C 0
  obtain ⟨g, hg, -⟩ := (isIdempotentCompletion_ulift hf).exists_comparison hj
  exact isStable_ulift_iff.1 ((isStable_iff_of_categoricalEquivalences hg).2 (hC.indObjects hκ))

end HigherAlgebra.Stable
