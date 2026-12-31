module

public import HigherAlgebra.Limits.ColimitFunctors

/-!
# Differentiable quasicategories

A quasicategory is differentiable if it has finite limits and sequential colimits and if the colimit
functor for sequences is left exact (`IsDifferentiable`). The last condition says that sequential
colimits commute with finite limits (`isDifferentiable_iff`).
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed HigherToposTheory HigherAlgebra.Limits
open HigherToposTheory.LeftExactInfinityCategories (AdmitsFiniteLimits)

universe u

namespace HigherAlgebra.Excision

variable (C : SSet.{u})

/-- A quasicategory is differentiable if it has finite limits and sequential colimits, and if every
colimit functor for sequences sends finite limit diagrams to limit diagrams. -/
@[expose] def IsDifferentiable : Prop :=
  AdmitsFiniteLimits C ∧ HasColimitsOfShape (nerve (ULift.{u} ℕ)) C ∧
    ∀ L : (ihom (nerve (ULift.{u} ℕ))).obj C ⟶ C, IsColimitFunctor L →
      PreservesFiniteLimitDiagrams L

/-- A quasicategory is differentiable exactly when it has finite limits and sequential colimits and
these commute with each other. -/
theorem isDifferentiable_iff [C.Quasicategory] : IsDifferentiable C ↔
    AdmitsFiniteLimits C ∧ HasColimitsOfShape (nerve (ULift.{u} ℕ)) C ∧
      ColimitsCommuteWithFiniteLimits (nerve (ULift.{u} ℕ)) C := by
  refine and_congr_right fun ha ↦ and_congr_right fun hb ↦ ⟨fun h ↦ ?_, fun h L hL ↦ ?_⟩
  · obtain ⟨L, hL⟩ := hb.exists_isColimitFunctor
    exact (hL.preservesFiniteLimitDiagrams_iff_commute ha).1 (h L hL)
  · exact (hL.preservesFiniteLimitDiagrams_iff_commute ha).2 h

end HigherAlgebra.Excision
