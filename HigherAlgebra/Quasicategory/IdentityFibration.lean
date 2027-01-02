module

public import HigherToposTheory.Chapter5.FactorizationSystems

/-!
# The identity is a coCartesian fibration
-/

public section

open CategoryTheory HomotopicalAlgebra SSet
open HigherToposTheory

universe u

namespace HigherAlgebra.Quasicategory

/-- The identity is a coCartesian fibration. -/
theorem isCocartesianFibration_id (Q : SSet.{u}) : IsCocartesianFibration (𝟙 Q) := by
  rw [isCocartesianFibration_iff_exists_isCocartesianEdge]
  exact ⟨(innerFibration_iff _).2 (MorphismProperty.rlp_of_isIso _ _), fun e x hx ↦
    ⟨e, by simpa using hx.symm, Category.comp_id e,
      (IsCocartesianFibration.left_eq_univ_of_isIso (p := 𝟙 Q)).ge (Set.mem_univ _)⟩⟩

end HigherAlgebra.Quasicategory
