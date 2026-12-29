module

public import HASpec.Ch01.S02.S01.I004
import HigherAlgebra.Stable.TStructure

public section

open HigherToposTheory
open HigherAlgebra.Stable

universe u

namespace HABook

/-- Higher Algebra, Definition 1.2.1.4. The t-structures on a stable quasicategory, given by
conditions on suspensions and fiber sequences, are the t-structures on its homotopy category. -/
theorem stableTStructure : HASpec.stableTStructure.{u} := by
  intro C _ P Q hC _ _ _ _ _ _ hS hT
  refine ⟨isTStructure_iff_exists_tStructure hC hS hT P Q, ?_⟩
  rintro t rfl rfl n x
  exact ⟨(mem_fullSubcategory_obj_zero _ x).trans
      (iff_of_eq (congrFun (shift_eq_map hC hS inferInstance n) _)),
    (mem_fullSubcategory_obj_zero _ x).trans
      (iff_of_eq (congrFun (shift_eq_map hC hS inferInstance n) _))⟩

end HABook
