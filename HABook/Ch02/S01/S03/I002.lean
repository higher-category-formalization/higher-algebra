module

public import HASpec.Ch02.S01.S03.I002
import HigherAlgebra.Operad.Examples
import HigherAlgebra.Operad.RelativeAlgebrasExample

public section

open CategoryTheory HigherAlgebra.Operad
open HigherAlgebra.FinitePointed (Marked)

universe u

namespace HABook

/-- Higher Algebra, Remark 2.1.3.2. -/
theorem algebrasOverCommutative : HASpec.algebrasOverCommutative.{u} := by
  refine ⟨fun P X _ _ s q _ _ α hα ↦ ?_, _, _, _, inferInstance, inferInstance, inferInstance,
    nerveMap.{u, u} Marked.forget, 𝟙 _, 𝟙 _, isInfinityOperad_nerveMap_forget,
    isInfinityOperad_nerveMap_forget, isInfinityOperad_nerveMap_forget, IsOperadMap.id _,
    ⟨IsOperadMap.id _, fun _ _ _ ↦ inferInstance⟩, not_exists_categoricalEquivalence_marked⟩
  obtain rfl : α = s := (Category.comp_id α).symm.trans hα.1
  exact ⟨SSet.Subcomplex.eqToIso (relativeAlgebraSubcomplex_id α q), rfl⟩

end HABook
