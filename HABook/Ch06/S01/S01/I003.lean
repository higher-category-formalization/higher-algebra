module

public import HASpec.Ch06.S01.S01.I003
import HigherAlgebra.Excision.NExcisive

public section

open HigherAlgebra.Excision

universe u

namespace HABook

/-- Higher Algebra, Definition 6.1.1.3. The `n`-excisive functors form a full subcategory. The
`0`-excisive functors send all edges to equivalences, and the `1`-excisive functors are the excisive
functors. -/
theorem nExcisiveFunctors : HASpec.nExcisiveFunctors.{u} := by
  intro C D _ _ _ _ Exc
  exact ⟨fun n ↦ ⟨quasicategory_nExcisiveFunctors n,
      fun _ g ↦ existsUnique_comp_nExcisiveFunctors_ι_iff n g⟩,
    fun _ ↦ isNExcisive_zero_iff, fun _ ↦ isNExcisive_one_iff, nExcisiveFunctors_one C D⟩

end HABook
