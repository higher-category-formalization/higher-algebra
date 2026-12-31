module

public import HASpec.Ch05.S02.S01.I005
import HigherAlgebra.Fibrations.Pairing

public section

universe u

namespace HABook

/-- Higher Algebra, Definition 5.2.1.5. A pairing of ∞-categories is equivalently a right fibration
into a product of two ∞-categories, and its target is itself an ∞-category. -/
theorem pairingOfCategories : HASpec.pairingOfCategories.{u} := fun _ _ _ p ↦
  ⟨HigherAlgebra.Fibrations.pairing_iff_rightFibrations p, fun hp ↦ by
    have := hp.1
    have := hp.2.1
    exact HigherAlgebra.Fibrations.quasicategory_prod⟩

end HABook
