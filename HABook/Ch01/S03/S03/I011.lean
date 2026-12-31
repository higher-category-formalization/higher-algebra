module

public import HASpec.Ch01.S03.S03.I011
import HigherAlgebra.Stable.LeftCompleteRealizations
import HigherAlgebra.Stable.RightTExactRestriction

public section

universe u

namespace HABook

open HigherAlgebra.Stable

/-- Higher Algebra, Lemma 1.3.3.11. For a right bounded t-structure, restriction to `C≥0` is an
equivalence from right t-exact functors to right exact functors. For left complete t-structures,
the right exact functors are those that preserve finite coproducts and geometric realizations. -/
theorem rightTExactConnectiveRestriction : HASpec.rightTExactConnectiveRestriction.{u} :=
  fun _ _ _ _ _ _ _ _ hC hD h h' ↦
    ⟨IsTStructure.exists_categoricalEquivalences_rightTExactFunctors hC hD h h', fun hQ hQ' ↦
      ⟨IsTStructure.hasColimitsOfShape_simplicialObjectShape_left hC h hQ,
        IsTStructure.hasColimitsOfShape_simplicialObjectShape_left hD h' hQ',
        IsTStructure.isRightExact_iff_of_isLeftComplete hC hD h h' hQ hQ'⟩⟩

end HABook
