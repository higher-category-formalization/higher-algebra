module

public import HASpec.Ch02.S03.S02.I009
import HigherAlgebra.Operad.GeneralizedRightAdjoint.Adjunction

public section

open CategoryTheory HigherAlgebra.Operad.SmallGeneralizedOperad

universe u

namespace HABook

/-- Higher Algebra, Proposition 2.3.2.9. The functor sending an ∞-category `C` to the generalized
∞-operad `C × N(Fin∗)` is fully faithful and right adjoint to the functor sending a generalized
∞-operad to its fiber over `⟨0⟩`. -/
theorem generalizedOperadRightAdjoint : HASpec.generalizedOperadRightAdjoint.{u} :=
  ⟨exists_isGeneralizedOperad_snd, fun P ↦ (zeroFiber P).2,
    zeroFiberMap, eId_comp_zeroFiberMap, eComp_comp_zeroFiberMap,
    prodMap, eId_comp_prodMap, eComp_comp_prodMap,
    fun P Q ↦ (zeroFiberMap_comp_homInclusion P Q).trans (Category.assoc _ _ _),
    fun C D ↦ (congrArg (prodMap C D ≫ ·) (Category.assoc _ _ _).symm).trans
      (prodMap_comp_homInclusion C D),
    isFullyFaithful_prodFunctor_and_isQuasicategoryLeftAdjoint⟩

end HABook
