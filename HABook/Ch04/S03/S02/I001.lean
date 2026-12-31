module

public import HASpec.Ch04.S03.S02.I001
import HigherAlgebra.Operad.NerveCriterion
import HigherAlgebra.Quasicategory.NerveCommaObject

public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory (nerveEdge IsCocartesianEdge)
open scoped Simplicial

universe u

namespace HABook

open HASpec.Bimodules

private theorem pairingSlices :
    (lift (𝟙 LM.{u}) (SSet.const (nerveEquiv.symm objRM_m.{u})) ≫ prMap = lmIncl) ∧
    (lift (SSet.const (nerveEquiv.symm objLM_m.{u})) (𝟙 RM.{u}) ≫ prMap = rmIncl) :=
  ⟨prMap_slice_RM, prMap_slice_LM⟩

end HABook
