module

public import HASpec.Ch04.S04.S02.I010
import HABook.Ch03.S02.S03.I007
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.SiftedSimplexCategory
import HigherToposTheory.Chapter2.FibrationClasses
import HigherAlgebra.Monoidal.RelativeTensorFunctor

open CategoryTheory HigherAlgebra HigherToposTheory Limits Opposite SSet
open HigherAlgebra.Quasicategory (IsEdgeTransport quasicategory_strictFiber)
open HigherAlgebra.Monoidal.RelativeTensorFunctor
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HABook

set_option maxHeartbeats 800000 in
/-- Higher Algebra 4.4.2.10. Apply HA 3.2.3.7 to the separately colimit-preserving tensor
operations, then restrict the relative left Kan extensions to the two fibers. -/
public theorem relativeTensorFunctor : HASpec.relativeTensorFunctor.{u} := by
  intro Tens _ eObj eHom hid hcomp tensProjFin tensProjDelta tens tensToFin deltaOpU
    tensToDelta d1Edge tensSucc tensSuccToTens tensSuccToDelta1 tensSuccToFin delta1Vertex
    tensFiber tensFiberIncl isTensSuccInert isGenOperadMapToOperad tensOneVertex
    exhibitsRelativeTensor O C _ _ r q hr hq hqr hcompat f hf
  have : InnerFibration q := ((isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  have := quasicategory_strictFiber (p := q)
  have hs : IsSifted deltaOpU :=
    isSifted_nerve_of_equivalence_simplexCategory_op AsSmall.equiv
  refine exists_relativeTensorFunctor Tens eObj eHom hid hcomp O C r q hr hq hqr
    hcompat.1 ?_ f hf
  intro X Y e F H h
  refine siftedColimitPreservationOfOperadicTransports O C r q hr hq hqr deltaOpU hs
    ⟨hcompat.1, ?_⟩ X Y e F ⟨H, h.ι₀_comp, h.ι₁_comp, h.comp_eq, h.isCocartesianEdge⟩
  rintro N T' T U g a G hsum hfold ⟨P, L, hP, hL, hPL⟩ i x
  exact hcompat.2 N T' T U g a hsum hfold G ⟨P, L, hP, hL, hPL.exists_homotopy⟩ i x

end HABook
