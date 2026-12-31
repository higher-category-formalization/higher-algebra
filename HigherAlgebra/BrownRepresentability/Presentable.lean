module

public import HigherToposTheory.Chapter6.SlicePresentability
import HigherToposTheory.Chapter5.PresentableTruncationComparison

/-!
# Finite limits in presentable quasicategories

A presentable quasicategory `C : SSet.{max u v}` has finite limits, where `u` is the universe of the
small colimits and `v` is any universe. For simplicial sets in a universe above `u + 1` this is
`IsPresentableQuasicategory.admitsFiniteColimits_op_max`. In general we lift `C` to such a universe
and descend the finite limits along the lift.
-/

public section

open CategoryTheory Limits Opposite SSet HigherToposTheory
open scoped Simplicial

universe u v

namespace HigherAlgebra.BrownRepresentability

/-- A presentable quasicategory has finite limits. There is no condition on the universe of `C`. -/
theorem admitsFiniteColimits_op_of_isPresentableQuasicategory {C : SSet.{max u v}}
    [C.Quasicategory] (hC : IsPresentableQuasicategory.{u, max u v} C) :
    AdmitsFiniteColimits C.op := by
  let L := SSet.uliftFunctor.{max u v + 1, max u v}
  have : (L.obj C).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff C).2 inferInstance
  have h : IsPresentableQuasicategory.{u, max u v + 1} (L.obj C) :=
    (IsPresentableQuasicategory.ulift_iff.{u, v} C).2 hC
  -- The opposite of the lift is the lift of the opposite, so its finite colimits descend.
  have h'' : AdmitsFiniteColimits (L.obj C.op) :=
    IsPresentableQuasicategory.admitsFiniteColimits_op_max.{u, v + 1} (C := L.obj C) h
  intro K hK d
  have : (L.obj K).Finite := by
    rw [← LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff.{max u v + 1, 0},
      LeanFormalizations.Quasicategories.isKappaSmall_ulift_iff.{max u v, max u v + 1}]
    exact (LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff K).2 hK
  let ff := LeanFormalizations.Quasicategories.fullyFaithfulSSetULift.{max u v, max u v + 1}
  obtain ⟨c, hc, hcolim⟩ := h'' _ (L.map d)
  let c' : simplicialRightCone (IndAmbient.lift.{max u v, max u v + 1}.obj K) ⟶
    IndAmbient.lift.{max u v, max u v + 1}.obj C.op := c
  have h : IndAmbient.liftCone (IndAmbient.descendCone c') = c' :=
    IndAmbient.liftCone_descendCone c'
  refine ⟨IndAmbient.descendCone c', ff.map_injective ?_,
    (IndAmbient.isColimitDiagram_liftCone_iff _).1 (h.symm ▸ hcolim)⟩
  exact (IndAmbient.liftCone_diagram _).symm.trans
    ((congrArg (simplicialRightConeDiagram.app _ ≫ ·) h).trans hc)

end HigherAlgebra.BrownRepresentability
