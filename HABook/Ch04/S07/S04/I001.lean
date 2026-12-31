module

public import HASpec.Ch04.S07.S04.I001
import LeanFormalizations.Quasicategories.CartesianFibrationAmbientChange

public section

open CategoryTheory Limits SSet
open HigherToposTheory
open LeanFormalizations.Quasicategories (cartesianFibrations_iff_op_cocartesianFibrations)

universe u

namespace HABook

/-- Higher Algebra, Definition 4.7.4.1. BiCartesian fibrations are self-dual, include all
isomorphisms, and are stable under composition and pullback. -/
theorem biCartesianFibration : HASpec.biCartesianFibration.{u} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X S q
    have hDual : IsCartesianFibration q ↔ IsCocartesianFibration (opFunctor.map q) :=
      (isCartesianFibration_iff_shared q).trans
        ((cartesianFibrations_iff_op_cocartesianFibrations q).trans
          (isCocartesianFibration_iff_shared (opFunctor.map q)).symm)
    change IsCartesianFibration q ∧ IsCocartesianFibration q ↔
      IsCocartesianFibration q ∧ IsCocartesianFibration (opFunctor.map q)
    exact and_comm.trans (Iff.rfl.and hDual)
  · intro X S q _
    exact ⟨isCartesianFibration_of_isIso q, isCartesianFibration_of_isIso (opFunctor.map q)⟩
  · intro X Y S f g hf hg
    refine ⟨isCartesianFibration_comp hf.1 hg.1, ?_⟩
    change IsCartesianFibration (opFunctor.map (f ≫ g))
    rw [opFunctor.map_comp]
    exact isCartesianFibration_comp hf.2 hg.2
  · intro X' X S' S f p' p g hpb hp
    exact ⟨isCartesianFibration_of_isPullback hpb hp.1, isCocartesianFibration_of_isPullback hpb hp.2⟩

end HABook
