module

public import HASpec.Ch02.S04.S04.I006
import HigherAlgebra.Fibrations.InnerHornPreimages
import HigherToposTheory.Chapter2.InnerFibrationsJoyal

public section

open SSet HigherAlgebra.Fibrations HigherToposTheory

universe u

namespace HABook

/-- Higher Algebra, Lemma 2.4.4.6. The coCartesian edges from i − 1 to i give a deformation into the
simplices that have no vertex over i − 1. -/
theorem innerHornPreimageEquivalence : HASpec.innerHornPreimageEquivalence.{u} := by
  intro n i hi hin C _ p over h
  have : InnerFibration p :=
    (innerFibration_iff_quasicategory_of_iso_nerve.{u, u} (stdSimplex.isoNerve n) p).2 inferInstance
  refine categoricalEquivalences_pullback_fst_horn p i ⟨i.val - 1, by omega⟩ (by
    dsimp only; omega) hin fun x hx ↦ h x ?_
  exact congrArg Fin.val hx

end HABook
