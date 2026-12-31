module

public import HASpec.Ch01.S04.S02.I008
import HABook.Ch01.S04.S02.I001
import HigherAlgebra.FiniteSpaces.Colimits

open HigherAlgebra.FiniteSpaces HigherToposTheory

universe u

/-- HA Definition 1.4.2.8 (p. 142). Apply the full subcategory criterion
of 1.4.2.1 to pointed finite spaces, using their zero object to test reduction. -/
public theorem HABook.spectrumObjects : HASpec.spectrumObjects.{u} := by
  intro C _ _
  let S : SSet.{u+1} := pointedFiniteSpaces.{u}
  let : S.Quasicategory := pointedFiniteSpaces_quasicategory
  obtain ⟨t, _, ht⟩ := isPointed_pointedFiniteSpaces.{u}
  have hp := ((admitsFiniteColimits_iff_hasInitialObject_and_admitsPushouts S).mp
    admitsFiniteColimits_pointedFiniteSpaces).2
  have h := HABook.reducedExcisiveFunctors S C
  obtain ⟨hq, span⟩ := (h.2.2 hp t ht).2
  refine ⟨fun _ ↦ Iff.rfl, rfl, hq, fun K g ↦ (span K g).trans ?_⟩
  refine forall_congr' fun k ↦ ?_
  exact and_comm.trans (and_congr ((h.2.1 t ht).1 _).symm Iff.rfl)
