module

public import HASpec.Ch01.S04.S03.I001
import HABook.Ch01.S04.S02.I008
import HABook.Ch01.S04.S02.I018
import HigherToposTheory.Chapter6.LeftExactInfinityCategories
import HigherToposTheory.Chapter7.PointedGroupObjects
import HigherToposTheory.Chapter7.SheafLimits

open HigherToposTheory

universe u

/-- HA Definition 1.4.3.1. Apply Definition 1.4.2.8 to spaces and to pointed
spaces. Remark 1.4.2.18 identifies the two full subcategories via
postcomposition with the forgetful functor. -/
public theorem HABook.spectraCategory : HASpec.spectraCategory.{u} := by
  have h := admitsFiniteColimits_op_spaces.{u}
  have lim := (LeftExactInfinityCategories.admitsFiniteLimits_iff_exists_isLimitDiagram
    spaces.{u}).mp h
  have limPt := (LeftExactInfinityCategories.admitsFiniteLimits_iff_exists_isLimitDiagram
    (pointedObjects spaces.{u} : SSet.{u+1})).mp (admitsFiniteColimits_op_pointedObjects h)
  obtain ⟨q, span⟩ := (HABook.spectrumObjects spaces.{u} lim).2.2
  obtain ⟨qPt, spanPt⟩ :=
    (HABook.spectrumObjects (pointedObjects spaces.{u} : SSet.{u+1}) limPt).2.2
  exact ⟨q, qPt, span, spanPt, HABook.spectrumObjectsForgetPoint spaces.{u} lim⟩
