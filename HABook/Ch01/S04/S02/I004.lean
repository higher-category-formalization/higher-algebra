module

public import HASpec.Ch01.S04.S02.I004
import HigherAlgebra.Excision.Reflective
import HigherToposTheory.Chapter5.PresentableFunctorQuasicategories

open CategoryTheory MonoidalClosed SSet HigherToposTheory
open HigherToposTheory.LiteralPresentableSections
open HigherToposTheory.PresentableSectionLocalization (IsStronglyReflectiveSubcategory)
open HigherAlgebra.Excision

universe u

/-- Higher Algebra, Remark 1.4.2.4 (p. 141). The cone tests give strong
reflectivity in the presentable functor category. Convert it to accessible
localization and retain presentability of each full subcategory. -/
public theorem HABook.excisionAccessibleLocalizations :
    HASpec.excisionAccessibleLocalizations.{u} := by
  intro C D _ _ _ _ _ hd FunCD Localized
  let : FunCD.Quasicategory := functorSimplicialSet_quasicategory C D
  have localize (P : ObjectProperty FunCD.HomotopyCategory)
      (h : IsStronglyReflectiveSubcategory.{u, u + 1} P) :
      Localized (fullSubcategory FunCD P) :=
    ⟨⟨P, rfl, (isAccessibleLocalization_iff_isStronglyReflectiveSubcategory
      hd.functorQuasicategory P).mpr h⟩, h.2.2⟩
  refine ⟨localize _ (isStronglyReflective_reduced (C := C) hd),
    localize _ (isStronglyReflective_excisive (C := C) hd), ?_⟩
  -- At each simplex, requiring both conditions at every vertex gives
  -- the intersection of the two subcomplexes.
  have both := localize _ (isStronglyReflective_reducedExcisive (C := C) hd)
  convert both using 1
  ext n x
  exact forall_and.symm
