module

public import HigherToposTheory.Chapter4.InfinityColimitComparison
import HigherToposTheory.Chapter2.HFinalInvariance
import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import HigherToposTheory.Chapter2.RightFibrationEquivalences
import HigherToposTheory.Chapter2.OvercategoryRightFibration
import HigherToposTheory.Chapter2.UndercategoryLeftFibration
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# Comparison maps for cones and cocones

Work over a fixed diagram. A map to a limiting cone is unique in the homotopy
category of cones, so it gives a well-defined comparison on the cone points.
The projection is a right fibration and reflects equivalences. Consequently
the comparison detects whether the original cone is limiting. The dual
statements use the left fibration of cocones.
-/

public section

open CategoryTheory Opposite SSet HigherToposTheory
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open scoped Simplicial

universe u

namespace HigherAlgebra.Limits

variable {K C : SSet.{u}} {p : K ⟶ C}

section Cones

variable {l l' : (simplicialOvercategory p) _⦋0⦌}

/-- A cone admits a comparison edge to any chosen limit over the same diagram. -/
theorem exists_limitComparison_edge [C.Quasicategory]
    (c : (simplicialOvercategory p) _⦋0⦌) (hl : IsInfinityLimit p l) :
    Nonempty (Edge c l) := by
  have := quasicategory_simplicialOvercategory p
  obtain ⟨t⟩ := hl.isHFinal.isTerminal_homotopyCategory
  obtain ⟨e, _⟩ := exists_edge_of_homotopyCategory_hom (t.from (SSet.HomotopyCategory.mk c))
  exact ⟨e⟩

variable {c : (simplicialOvercategory p) _⦋0⦌}

/-- All comparison edges to a fixed limit induce the same homotopy class on cone points. -/
theorem limitComparison_eq (hl : IsInfinityLimit p l) (e e' : Edge c l) :
    homMk (e.map (simplicialOvercategoryProjection p)) =
      homMk (e'.map (simplicialOvercategoryProjection p)) := by
  obtain ⟨t⟩ := hl.isHFinal.isTerminal_homotopyCategory
  exact congrArg (mapHomotopyCategory (simplicialOvercategoryProjection p)).map
    (t.hom_ext (homMk e) (homMk e'))

/-- Comparison with a new limit agrees with first comparing to an intermediate
cone and then mapping that cone to the new limit. -/
theorem limitComparison_change (hl' : IsInfinityLimit p l')
    (e : Edge c l) (i : Edge l l') (e' : Edge c l') :
    homMk (e.map (simplicialOvercategoryProjection p)) ≫
      homMk (i.map (simplicialOvercategoryProjection p)) =
      homMk (e'.map (simplicialOvercategoryProjection p)) := by
  obtain ⟨t⟩ := hl'.isHFinal.isTerminal_homotopyCategory
  let π := mapHomotopyCategory (simplicialOvercategoryProjection p)
  exact (π.map_comp (homMk e) (homMk i)).symm.trans
    (congrArg π.map (t.hom_ext _ (homMk e')))

/-- A cone is limiting exactly when its comparison to a chosen limit induces
an isomorphism on the cone points in the homotopy category. -/
theorem isIso_limitComparison_iff [C.Quasicategory] (hl : IsInfinityLimit p l)
    (e : Edge c l) :
    IsIso (homMk (e.map (simplicialOvercategoryProjection p))) ↔ IsInfinityLimit p c := by
  have := quasicategory_simplicialOvercategory p
  constructor
  · intro h
    have := isIso_homMk_of_isRightFibration _ (isRightFibration_simplicialOvercategoryProjection p)
      e h
    exact (isInfinityLimit_iff_isHFinal p c).mpr
      ((SimplicialMap.isHFinal_iff_of_homotopyCategoryIso (asIso (homMk e))).mpr hl.isHFinal)
  · intro hc
    obtain ⟨t⟩ := hl.isHFinal.isTerminal_homotopyCategory
    obtain ⟨s⟩ := hc.isHFinal.isTerminal_homotopyCategory
    have he : IsIso (homMk e) := by
      rw [t.hom_ext (homMk e) (s.uniqueUpToIso t).hom]
      infer_instance
    exact (mapHomotopyCategory (simplicialOvercategoryProjection p)).map_isIso (homMk e)

end Cones

section Cocones

variable {l l' : (simplicialUndercategory p) _⦋0⦌}

/-- A chosen colimit admits a comparison edge to any cocone over the same diagram. -/
theorem exists_colimitComparison_edge [C.Quasicategory]
    (c : (simplicialUndercategory p) _⦋0⦌) (hl : IsInfinityColimit p l) :
    Nonempty (Edge l c) := by
  have := quasicategory_simplicialUndercategory p
  obtain ⟨t⟩ := hl.isHInitial.isInitial_homotopyCategory
  obtain ⟨e, _⟩ := exists_edge_of_homotopyCategory_hom (t.to (SSet.HomotopyCategory.mk c))
  exact ⟨e⟩

variable {c : (simplicialUndercategory p) _⦋0⦌}

/-- All comparison edges from a fixed colimit give the same class on cocone points. -/
theorem colimitComparison_eq (hl : IsInfinityColimit p l) (e e' : Edge l c) :
    homMk (e.map (simplicialUndercategoryProjection p)) =
      homMk (e'.map (simplicialUndercategoryProjection p)) := by
  obtain ⟨t⟩ := hl.isHInitial.isInitial_homotopyCategory
  exact congrArg (mapHomotopyCategory (simplicialUndercategoryProjection p)).map
    (t.hom_ext (homMk e) (homMk e'))

/-- Comparison from a new colimit agrees with comparison through any intermediate cocone. -/
theorem colimitComparison_change (hl' : IsInfinityColimit p l')
    (i : Edge l' l) (e : Edge l c) (e' : Edge l' c) :
    homMk (i.map (simplicialUndercategoryProjection p)) ≫
      homMk (e.map (simplicialUndercategoryProjection p)) =
      homMk (e'.map (simplicialUndercategoryProjection p)) := by
  obtain ⟨t⟩ := hl'.isHInitial.isInitial_homotopyCategory
  let π := mapHomotopyCategory (simplicialUndercategoryProjection p)
  exact (π.map_comp (homMk i) (homMk e)).symm.trans
    (congrArg π.map (t.hom_ext _ (homMk e')))

/-- A cocone is colimiting exactly when its comparison from a chosen colimit
induces an isomorphism on the cocone points in the homotopy category. -/
theorem isIso_colimitComparison_iff [C.Quasicategory] (hl : IsInfinityColimit p l)
    (e : Edge l c) :
    IsIso (homMk (e.map (simplicialUndercategoryProjection p))) ↔ IsInfinityColimit p c := by
  have := quasicategory_simplicialUndercategory p
  constructor
  · intro h
    have := isIso_homMk_of_isLeftFibration _ (isLeftFibration_simplicialUndercategoryProjection p)
      e h
    exact (isInfinityColimit_iff_isHInitial p c).mpr
      ((SimplicialMap.isHInitial_iff_of_homotopyCategoryIso (asIso (homMk e))).mp hl.isHInitial)
  · intro hc
    obtain ⟨t⟩ := hl.isHInitial.isInitial_homotopyCategory
    obtain ⟨s⟩ := hc.isHInitial.isInitial_homotopyCategory
    have he : IsIso (homMk e) := by
      rw [t.hom_ext (homMk e) (t.uniqueUpToIso s).hom]
      infer_instance
    exact (mapHomotopyCategory (simplicialUndercategoryProjection p)).map_isIso (homMk e)

end Cocones

end HigherAlgebra.Limits
