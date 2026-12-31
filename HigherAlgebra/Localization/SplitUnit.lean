module

public import HigherToposTheory.Chapter5.Localizations
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherAlgebra.Quasicategories.LocalizationMorphisms
import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import HigherToposTheory.Chapter6.LocalizationIntersection

/-!
# Retractions of localization edges

The first step of Higher Algebra, Proposition 2.3.1.9, uses only the universal
property of the individual localization edge. In particular, the reverse
triangle holds for the given retraction, without choosing a replacement for it.
-/

open CategoryTheory HigherToposTheory SSet
open HigherAlgebra.Quasicategory (nonempty_compStruct_iff)
open SSet.HomotopyCategory (mk homMk homMk_comp_homMk homMk_id)
open scoped Simplicial

universe u

namespace HigherAlgebra.Localization

variable {C : SSet.{u}} [C.Quasicategory] {P : ObjectProperty C.HomotopyCategory}
  {x y : C _⦋0⦌} {α : Edge x y}

/-- A retraction of a localization edge is also a section. Precomposition
with the localization detects equality of maps into its local target. -/
public theorem reverseTriangle_of_localization_retraction
    (h : IsLocalizationMorphism P (SSet.yonedaEquiv.symm α.edge))
    {β : Edge y x} (s : Edge.CompStruct α β (Edge.id x)) :
    Nonempty (Edge.CompStruct β α (Edge.id y)) := by
  apply nonempty_compStruct_iff.mpr
  apply (h.bijective_homMk_comp h.prop_target).injective
  change homMk α ≫ homMk β ≫ homMk α = homMk α ≫ homMk (Edge.id y)
  rw [← Category.assoc, homMk_comp_homMk s, homMk_id, homMk_id, Category.id_comp,
    Category.comp_id]

/-- For a replete class of objects, a vertex with a localization belongs
to the class precisely when its localization edge has a retraction.
No localization functor on the whole category is required. -/
public theorem mem_iff_exists_localization_retraction [P.IsClosedUnderIsomorphisms]
    (h : IsLocalizationMorphism P (SSet.yonedaEquiv.symm α.edge)) :
    P (mk x) ↔ ∃ β : Edge y x, Nonempty (Edge.CompStruct α β (Edge.id x)) := by
  constructor
  · intro hx
    obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct α).mp (h.isIso_homMk_of_mem hx)
    exact ⟨I.inv, ⟨I.homInvId⟩⟩
  · rintro ⟨β, ⟨s⟩⟩
    obtain ⟨t⟩ := reverseTriangle_of_localization_retraction h s
    have : IsIso (homMk α) :=
      (isIso_homMk_iff_nonempty_invStruct α).mpr ⟨⟨β, s, t⟩⟩
    exact P.prop_of_iso (asIso (homMk α)).symm h.prop_target

end HigherAlgebra.Localization
