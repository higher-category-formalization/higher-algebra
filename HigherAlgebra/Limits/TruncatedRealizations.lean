module

public import HigherAlgebra.Limits.ColimitsOfShape
public import HigherToposTheory.Chapter4.FiniteColimits
public import HigherToposTheory.Chapter2.NCategoryTruncation
import HigherAlgebra.Limits.RealizationsOfFiniteColimits
import HigherToposTheory.Chapter2.PathSpaceTruncation
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter6.SlicePresentability
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter6.FiniteLimitColimitRelations

/-!
# Geometric realizations in quasicategories with truncated mapping spaces

Let `C` be a quasicategory whose mapping spaces are `n`-truncated. If `C` has finite colimits, then
it has geometric realizations. A functor between two such quasicategories that preserves finite
colimits also preserves geometric realizations. Both facts are known for `(n + 1)`-categories, and
`C` is equivalent to an `(n + 1)`-category.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open LeanFormalizations.Quasicategories (cylinderMappingFiber)
open scoped Simplicial

universe u

namespace HigherAlgebra.Limits

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {n : ℕ}

omit [D.Quasicategory] in
private theorem exists_isNCategory
    (h : ∀ x y : C _⦋0⦌, IsHomotopyTruncated n (cylinderMappingFiber x y)) :
    ∃ (E : SSet.{u}) (f : E ⟶ C) (g : C ⟶ E), IsNCategory (n + 1) E ∧
      SSet.categoricalEquivalences f ∧ SSet.categoricalEquivalences g ∧
        AreHomotopic (g ≫ f) (𝟙 C) := by
  obtain ⟨E, f, hE, hf⟩ := ((tfae_categoricalEquivalence_isNCategory (C := C) (n := n + 1)
    (by lia)).out 3 2).1 fun x y ↦ by
      rw [add_sub_cancel_right]
      exact (isHomotopyTruncated_rightMappingSpace_iff_cylinderMappingFiber _ _ _).2 (h x y)
  have := hE.quasicategory
  have hf := hf.categoricalEquivalences
  obtain ⟨g, h₁, h₂⟩ := (SSet.categoricalEquivalences_iff_exists_inverse f).1 hf
  exact ⟨E, f, g, hE, hf, (SSet.categoricalEquivalences_iff_exists_inverse g).2 ⟨f, h₂, h₁⟩,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₂⟩

omit [D.Quasicategory] in
/-- A quasicategory with finite colimits and `n`-truncated mapping spaces has geometric
realizations. -/
theorem hasColimitsOfShape_simplicialObjectShape_of_isHomotopyTruncated
    (h : ∀ x y : C _⦋0⦌, IsHomotopyTruncated n (cylinderMappingFiber x y))
    (hC : AdmitsFiniteColimits C) : HasColimitsOfShape simplicialObjectShape C := by
  obtain ⟨E, f, g, hE, hf, hg, -⟩ := exists_isNCategory h
  have := hE.quasicategory
  exact exists_colimitDiagram_of_categoricalEquivalences hf
    (hE.hasColimitsOfShape_simplicialObjectShape fun K _ ↦
      exists_colimitDiagram_of_categoricalEquivalences hg (hC K))

/-- Let `C` and `D` have `n`-truncated mapping spaces, and let `C` have finite colimits. If a
functor `C ⟶ D` preserves finite colimits, then it preserves geometric realizations. -/
theorem preservesColimitsOfShape_simplicialObjectShape_of_isHomotopyTruncated
    (h : ∀ x y : C _⦋0⦌, IsHomotopyTruncated n (cylinderMappingFiber x y))
    (h' : ∀ x y : D _⦋0⦌, IsHomotopyTruncated n (cylinderMappingFiber x y))
    (hC : AdmitsFiniteColimits C) {F : C ⟶ D} (hF : PreservesFiniteColimits F) :
    PreservesColimitsOfShape simplicialObjectShape F := by
  obtain ⟨E, f, g, hE, hf, hg, hgf⟩ := exists_isNCategory h
  obtain ⟨E', -, g', hE', -, hg', -⟩ := exists_isNCategory h'
  have := hE.quasicategory
  have := hE'.quasicategory
  have hr : IsRightExact (f ≫ F ≫ g') := by
    refine (isRightExact_iff_preservesFiniteColimits
      ((FiniteLimitColimit.isKappaClosed_aleph0_iff_admitsFiniteColimits E).2 fun K _ ↦
        exists_colimitDiagram_of_categoricalEquivalences hg (hC K)) _).2 fun K _ c hc ↦ ?_
    rw [← Category.assoc, ← Category.assoc,
      isColimitDiagram_comp_iff_of_categoricalEquivalences hg']
    exact hF K _ ((isColimitDiagram_comp_iff_of_categoricalEquivalences hf c).2 hc)
  intro c hc
  have hc₁ := (isColimitDiagram_comp_iff_of_categoricalEquivalences hg c).2 hc
  have hc₂ := hr.preservesColimitsOfShape_simplicialObjectShape hE hE' _ hc₁
  have e : (c ≫ g) ≫ f ≫ F ≫ g' = (c ≫ (g ≫ f) ≫ F) ≫ g' := by simp only [Category.assoc]
  rw [e, isColimitDiagram_comp_iff_of_categoricalEquivalences hg'] at hc₂
  have hc₃ := (isColimitDiagram_comp_iff_of_areHomotopic (hgf.comp_right F) c).1 hc₂
  rwa [Category.id_comp] at hc₃

end HigherAlgebra.Limits
