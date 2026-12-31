module

public import HigherToposTheory.Chapter5.LocalizationAtMorphismsAdjoint

/-!
# Inverting edges and reflective subcategories

Higher Algebra, Definition 1.3.4.1 and Example 1.3.4.3. The definition tests functors into
every quasicategory in the ambient universe. For the example, the comparison is induced by
the inclusion and the given inversion functor.
-/

open CategoryTheory MonoidalClosed SSet HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherAlgebra.Localization
variable {C D : SSet.{u}} [D.Quasicategory]

/-- The essential image condition already forces the universal functor to invert the
specified edges, so the explicit HTT inversion clause follows from the two tests in HA. -/
public theorem isLocalizationAt_iff_precomposition
    (W : ∀ ⦃x y : C _⦋0⦌⦄, C.Edge x y → Prop) (f : C ⟶ D) :
    IsLocalizationAt W f ↔ ∀ (E : SSet.{u}) [E.Quasicategory],
      SimplicialMap.IsFullyFaithful ((pre f).app E) ∧
      ∀ F : C ⟶ E, (mapHomotopyCategory ((pre f).app E)).essImage
        (HomotopyCategory.mk (functionSpaceVertexEquiv C E F)) ↔ InvertsMorphisms W F := by
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  apply ((h D).2 f).mp
  let X := HomotopyCategory.mk (functionSpaceVertexEquiv D D (𝟙 D))
  have hX := (mapHomotopyCategory ((pre f).app D)).obj_mem_essImage X
  rw [← Category.comp_id f, ← functionSpaceVertexEquiv_pre]
  exact hX

/-- If `L` is left adjoint to a fully faithful `i` and `f` exhibits the inversion of the edges
inverted by `L`, the restriction of `f` to that subcategory is a categorical equivalence. -/
public theorem isCategoricalEquivalence_inclusion_comp
    {B : SSet.{u}} [C.Quasicategory] [B.Quasicategory] {L : C ⟶ B} {i : B ⟶ C}
    (h : IsQuasicategoryLeftAdjoint L i) (hi : SimplicialMap.IsFullyFaithful i)
    {f : C ⟶ D} (hf : IsLocalizationAt (fun _ _ e ↦ IsIso (HomotopyCategory.homMk (e.map L))) f) :
    SimplicialMap.IsCategoricalEquivalence (i ≫ f) := by
  have hL : IsLocalizationFunctor L := ⟨i, h, hi⟩
  obtain ⟨k, g, hk, _, hkg, hgk⟩ := hL.isLocalizationAt.exists_comparison hf
  have counit := h.isFullyFaithful_right_iff_areHomotopic_id.mp hi
  have comparison : AreHomotopic (i ≫ f) k := by
    have h₁ := hk.symm.comp_left i
    have h₂ := counit.comp_right k
    rw [Category.assoc, Category.id_comp] at h₂
    exact h₁.trans h₂
  apply (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).mpr
  exact (categoricalEquivalences_iff_exists_inverse _).mpr ⟨g,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).mp ((comparison.comp_right g).trans hkg),
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).mp ((comparison.comp_left g).trans hgk)⟩

end HigherAlgebra.Localization
