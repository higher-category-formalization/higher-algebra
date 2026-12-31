module

public import HigherToposTheory.Chapter2.RelativeOvercategories
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
import HigherToposTheory.Chapter2.CartesianOvercategories
import HigherToposTheory.Chapter2.OneSidedFibrationsKanBase
import HigherToposTheory.Chapter3.CartesianCategoricalFibrations
import LeanFormalizations.Quasicategories.OneSidedFibrationKanFibers
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting

/-!
# Restricting a categorical fibration with Kan fibers to a Kan complex

Given a categorical fibration with Kan vertex fibers, pulling it back along
a map from a Kan complex gives a Kan complex. The same holds for the map
induced on overcategories by postcomposition with the fibration. The latter
factors through a right fibration over a pullback of the original map.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra SSet HigherToposTheory
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherAlgebra.Quasicategory

private theorem kanOfIso {A B : SSet.{u}} (e : A ≅ B) (hB : B.KanComplex) : A.KanComplex := by
  have : Fibration e.hom :=
    (SSet.modelCategoryQuillen.fibration_iff _).2 ((fibrations SSet.{u}).of_isIso _)
  exact isFibrant_of_fibration e.hom

variable {X S K : SSet.{u}} {p : X ⟶ S} [K.KanComplex]

/-- Pull back along an arbitrary map out of a Kan complex. Only the strict
vertex fibers of the original categorical fibration are required to be Kan. -/
theorem kanComplex_pullback_of_kanFibers (hp : categoricalFibrations p)
    (h : ∀ s : S _⦋0⦌, (pullback p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)).KanComplex)
    (t : K ⟶ S) : (pullback p t).KanComplex := by
  have hr : IsRightFibration (pullback.snd p t) := by
    apply (isRightFibration_iff_isCartesianFibration_and_kanComplex_fiber _).2
    refine ⟨isCartesianFibration_iff_categoricalFibrations_of_kanComplex.2
      (categoricalFibrations.pullback_snd p t hp), fun x ↦ ?_⟩
    apply kanOfIso (pullbackLeftPullbackSndIso p t (SSet.const x))
    simp only [SSet.const_comp]
    exact h _
  have := fibration_of_isRightFibration_of_kanComplex _ hr
  exact isFibrant_of_fibration (pullback.snd p t)

/-- Restrict the overcategory of a diagram along a Kan complex in the slice
of the base. No assumption is made on the shape of the diagram. -/
theorem kanComplex_overcategoryPullback_of_kanFibers (hp : categoricalFibrations p)
    (h : ∀ s : S _⦋0⦌, (pullback p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)).KanComplex)
    {I : SSet.{u}} (d : I ⟶ X) (t : K ⟶ simplicialOvercategory (d ≫ p)) :
    (pullback (simplicialOvercategoryPostcomp d p) t).KanComplex := by
  have : InnerFibration p := ((quasicategoryIsofibrations_iff p).1
    (categoricalFibrations_le_quasicategoryIsofibrations p hp)).1
  let q := simplicialOvercategoryProjection (d ≫ p)
  have hk : (pullback (pullback.snd p q) t).KanComplex :=
    kanOfIso (pullbackLeftPullbackSndIso p q t) (kanComplex_pullback_of_kanFibers hp h (t ≫ q))
  rw [← simplicialOvercategoryRelativeProjection_snd]
  apply kanOfIso (pullbackRightPullbackFstIso (pullback.snd p q) t
    (simplicialOvercategoryRelativeProjection d p)).symm
  exact LeanFormalizations.Quasicategories.kanComplex_pullback_of_rightFibrations _
    ((isRightFibration_iff_rightFibrations _).1
      (isRightFibration_simplicialOvercategoryRelativeProjection d p)) _

end HigherAlgebra.Quasicategory
