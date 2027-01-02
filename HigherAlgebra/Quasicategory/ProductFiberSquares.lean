module

public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
-- `isPullback_fiber` describes the fibers of the projection of a product.
import all HigherAlgebra.Quasicategories.LocalizationFamilies

/-!
# Base changes of a product projection

The base change of the projection `Z × B ⟶ B` along a map `j : A ⟶ B` is `Z × A`
(`isPullback_snd_whiskerLeft`), and its fiber over a vertex of `B` is `Z`
(`isPullback_lift_const`).
-/

public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory Limits SSet
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

/-- The base change of the projection `Z × B ⟶ B` along `j : A ⟶ B` is `Z × A`. -/
theorem isPullback_snd_whiskerLeft (Z : SSet.{u}) {A B : SSet.{u}} (j : A ⟶ B) :
    IsPullback (snd Z A) (Z ◁ j) j (snd Z B) := by
  refine IsPullback.mk' (whiskerLeft_snd _ _).symm (fun U f g h h' ↦ ?_) fun U f g h ↦
    ⟨lift (g ≫ fst _ _) f, lift_snd _ _, ?_⟩
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ h
    simpa using h' =≫ fst _ _
  · rw [lift_whiskerLeft, h]
    exact (comp_lift _ _ _).symm.trans ((congrArg (g ≫ ·) lift_fst_snd).trans (Category.comp_id _))

/-- The fiber of the projection `Z × B ⟶ B` over a vertex of `B` is `Z`. -/
theorem isPullback_lift_const (Z : SSet.{u}) {B : SSet.{u}} (v : B _⦋0⦌) :
    IsPullback (lift (𝟙 Z) (SSet.const v)) (stdSimplex.isTerminalObj₀.from Z) (snd Z B)
      (SSet.const v) :=
  Quasicategories.isPullback_fiber Z v

end HigherAlgebra.Quasicategory
