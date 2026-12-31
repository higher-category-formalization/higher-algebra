module

public import HigherToposTheory.Chapter7.CoefficientSheafIntersection

/-!
# Exchange of the variables of a function complex

For simplicial sets `A`, `B` and `Y`, the map `functorSwapHom A B Y` of
`HigherToposTheory.CoefficientSheafIntersection` from `Fun(A, Fun(B, Y))` to `Fun(B, Fun(A, Y))`
exchanges the two variables. We show that it is natural in `Y` (`functorSwapHom_naturality`), and
that it takes families of constant maps to families that do not depend on the first variable
(`comp_map_curry_snd_functorSwapHom`).
-/

public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory MonoidalClosed SSet
open HigherToposTheory.CoefficientSheafIntersection (functorSwapHom swapTensor
  uncurry_uncurry_comp_functorSwapHom)

universe u

namespace HigherAlgebra.Quasicategory

/-- The exchange of variables is natural in the target. -/
@[reassoc]
theorem functorSwapHom_naturality {A B Y Z : SSet.{u}} (f : Y ⟶ Z) :
    (ihom A).map ((ihom B).map f) ≫ functorSwapHom A B Z =
      functorSwapHom A B Y ≫ (ihom B).map ((ihom A).map f) := by
  apply uncurry_injective
  apply uncurry_injective
  have h : uncurry ((ihom A).map ((ihom B).map f)) = uncurry (𝟙 _) ≫ (ihom B).map f := by
    rw [← uncurry_natural_right, Category.id_comp]
  rw [uncurry_uncurry_comp_functorSwapHom, uncurry_natural_right, uncurry_natural_right,
    ← Category.id_comp (functorSwapHom A B Y), uncurry_uncurry_comp_functorSwapHom, h,
    uncurry_natural_right, Category.assoc]

/-- A family of maps `f` from `A` to `Y` gives a family of maps to `Fun(B, Y)` whose values are
constant. If the variables are exchanged, this is the family that does not depend on `B`. -/
theorem comp_map_curry_snd_functorSwapHom {A T Y : SSet.{u}} (B : SSet.{u})
    (f : T ⟶ (ihom A).obj Y) :
    f ≫ (ihom A).map (curry (snd B Y)) ≫ functorSwapHom A B Y = curry (snd B T ≫ f) := by
  apply uncurry_injective
  apply uncurry_injective
  have h : swapTensor A B T ≫ snd _ _ = A ◁ snd B T := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [swapTensor]
  rw [← Category.assoc, uncurry_uncurry_comp_functorSwapHom, uncurry_natural_right, uncurry_curry,
    uncurry_natural_left, uncurry_natural_left, uncurry_curry, whiskerLeft_snd, reassoc_of% h]

end HigherAlgebra.Quasicategory
