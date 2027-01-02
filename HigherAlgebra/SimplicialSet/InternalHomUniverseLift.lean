module

public import HigherToposTheory.Chapter3.CatInfinity
import HigherAlgebra.Quasicategory.SpannedCores
import HigherAlgebra.SimplicialSet.InternalHomLift
import HigherToposTheory.Chapter4.PointedMappingFiberComparison

/-!
# Maps to simplicial sets of maps and change of universe

Let `X`, `Y` and `M` be simplicial sets. The change of universe of a map from `M` to the simplicial
set of maps `X ⟶ Y` gives a map to the simplicial set of maps between the lifts of `X` and `Y`. This
construction is compatible with composition (`uliftFunctor_map_comp_ihom_map`) and with restriction
(`uliftFunctor_map_comp_pre`). For ∞-categories, a map from `M` to the largest Kan complex in the
∞-category of functors gives a map to the mapping space in the simplicial category of ∞-categories
(`catInfinity_lift_comp_homInclusion`).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed SSet
open HigherToposTheory (SmallQuasicategory catInfinity simplicialULiftExpComparison
  simplicialULiftExpComparison_pre)

universe v u

namespace HigherAlgebra

/-- Composition with a map of the target is compatible with the change of universe. This is
`InternalHom.simplicialULiftExpComparison_ihom_map` after a map `g`. -/
theorem uliftFunctor_map_comp_ihom_map {X Y Z M : SSet.{u}} (g : M ⟶ (ihom X).obj Y)
    (f : Y ⟶ Z) :
    SSet.uliftFunctor.{v, u}.map (g ≫ (ihom X).map f) ≫
        simplicialULiftExpComparison.{u, v} X Z =
      (SSet.uliftFunctor.{v, u}.map g ≫ simplicialULiftExpComparison.{u, v} X Y) ≫
        (ihom (SSet.uliftFunctor.{v, u}.obj X)).map (SSet.uliftFunctor.{v, u}.map f) := by
  rw [Functor.map_comp, Category.assoc, InternalHom.simplicialULiftExpComparison_ihom_map,
    Category.assoc]

/-- Restriction along a map is compatible with the change of universe. This is
`simplicialULiftExpComparison_pre` after a map `g`. -/
theorem uliftFunctor_map_comp_pre {X Y Z M : SSet.{u}} (g : M ⟶ (ihom Y).obj Z) (f : X ⟶ Y) :
    SSet.uliftFunctor.{v, u}.map (g ≫ (pre f).app Z) ≫ simplicialULiftExpComparison.{u, v} X Z =
      (SSet.uliftFunctor.{v, u}.map g ≫ simplicialULiftExpComparison.{u, v} Y Z) ≫
        (pre (SSet.uliftFunctor.{v, u}.map f)).app (SSet.uliftFunctor.{v, u}.obj Z) := by
  rw [Functor.map_comp, Category.assoc, simplicialULiftExpComparison_pre, Category.assoc]

/-- If composition with `f` is a monomorphism on `M`, then it is also one after the change of
universe. -/
theorem mono_uliftFunctor_map_comp_ihom_map {X Y Z M : SSet.{u}} (g : M ⟶ (ihom X).obj Y)
    (f : Y ⟶ Z) [Mono (g ≫ (ihom X).map f)] :
    Mono ((SSet.uliftFunctor.{v, u}.map g ≫ simplicialULiftExpComparison.{u, v} X Y) ≫
      (ihom (SSet.uliftFunctor.{v, u}.obj X)).map (SSet.uliftFunctor.{v, u}.map f)) := by
  have := Quasicategory.mono_uliftFunctor_map.{u, v} (g ≫ (ihom X).map f)
  have := HigherToposTheory.isIso_simplicialULiftExpComparison.{u, v} X Z
  rw [← uliftFunctor_map_comp_ihom_map]
  exact mono_comp _ _

/-- A map to the largest Kan complex in the ∞-category of functors, as a map to the mapping space of
the simplicial category of ∞-categories. -/
theorem catInfinity_lift_comp_homInclusion (C D : SmallQuasicategory.{u}) {M : SSet.{u}}
    (κ : M ⟶ (equivalenceCore ((ihom C.1).obj D.1) : SSet.{u})) :
    (SSet.uliftFunctor.{u + 1, u}.map κ ≫ (catInfinity.homIsoULiftEquivalenceCore C D).inv) ≫
        catInfinity.homInclusion C D =
      SSet.uliftFunctor.{u + 1, u}.map (κ ≫ (equivalenceCore ((ihom C.1).obj D.1)).ι) ≫
        simplicialULiftExpComparison.{u, u + 1} C.1 D.1 := by
  rw [← catInfinity.homIsoULiftEquivalenceCore_hom_comp, Category.assoc, Iso.inv_hom_id_assoc,
    Functor.map_comp, Category.assoc]

end HigherAlgebra
