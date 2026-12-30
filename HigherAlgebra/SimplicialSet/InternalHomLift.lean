module

public import HigherToposTheory.Chapter4.PointedMappingFiberComparison
import HigherToposTheory.Chapter5.EnrichedPresheafWeightedRealization

/-!
# The internal hom of simplicial sets and the change of universe

The map `simplicialULiftExpComparison X Y` compares the lift of the internal hom `[X, Y]` of two
simplicial sets with the internal hom of the lifts of `X` and `Y` to a larger universe. We show that
it is compatible with composition, with identities and with maps of `Y`. Compatibility with maps of
`X` is the pinned result `simplicialULiftExpComparison_pre`.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed
open Functor.LaxMonoidal (ε μ)
open HigherToposTheory (simplicialULiftExpComparison)
open HigherToposTheory.EnrichedPresheafWeightedRealization (uncurry_tensorHom_eComp)

universe u v

namespace HigherAlgebra.InternalHom

/-- The map `Lift X ⊗ Lift K ⟶ Lift Y` of the comparison map is the lift of the map `X ⊗ K ⟶ Y`. -/
theorem uncurry_map_simplicialULiftExpComparison {X Y K : SSet.{u}} (a : K ⟶ (ihom X).obj Y) :
    uncurry (SSet.uliftFunctor.{v, u}.map a ≫ simplicialULiftExpComparison.{u, v} X Y) =
      μ SSet.uliftFunctor.{v, u} X K ≫ SSet.uliftFunctor.{v, u}.map (uncurry a) := by
  rw [uncurry_natural_left, simplicialULiftExpComparison, uncurry_curry,
    Functor.LaxMonoidal.μ_natural_right_assoc, ← Functor.map_comp, ← uncurry_eq]

/-- The comparison map is compatible with maps of the target. -/
theorem simplicialULiftExpComparison_ihom_map (X : SSet.{u}) {Y Z : SSet.{u}} (f : Y ⟶ Z) :
    SSet.uliftFunctor.{v, u}.map ((ihom X).map f) ≫ simplicialULiftExpComparison.{u, v} X Z =
      simplicialULiftExpComparison.{u, v} X Y ≫
        (ihom (SSet.uliftFunctor.{v, u}.obj X)).map (SSet.uliftFunctor.{v, u}.map f) := by
  apply uncurry_injective
  have h := uncurry_map_simplicialULiftExpComparison.{u, v} (𝟙 ((ihom X).obj Y))
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at h
  have h' : uncurry ((ihom X).map f) = uncurry (𝟙 ((ihom X).obj Y)) ≫ f := by
    rw [← uncurry_natural_right, Category.id_comp]
  rw [uncurry_map_simplicialULiftExpComparison, uncurry_natural_right, h, h', Functor.map_comp,
    Category.assoc]

/-- The comparison map is compatible with composition. If `c : M ⊗ N ⟶ T` describes the
composition of the maps `i` and `j` to internal homs, then its lift describes the composition of
their lifts. -/
theorem map_comp_simplicialULiftExpComparison {X Y Z M N T : SSet.{u}} (c : M ⊗ N ⟶ T)
    (i : M ⟶ (ihom X).obj Y) (j : N ⟶ (ihom Y).obj Z) (k : T ⟶ (ihom X).obj Z)
    (h : c ≫ k = (i ⊗ₘ j) ≫ MonoidalClosed.comp X Y Z) :
    (μ SSet.uliftFunctor.{v, u} M N ≫ SSet.uliftFunctor.{v, u}.map c) ≫
        SSet.uliftFunctor.{v, u}.map k ≫ simplicialULiftExpComparison.{u, v} X Z =
      ((SSet.uliftFunctor.{v, u}.map i ≫ simplicialULiftExpComparison.{u, v} X Y) ⊗ₘ
        (SSet.uliftFunctor.{v, u}.map j ≫ simplicialULiftExpComparison.{u, v} Y Z)) ≫
          MonoidalClosed.comp _ _ _ := by
  apply uncurry_injective
  rw [Category.assoc, ← Functor.map_comp_assoc, h, uncurry_natural_left,
    uncurry_map_simplicialULiftExpComparison, ← enrichedCategorySelf_comp,
    ← enrichedCategorySelf_comp, uncurry_tensorHom_eComp, uncurry_tensorHom_eComp,
    uncurry_map_simplicialULiftExpComparison, uncurry_map_simplicialULiftExpComparison,
    Functor.map_comp, Functor.map_comp, Functor.LaxMonoidal.associativity_inv_assoc,
    ← Functor.LaxMonoidal.μ_natural_left_assoc, comp_whiskerRight_assoc]

/-- The comparison map is compatible with identities. -/
theorem map_id_simplicialULiftExpComparison {X T : SSet.{u}} (c : 𝟙_ SSet.{u} ⟶ T)
    (k : T ⟶ (ihom X).obj X) (h : c ≫ k = MonoidalClosed.id X) :
    (ε SSet.uliftFunctor.{v, u} ≫ SSet.uliftFunctor.{v, u}.map c) ≫
        SSet.uliftFunctor.{v, u}.map k ≫ simplicialULiftExpComparison.{u, v} X X =
      MonoidalClosed.id _ := by
  rw [Category.assoc, ← Functor.map_comp_assoc, h, ← curry'_id, ← curry'_id]
  apply uncurry'_injective
  rw [uncurry'_curry']
  change (ρ_ _).inv ≫ uncurry _ = _
  rw [uncurry_natural_left, uncurry_map_simplicialULiftExpComparison,
    Functor.LaxMonoidal.right_unitality_inv_assoc, ← Functor.map_comp]
  change SSet.uliftFunctor.{v, u}.map (uncurry' (curry' (𝟙 X))) = _
  rw [uncurry'_curry', CategoryTheory.Functor.map_id]

end HigherAlgebra.InternalHom
