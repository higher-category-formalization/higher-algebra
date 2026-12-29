module

public import HigherToposTheory.Chapter1.GeometricKanComparison
public import HigherToposTheory.Chapter2.RightMappingComparison
public import LeanFormalizations.Quasicategories.CoherentMappingSpaceTransport
import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter7.ShapeMappingTests
import LeanFormalizations.Quasicategories.CylinderMappingComponents
import LeanFormalizations.Quasicategories.JoyalEquivalenceCriterion
import LeanFormalizations.Quasicategories.MappingSpacesKan

/-!
# Equivalences on mapping spaces

A map `f : A ⟶ B` of quasicategories induces a map from the mapping space of `x` and `y` to the
mapping space of `f x` and `f y`. This file has basic facts on the case where this map is a homotopy
equivalence for fixed objects `x` and `y`. In this case `f` is also bijective on the maps from `x`
to `y` in the homotopy categories.
-/

public section

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory hiding rightMappingSpaceMap rightMappingSpace rightMappingSpace_kanComplex
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategories

/-- Homotopy equivalences of Kan complexes are closed under composition. -/
theorem hasSimplicialHomotopyInverse_comp {A B D : SSet.{u}} [A.KanComplex] [B.KanComplex]
    [D.KanComplex] {f : A ⟶ B} {g : B ⟶ D} (hf : HasSimplicialHomotopyInverse f)
    (hg : HasSimplicialHomotopyInverse g) : HasSimplicialHomotopyInverse (f ≫ g) := by
  have := (isIso_toKanHomotopyCategory_map_iff_of_kan f).2 hf
  have := (isIso_toKanHomotopyCategory_map_iff_of_kan g).2 hg
  rw [← isIso_toKanHomotopyCategory_map_iff_of_kan, Functor.map_comp]
  infer_instance

variable {A B D : SSet.{u}} [A.Quasicategory] [B.Quasicategory] [D.Quasicategory]

/-- An isomorphism induces homotopy equivalences on mapping spaces. -/
theorem hasSimplicialHomotopyInverse_rightMappingSpaceMap_of_isIso (f : A ⟶ B) [IsIso f]
    (x y : A _⦋0⦌) : HasSimplicialHomotopyInverse (rightMappingSpaceMap f x y) :=
  ((categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse f).1
    (categoricalEquivalences.of_isIso f)).2 x y

/-- The composite of two maps which are equivalences on the relevant mapping spaces is an
equivalence on mapping spaces. -/
theorem hasSimplicialHomotopyInverse_rightMappingSpaceMap_comp {f : A ⟶ B} {g : B ⟶ D}
    {x y : A _⦋0⦌} (hf : HasSimplicialHomotopyInverse (rightMappingSpaceMap f x y))
    (hg : HasSimplicialHomotopyInverse
      (rightMappingSpaceMap g (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y))) :
    HasSimplicialHomotopyInverse (rightMappingSpaceMap (f ≫ g) x y) := by
  have (a b : A _⦋0⦌) : (rightMappingSpace a b).KanComplex := rightMappingSpace_kanComplex a b
  have (a b : B _⦋0⦌) : (rightMappingSpace a b).KanComplex := rightMappingSpace_kanComplex a b
  have (a b : D _⦋0⦌) : (rightMappingSpace a b).KanComplex := rightMappingSpace_kanComplex a b
  rw [rightMappingSpaceMap_comp]
  exact hasSimplicialHomotopyInverse_comp hf hg

/-- If a map is a weak equivalence for one of the two models of the right mapping space, then it is a
homotopy equivalence for the other model. -/
theorem hasSimplicialHomotopyInverse_rightMappingSpaceMap_of_geometric {f : A ⟶ B} {x y : A _⦋0⦌}
    (h : simplicialGeometricWeakEquivalences (HigherToposTheory.rightMappingSpaceMap f x y)) :
    HasSimplicialHomotopyInverse (rightMappingSpaceMap f x y) := by
  have := HigherToposTheory.rightMappingSpace_kanComplex x y
  have := HigherToposTheory.rightMappingSpace_kanComplex (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)
  have := rightMappingSpace_kanComplex x y
  have := rightMappingSpace_kanComplex (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)
  exact hasSimplicialHomotopyInverse_of_iso_square _ _ _ _ (rightMappingSpaceIso_naturality f x y)
    ((isIso_toKanHomotopyCategory_map_iff_of_kan _).1
      ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 h))

/-- If `f` is an equivalence on the mapping space from `x` to `y`, then it is bijective on the maps
from `x` to `y` in the homotopy categories. -/
theorem bijective_mapHomotopyCategory_of_hasSimplicialHomotopyInverse {f : A ⟶ B} {x y : A _⦋0⦌}
    (h : HasSimplicialHomotopyInverse (rightMappingSpaceMap f x y)) :
    Function.Bijective ((mapHomotopyCategory f).map (X := HomotopyCategory.mk x)
      (Y := HomotopyCategory.mk y)) := by
  have h' := HigherToposTheory.ShapeMappingTests.bijective_mapπ₀_of_hasSimplicialHomotopyInverse
    ((hasSimplicialHomotopyInverse_rightMappingSpaceMap_iff_cylinderMappingFiberMap f x y).1 h)
  have he : (mapHomotopyCategory f).map (X := HomotopyCategory.mk x) (Y := HomotopyCategory.mk y) =
      cylinderMappingFiberComponentsEquiv _ _ ∘ mapπ₀ (cylinderMappingFiberMap f x y) ∘
        (cylinderMappingFiberComponentsEquiv x y).symm := funext fun φ => by
    rw [Function.comp_apply, Function.comp_apply, cylinderMappingFiberComponentsEquiv_naturality,
      Equiv.apply_symm_apply]
  rw [he]
  exact (Equiv.bijective _).comp (h'.comp (Equiv.bijective _))

end HigherAlgebra.Quasicategories
