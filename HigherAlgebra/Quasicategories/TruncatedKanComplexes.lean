module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter2.RightMappingSpaces
public import HigherToposTheory.Chapter2.TruncatedKanComplexes
public import HigherToposTheory.Foundations.SimplicialHomotopyGroups
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
import HigherToposTheory.Chapter2.NCategoryTruncation
import HigherToposTheory.Chapter2.PathSpaceTruncation
import HigherToposTheory.Chapter2.TruncatedKanSimplexExtensions
import HigherToposTheory.Chapter6.OrdinaryNerveFunctors
import HigherToposTheory.Foundations.SimplicialHomotopyGroupsSphereClasses

/-!
# Truncated Kan complexes and discrete mapping spaces

A Kan complex is `k`-truncated if its simplicial homotopy groups in degrees greater than `k` are
trivial at all base points. A quasicategory with `0`-truncated mapping spaces is equivalent to the
nerve of its homotopy category.
-/

public section

open CategoryTheory MonoidalCategory Opposite SSet HigherToposTheory
open HigherToposTheory.SimplicialHomotopyGroup
open LeanFormalizations.Quasicategories (boundaryLastVertex cylinderMappingFiber
  hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber simplicialHomotopyOfCylinder)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategories

/-- Let the homotopy groups of the Kan complex `K` in degrees greater than `k` be trivial at all
base points. Then `K` is `k`-truncated. -/
theorem isHomotopyTruncated_of_subsingleton {K : SSet.{u}} [K.KanComplex] {k : ℤ} (hk : -1 ≤ k)
    (h : ∀ n : ℕ, k < n → ∀ o, Subsingleton (SimplicialHomotopyGroup K n o)) :
    IsHomotopyTruncated k K := by
  refine (isHomotopyTruncated_iff_exists_simplex_extension k).2 fun m hm a => ?_
  obtain _ | n := m
  · exact absurd hm (by push_cast; lia)
  have hn := h n (by push_cast at hm; lia)
  let y := a.app (op ⦋0⦌) (boundaryLastVertex n)
  let F : (g : (∂Δ[n + 1] : SSet.{u}) ⟶ K) →
      g.app (op ⦋0⦌) (boundaryLastVertex n) = y → _ := fun g _ => simplicialMapClass g
  have hF (g g' : (∂Δ[n + 1] : SSet.{u}) ⟶ K) (hg hg') (H : (∂Δ[n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ K)
      (h₀ : ι₀ ≫ H = g) (h₁ : ι₁ ≫ H = g')
      (_ : CartesianMonoidalCategory.lift (SSet.const (boundaryLastVertex n)) (𝟙 Δ[1]) ≫ H =
        SSet.const y) : F g hg = F g' hg' :=
    (simplicialMapClass_eq_iff_homotopy g g').2 ⟨simplicialHomotopyOfCylinder H h₀ h₁⟩
  have e : sphereClass a (x := y) rfl = sphereClass (SSet.const y) (by simp) := (hn y).elim _ _
  refine (exists_simplex_extension_iff_simplicialMapClass_eq_const a).2 ⟨y, ?_⟩
  simpa only [sphereClassLift_sphereClass, F] using congrArg (sphereClassLift F hF) e

/-- A mapping space of a full subcategory is `k`-truncated if and only if the mapping space of the
quasicategory is `k`-truncated. -/
theorem isHomotopyTruncated_fullSubcategory_iff {C : SSet.{u}} [C.Quasicategory]
    {P : ObjectProperty C.HomotopyCategory} (x y : (fullSubcategory C P : SSet.{u}) _⦋0⦌) (k : ℤ) :
    IsHomotopyTruncated k (cylinderMappingFiber x y) ↔
      IsHomotopyTruncated k (cylinderMappingFiber x.1 y.1) := by
  have := fullSubcategory_quasicategory P
  have := isIso_rightMappingSpaceMap_fullSubcategory_ι P x y
  rw [← isHomotopyTruncated_rightMappingSpace_iff_cylinderMappingFiber,
    ← isHomotopyTruncated_rightMappingSpace_iff_cylinderMappingFiber]
  refine (isHomotopyTruncated_iff_of_geometricWeakEquivalence
    (simplicialGeometricWeakEquivalences.of_isIso (rightMappingSpaceIso x y).hom) k).trans
      (Iff.trans ?_ (isHomotopyTruncated_iff_of_geometricWeakEquivalence
        (simplicialGeometricWeakEquivalences.of_isIso (rightMappingSpaceIso x.1 y.1).hom) k).symm)
  exact isHomotopyTruncated_iff_of_geometricWeakEquivalence
    (simplicialGeometricWeakEquivalences.of_isIso
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap (fullSubcategory C P).ι x y)) k

/-- If the mapping spaces of a quasicategory are `0`-truncated, then the canonical map to the nerve
of its homotopy category is a categorical equivalence. -/
theorem categoricalEquivalences_nerveAdjunction_unit {C : SSet.{u}} [C.Quasicategory]
    (hC : ∀ x y : C _⦋0⦌, IsHomotopyTruncated 0 (cylinderMappingFiber x y)) :
    categoricalEquivalences (nerveAdjunction.unit.app C) := by
  obtain ⟨D, f, hD, hf⟩ := ((tfae_categoricalEquivalence_isNCategory (C := C) (n := 1)
    (by norm_num)).out 3 2).1 fun x y =>
      (isHomotopyTruncated_rightMappingSpace_iff_cylinderMappingFiber 0 x y).2 (hC x y)
  have := hD.quasicategory
  have := hD.isIso_nerveAdjunction_unit
  have := hf.isEquivalence_mapHomotopyCategory
  have h : f ≫ nerveAdjunction.unit.app C =
      nerveAdjunction.unit.app D ≫ nerveMap (mapHomotopyCategory f) :=
    nerveAdjunction.unit.naturality f
  refine MorphismProperty.of_precomp _ f _ hf.categoricalEquivalences ?_
  rw [h]
  exact MorphismProperty.comp_mem _ _ _ (MorphismProperty.of_isIso _ _)
    (categoricalEquivalences_nerveMap _)

end HigherAlgebra.Quasicategories
