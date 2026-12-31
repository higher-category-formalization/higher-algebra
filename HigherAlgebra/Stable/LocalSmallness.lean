module

public import HigherAlgebra.Stable.SuspensionObjects
public import HigherToposTheory.Chapter6.SlicePresentability
import HigherAlgebra.Quasicategories.SmallKan
import HigherAlgebra.Stable.TruncatedMappingSpaces
import HigherToposTheory.Chapter1.RealizedKanComparison
import HigherToposTheory.Chapter2.RightMappingComparison
import LeanFormalizations.Quasicategories.CylinderMappingComponents
import LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite

/-!
# Local smallness of stable quasicategories

As in the converse of HA 1.4.4.2, suspension identifies the positive homotopy
groups of mapping spaces with Hom sets in the homotopy category. The comparison
holds at each basepoint, including those representing nonzero maps.
-/

open CategoryTheory SSet HigherToposTheory HigherAlgebra.Quasicategories
open LeanFormalizations.Quasicategories (cylinderMappingFiber cylinderMappingFiber_kanComplex
  cylinderMappingFiberComponentsEquiv hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber)
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u v
namespace HigherAlgebra.Stable

attribute [local instance] cylinderMappingFiber_kanComplex

/-- A stable quasicategory is locally small if the Hom sets of its homotopy
category are small in the chosen universe. -/
public theorem IsStable.isLocallySmall_of_small_hom {C : SSet.{u}} [C.Quasicategory]
    (st : IsStable C) (hs : ∀ x y : C.HomotopyCategory, Small.{v} (x ⟶ y)) :
    IsLocallySmallQuasicategory.{v} C := by
  intro x y
  have small : IsEssentiallySmallSpace.{v} (cylinderMappingFiber x y) := by
    obtain ⟨s, h, rfl⟩ := st.exists_isSuspensionFamily x 0
    apply isEssentiallySmallSpace_of_small_homotopyGroups
    · have := hs (mk (s 0)) (mk y)
      exact small_of_injective (cylinderMappingFiberComponentsEquiv _ _).injective
    · intro n o
      obtain ⟨e⟩ := h.nonempty_equiv_homotopyGroup st y n o
      have := hs (mk (s (n + 1))) (mk y)
      exact small_of_injective e.symm.injective
  obtain ⟨K, hsK, hk, f, hf⟩ := small
  obtain ⟨g, hg, hg'⟩ := hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber x y
  refine ⟨K, hsK, hk, f ≫ g ≫ (rightMappingSpaceIso x y).inv, ?_⟩
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ hf
    (simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences_of_homotopyInverse ⟨_, hg', hg⟩)
      (simplicialGeometricWeakEquivalences.of_isIso _))

end HigherAlgebra.Stable
