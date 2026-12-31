module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.MappingSpaces
import HigherAlgebra.Quasicategory.FullSubcategory
import all HigherToposTheory.Chapter1.MappingSpaces
import HigherToposTheory.Chapter4.SectionSpaceGluing
import HigherToposTheory.Chapter5.LimitClosedSectionCategories
import LeanFormalizations.Quasicategories.CategoricalEquivalences

open CategoryTheory Limits MonoidalCategory MonoidalClosed SSet
open CartesianMonoidalCategory (fst)
open HigherToposTheory (overMappingSpace overMappingSpaceHomEquiv fullSubcategory
  sectionSpaceRestrictTo categoricalFibrations_sectionSpaceRestrictTo)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

/-- Restriction along a monomorphism is an inner fibration on any full subcategory
of sections. The formula uses the representing family over the base, as in the
forgetful map from left modules to algebra sections in HA §4.2.4. -/
public theorem innerFibration_restrictFullSections
    {A X B : SSet.{u}} {q : X ⟶ B} (hq : SSet.categoricalFibrations q)
    (i : A ⟶ B) [Mono i]
    (P : ObjectProperty (overMappingSpace (Over.mk (𝟙 B)) (Over.mk q)).HomotopyCategory) :
    let S := fullSubcategory _ P
    let fam := (overMappingSpaceHomEquiv (Over.mk (𝟙 B)) (Over.mk q) (S : SSet.{u}) S.ι).val
    ∀ w : ((i ▷ (S : SSet.{u})) ≫ fam) ≫ q = fst _ _ ≫ i,
      InnerFibration ((overMappingSpaceHomEquiv (Over.mk i) (Over.mk q) (S : SSet.{u})).symm
        ⟨(i ▷ (S : SSet.{u})) ≫ fam, w⟩) := by
  intro S fam w
  let R := sectionSpaceRestrictTo q i (Category.comp_id i)
  have hR : categoricalFibrations R :=
    categoricalFibrations_sectionSpaceRestrictTo hq i (Category.comp_id i)
  let : InnerFibration R :=
    ((quasicategoryIsofibrations_iff R).1
      (categoricalFibrations_le_quasicategoryIsofibrations R hR)).1
  have e : (overMappingSpaceHomEquiv (Over.mk i) (Over.mk q) (S : SSet.{u})).symm
      ⟨(i ▷ (S : SSet.{u})) ≫ fam, w⟩ = S.ι ≫ R := by
    apply (overMappingSpaceHomEquiv (Over.mk i) (Over.mk q) _).injective
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext (HigherToposTheory.sectionSpaceHomEquiv_restrictTo q i
      (Category.comp_id i) S.ι).symm
  rw [e]
  exact innerFibration_fullSubcategory_ι_comp (P := P) (p := R)

end HigherAlgebra.Quasicategory
