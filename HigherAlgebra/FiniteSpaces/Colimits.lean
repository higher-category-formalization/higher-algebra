module

public import HigherAlgebra.FiniteSpaces.Defs
public import HigherAlgebra.PointedObjects.Colimits
public import LeanFormalizations.Quasicategories.InitialObjects
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.SpacesColimitExistence
import HigherToposTheory.Chapter6.LocalMorphismClasses.ShapeHelpers
import HigherToposTheory.Chapter7.ContinuousMapGeometricMorphism
import HigherToposTheory.Chapter7.PointedGroupObjects

/-!
# Finite colimits of finite spaces and pointed finite spaces

A finite indexing simplicial set in the universe of the category of spaces
is degreewise small in the universe of its objects. Thus the finite colimit
closure of the point inherits these colimits from spaces.
-/

public section

open CategoryTheory Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsFinal IsPointed)
open scoped Simplicial

universe u

namespace HigherAlgebra.FiniteSpaces

private theorem spaces_finite_shapes :
    AdmitsColimitsIndexedBy (fun K => K.Finite) spaces.{u} := by
  intro K hK p
  have : FunctorToTypes.Small.{u} K := LocalMorphismClasses.small_of_finite K
  exact exists_colimitDiagram_spaces p

/-- The full subcategory of finite spaces is a quasicategory. -/
theorem finiteSpaces_quasicategory : (finiteSpaces.{u} : SSet.{u+1}).Quasicategory :=
  fullSubcategory_quasicategory IsFiniteSpace

/-- Every finite diagram of finite spaces admits a colimit in finite spaces. -/
theorem admitsFiniteColimits_finiteSpaces :
    AdmitsFiniteColimits (finiteSpaces.{u} : SSet.{u+1}) :=
  fun _ hK => admitsColimitsIndexedBy_colimitClosure spaces_finite_shapes onePointSpaceVertex hK

/-- The inclusion into spaces preserves finite colimits. -/
theorem preservesFiniteColimits_finiteSpaces_ι : PreservesFiniteColimits finiteSpaces.{u}.ι :=
  fun _ hK =>
    preservesColimitsIndexedBy_colimitClosure_ι spaces_finite_shapes onePointSpaceVertex hK

/-- The generating one-point space is final also in the full subcategory. -/
theorem exists_isFinal_finiteSpaces :
    ∃ t, IsFinal (finiteSpaces.{u} : SSet.{u+1}) t := by
  let t := spaces.ofKan onePointSpace.{u}
  have ht : IsFiniteSpace (HomotopyCategory.mk t) :=
    colimitClosure_app onePointSpaceVertex (stdSimplex.obj₀Equiv.symm 0)
  let x : (finiteSpaces.{u} : SSet.{u+1}) _⦋0⦌ :=
    ⟨t, (mem_fullSubcategory_obj_zero IsFiniteSpace t).mpr ht⟩
  exact ⟨x, isFinal_of_isFullyFaithful (isFullyFaithful_fullSubcategory_ι IsFiniteSpace)
    (x := x) isFinal_onePointSpace⟩

/-- The category of pointed finite spaces is a quasicategory. -/
theorem pointedFiniteSpaces_quasicategory :
    (pointedFiniteSpaces.{u} : SSet.{u+1}).Quasicategory := by
  let : (finiteSpaces.{u} : SSet.{u+1}).Quasicategory := finiteSpaces_quasicategory
  exact pointedObjects_quasicategory _

/-- Pointed finite spaces have a zero object. -/
theorem isPointed_pointedFiniteSpaces : IsPointed (pointedFiniteSpaces.{u} : SSet.{u+1}) := by
  let : (finiteSpaces.{u} : SSet.{u+1}).Quasicategory := finiteSpaces_quasicategory
  exact exists_isZeroObject_pointedObjects exists_isFinal_finiteSpaces

/-- Pointed finite spaces admit all finite colimits, including the empty one. -/
theorem admitsFiniteColimits_pointedFiniteSpaces :
    AdmitsFiniteColimits (pointedFiniteSpaces.{u} : SSet.{u+1}) := by
  let : (finiteSpaces.{u} : SSet.{u+1}).Quasicategory := finiteSpaces_quasicategory
  exact PointedObjects.admitsFiniteColimits_pointedObjects exists_isFinal_finiteSpaces
    (((admitsFiniteColimits_iff_hasInitialObject_and_admitsPushouts _).mp
      admitsFiniteColimits_finiteSpaces).2)

end HigherAlgebra.FiniteSpaces
