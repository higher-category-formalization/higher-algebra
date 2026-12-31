module

public import HigherAlgebra.FiniteSpaces.Defs
import HigherAlgebra.Excision.Reduction
import HigherAlgebra.FiniteSpaces.Colimits
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter7.ContinuousMapGeometricMorphism
import HigherToposTheory.Chapter7.PointedGroupEMDefinition
import LeanFormalizations.Quasicategories.CylinderMappingFiber

/-!
# Families of pointed finite spaces

For [Higher Algebra, Notation 1.4.2.5](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=141),
a family of pointed spaces lifts to pointed finite spaces precisely when its underlying
spaces are finite. The lift recovers the original family on the nose, including its arrows.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open HigherToposTheory.PointedGroupEMDefinition
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint arrowEndpoint_postcomp
  curry_arrowEndpoint leftCylinderEndpoint)
open scoped Simplicial

universe u

namespace HigherAlgebra.FiniteSpaces

private theorem isFiniteSpace_of_isFinal {x : spaces.{u} _⦋0⦌} (hx : IsFinal _ x) :
    IsFiniteSpace (HomotopyCategory.mk x) := by
  obtain ⟨tx⟩ := ((SimplicialMap.isHFinal_iff_isFinal x).2 hx).isTerminal_homotopyCategory
  obtain ⟨t⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2
    isFinal_onePointSpace.{u}).isTerminal_homotopyCategory
  unfold IsFiniteSpace
  exact ObjectProperty.prop_of_iso _ (t.uniqueUpToIso tx)
    (colimitClosure_app onePointSpaceVertex (stdSimplex.obj₀Equiv.symm 0))

/-- The terminal object of finite spaces is also terminal in spaces. -/
private theorem isFinal_finiteSpaces_ι {x : (finiteSpaces.{u} : SSet.{u+1}) _⦋0⦌}
    (hx : IsFinal _ x) : IsFinal spaces.{u} (finiteSpaces.{u}.ι.app (op ⦋0⦌) x) := by
  have : (finiteSpaces.{u} : SSet.{u+1}).Quasicategory := finiteSpaces_quasicategory
  let t : (finiteSpaces.{u} : SSet.{u+1}) _⦋0⦌ :=
    ⟨_, (mem_fullSubcategory_obj_zero IsFiniteSpace _).2
      (isFiniteSpace_of_isFinal isFinal_onePointSpace)⟩
  have ht : IsFinal _ t := isFinal_of_isFullyFaithful
    (isFullyFaithful_fullSubcategory_ι IsFiniteSpace) (x := t) isFinal_onePointSpace
  have h := Excision.isHFinal_image_iff finiteSpaces.{u}.ι
    ((SimplicialMap.isHFinal_iff_isFinal t).2 ht) ((SimplicialMap.isHFinal_iff_isFinal x).2 hx)
  exact (SimplicialMap.isHFinal_iff_isFinal _).1
    (h.1 ((SimplicialMap.isHFinal_iff_isFinal _).2 isFinal_onePointSpace))

/-- A family of arrows with final sources factors through the pointed objects. -/
private theorem range_le_pointedObjects {K C : SSet.{u}}
    (f : K ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (hf : ∀ k, IsFinal C ((f ≫ arrowEndpoint C 0).app (op ⦋0⦌) k)) :
    Subcomplex.range f ≤ pointedObjects C := by
  rw [pointedObjects_eq_fullSubcategory_isPointedObject]
  exact range_le_fullSubcategory_of_vertices _ f hf

/-- To lift an arrow family to finite spaces it suffices to lift both endpoints. -/
private theorem liftArrowFamily {K : SSet.{u+1}}
    (f : K ⟶ (ihom (Δ[1] : SSet.{u+1})).obj spaces.{u})
    (hf : ∀ i k, IsFiniteSpace (HomotopyCategory.mk
      ((f ≫ arrowEndpoint spaces.{u} i).app (op ⦋0⦌) k))) :
    ∃ g : K ⟶ (ihom (Δ[1] : SSet.{u+1})).obj (finiteSpaces.{u} : SSet.{u+1}),
      g ≫ (ihom (Δ[1] : SSet.{u+1})).map finiteSpaces.{u}.ι = f := by
  have hr : Subcomplex.range (uncurry f) ≤ finiteSpaces.{u} := by
    refine range_le_fullSubcategory_of_vertices IsFiniteSpace _ fun v ↦ ?_
    let i := stdSimplex.obj₀Equiv v.1
    have hv : (leftCylinderEndpoint i K).app (op ⦋0⦌) v.2 = v :=
      Prod.ext (stdSimplex.obj₀Equiv.symm_apply_apply v.1) rfl
    have h := hf i v.2
    rw [← curry_uncurry f, curry_arrowEndpoint] at h
    exact hv ▸ h
  exact ⟨curry (Subcomplex.lift _ hr), by
    rw [← curry_natural_right, Subcomplex.lift_ι, curry_uncurry]⟩

/-- The inclusion on pointed finite spaces is induced by postcomposition on arrows.
A diagram of any shape factors strictly through it if and only if its values have finite
underlying spaces. -/
public theorem exists_pointedFiniteSpaces_inclusion :
    ∃ i : (pointedFiniteSpaces.{u} : SSet.{u+1}) ⟶ (pointedObjects spaces.{u} : SSet.{u+1}),
      i ≫ (pointedObjects spaces.{u}).ι =
        pointedFiniteSpaces.{u}.ι ≫ (ihom (Δ[1] : SSet.{u+1})).map finiteSpaces.{u}.ι ∧
      ∀ (K : SSet.{u+1}) (f : K ⟶ (pointedObjects spaces.{u} : SSet.{u+1})),
        (∃ g : K ⟶ (pointedFiniteSpaces.{u} : SSet.{u+1}), g ≫ i = f) ↔
          ∀ k : K _⦋0⦌, IsFiniteSpace (HomotopyCategory.mk
            ((f ≫ pointedObjectsTarget spaces.{u}).app (op ⦋0⦌) k)) := by
  let a := pointedFiniteSpaces.{u}.ι ≫ (ihom (Δ[1] : SSet.{u+1})).map finiteSpaces.{u}.ι
  have ha : Subcomplex.range a ≤ pointedObjects spaces.{u} := by
    apply range_le_pointedObjects
    dsimp only [a]
    rw [Category.assoc, arrowEndpoint_postcomp]
    exact fun x ↦ isFinal_finiteSpaces_ι (pointedObjects_source_isFinal x)
  let i := Subcomplex.lift a ha
  have hi : i ≫ (pointedObjects spaces.{u}).ι = a := Subcomplex.lift_ι _ _
  refine ⟨i, hi, fun K f ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨g, rfl⟩ k
    rw [Category.assoc, pointedObjectsTarget, ← Category.assoc i, hi]
    dsimp only [a]
    rw [Category.assoc, arrowEndpoint_postcomp]
    exact (mem_fullSubcategory_obj_zero IsFiniteSpace _).1
      (((g ≫ pointedObjectsTarget (finiteSpaces.{u} : SSet.{u+1})).app (op ⦋0⦌) k).property)
  · intro hf
    obtain ⟨g, hg⟩ := liftArrowFamily (f ≫ (pointedObjects spaces.{u}).ι) (by
      intro j k
      fin_cases j
      · exact isFiniteSpace_of_isFinal (pointedObjects_source_isFinal (f.app _ k))
      · exact hf k)
    have hr : Subcomplex.range g ≤ pointedFiniteSpaces.{u} := by
      refine range_le_pointedObjects g fun k ↦
        isFinal_of_isFullyFaithful (isFullyFaithful_fullSubcategory_ι IsFiniteSpace) ?_
      have he := congrArg (fun t ↦ t ≫ arrowEndpoint spaces.{u} 0) hg
      rw [Category.assoc, arrowEndpoint_postcomp, ← Category.assoc] at he
      change IsFinal spaces.{u} (((g ≫ arrowEndpoint (finiteSpaces.{u} : SSet.{u+1}) 0) ≫
        finiteSpaces.{u}.ι).app (op ⦋0⦌) k)
      rw [he]
      exact pointedObjects_source_isFinal (f.app _ k)
    refine ⟨Subcomplex.lift g hr, (cancel_mono (pointedObjects spaces.{u}).ι).1 ?_⟩
    rw [Category.assoc, hi]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (Subcomplex.lift_ι g hr)).trans hg)

end HigherAlgebra.FiniteSpaces
