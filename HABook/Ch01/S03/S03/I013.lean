module

public import HASpec.Ch01.S03.S03.I013
import HigherAlgebra.Projective.RightExactExtension
import Mathlib.CategoryTheory.Abelian.Indization
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.CategoryTheory.Limits.Preserves.Opposites
import Mathlib.CategoryTheory.ObjectProperty.Equivalence
import Mathlib.CategoryTheory.ObjectProperty.Opposite

open CategoryTheory CategoryTheory.Limits HigherAlgebra.ProjectiveObjects Opposite

universe u

namespace HABook

private noncomputable def leftOpEquivalence (C : Type u) [SmallCategory C]
    (P : ObjectProperty (C ⥤ (Type u)ᵒᵖ))
    (Q : ObjectProperty (Cᵒᵖ ⥤ Type u)) [Q.IsClosedUnderIsomorphisms]
    (h : ∀ F, Q F.leftOp ↔ P F) :
    P.FullSubcategoryᵒᵖ ≌ Q.FullSubcategory :=
  P.opEquivalence.symm.trans
    ((Functor.leftOpRightOpEquiv C (Type u)).symm.leftOp.congrFullSubcategory
      (by ext F; exact h F.unop))

variable (A : Type u) [SmallCategory A]

private noncomputable def leftExactOpEquivalence :
    (A ⥤ᵣ (Type u)ᵒᵖ)ᵒᵖ ≌ (Aᵒᵖ ⥤ₗ Type u) :=
  leftOpEquivalence A _ _ fun F ↦ by
    change PreservesFiniteLimits F.leftOp ↔ PreservesFiniteColimits F
    exact ⟨fun _ ↦ preservesFiniteColimits_of_leftOp F,
      fun _ ↦ preservesFiniteLimits_leftOp F⟩

private abbrev productPreserving : ObjectProperty (Aᵒᵖ ⥤ Type u) :=
  fun F ↦ PreservesFiniteProducts F

private noncomputable def productPreservingOpEquivalence :
    (ObjectProperty.FullSubcategory
      (fun F : A ⥤ (Type u)ᵒᵖ ↦ PreservesFiniteCoproducts F))ᵒᵖ ≌
      (productPreserving A).FullSubcategory := by
  letI : (productPreserving A).IsClosedUnderIsomorphisms :=
    ⟨fun e h ↦ by
      let : PreservesFiniteProducts _ := h
      exact ⟨fun n ↦ preservesLimitsOfShape_of_natIso e⟩⟩
  exact leftOpEquivalence A _ _ fun F ↦ by
    change PreservesFiniteProducts F.leftOp ↔ PreservesFiniteCoproducts F
    exact ⟨fun _ ↦ preservesFiniteCoproducts_rightOp F.leftOp,
      fun _ ↦ preservesFiniteProducts_leftOp F⟩

variable [Abelian A]

private noncomputable abbrev restriction :
    Ind A ⥤ (isProjective A).FullSubcategoryᵒᵖ ⥤ Type u :=
  Ind.inclusion A ⋙ (Functor.whiskeringLeft _ _ (Type u)).obj (isProjective A).ι.op

private theorem preservesFiniteProducts_restriction (X : Ind A) :
    PreservesFiniteProducts ((restriction A).obj X) := by
  let : PreservesFiniteLimits ((Ind.inclusion A).obj X) :=
    (isIndObject_iff_preservesFiniteLimits _).mp X.isIndObject_inclusion_obj
  change PreservesFiniteProducts ((isProjective A).ι.op ⋙ (Ind.inclusion A).obj X)
  infer_instance

private theorem restriction_isEquivalence
    (h : (rightExactRestriction A (Type u)ᵒᵖ).IsEquivalence) :
    ((productPreserving _).lift (restriction A) (preservesFiniteProducts_restriction A)).IsEquivalence := by
  have := h
  let e := (Ind.leftExactFunctorEquivalence A).trans
    ((leftExactOpEquivalence A).symm.trans
      (((rightExactRestriction A (Type u)ᵒᵖ).asEquivalence.op).trans
        (productPreservingOpEquivalence (isProjective A).FullSubcategory)))
  change e.functor.IsEquivalence
  infer_instance

end HABook
