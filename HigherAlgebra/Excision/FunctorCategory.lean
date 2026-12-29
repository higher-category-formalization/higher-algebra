module

public import HigherAlgebra.Excision.Defs
public import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
public import HigherToposTheory.Chapter6.SmallLimitReduction
public import HigherToposTheory.Chapter7.CoefficientSheafIntersection
import HigherToposTheory.Chapter4.FiniteProductDiagrams
import HigherToposTheory.Chapter6.FunctorFamilies

/-!
# Reduced excisive functors into a functor category

Excision and reduction can be checked after evaluation at every parameter.
Consequently the exchange of variables restricts to an isomorphism of the
corresponding simplicial sets, including when the parameter is empty.
-/

public section

open CategoryTheory Limits MonoidalClosed Opposite SSet HigherToposTheory
open HigherToposTheory.CoefficientSheafIntersection
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

namespace HigherAlgebra.Excision

variable {A K C : SSet.{u}} [C.Quasicategory]

/-- Evaluate the images of pushout squares at each vertex of the parameter. -/
theorem isExcisive_iff_evalAtVertex (hp : AdmitsPullbacks C)
    (F : A ⟶ (ihom K).obj C) :
    IsExcisive F ↔ ∀ k : K _⦋0⦌, IsExcisive (F ≫ evalAtVertex k C) := by
  constructor
  · intro h k σ hσ
    exact (isLimitDiagram_functor_iff (horn22LeftConeIsoSquare.hom ≫ σ ≫ F)
      (fun _ => hp _)).mp (h σ hσ) k
  · intro h σ hσ
    exact SliceClassification.isPullbackSquare_functor_of_pointwise fun k => h k σ hσ

/-- The final-object test for reduction is pointwise. -/
theorem isReduced_iff_evalAtVertex (ht : ∃ t, IsFinal C t)
    (F : A ⟶ (ihom K).obj C) :
    IsReduced F ↔ ∀ k : K _⦋0⦌, IsReduced (F ≫ evalAtVertex k C) := by
  constructor
  · intro h k a ha
    obtain ⟨t, ht⟩ := ht
    let E : SSet.{u} := ⊥_ SSet.{u}
    let q := SSet.const (X := simplicialJoin (Δ[0] : SSet.{u}) E) (F.app (op ⦋0⦌) a)
    have hq : IsLimitDiagram q := by
      rw [isLimitDiagram_iff_isFinal_of_isInitial (K := E) initialIsInitial]
      simpa only [q, comp_const, yonedaEquiv_const] using h a ha
    have hv : IsLimitDiagram (q ≫ evalAtVertex k C) := by
      refine (isLimitDiagram_functor_iff q (fun _ => ?_)).mp hq k
      refine ⟨SSet.const t, initial.hom_ext _ _, ?_⟩
      apply (isLimitDiagram_iff_isFinal_of_isInitial (K := E) initialIsInitial
        (SSet.const t)).mpr
      rwa [comp_const, yonedaEquiv_const]
    rw [isLimitDiagram_iff_isFinal_of_isInitial (K := E) initialIsInitial] at hv
    unfold q at hv
    rw [const_comp, comp_const, yonedaEquiv_const] at hv
    exact hv
  · intro h a ha
    exact SliceClassification.isFinal_functor_of_pointwise fun k => h k a ha

variable (A K) (ht : ∃ t, IsFinal C t) (hp : AdmitsPullbacks C)

include ht hp in
/-- Swapping variables takes the full subcategory of reduced excisive
functors onto the simplicial image of diagrams of reduced excisive functors. -/
theorem range_reducedExcisiveFunctors_swap :
    Subcomplex.range ((reducedExcisiveFunctors A ((ihom K).obj C)).ι ≫
      (functorSwapIso A K C).hom) =
    Subcomplex.range ((ihom K).map (reducedExcisiveFunctors A C).ι) := by
  let P (D : SSet.{u}) : ObjectProperty ((ihom A).obj D).HomotopyCategory :=
    fun x =>
      let F := (functionSpaceVertexEquiv A D).symm (HomotopyCategory.objEquiv x)
      IsExcisive F ∧ IsReduced F
  have full (D : SSet.{u}) :
      reducedExcisiveFunctors A D = fullSubcategory _ (P D) := by
    ext n σ
    exact forall_and.symm
  -- Pull the image of K-diagrams back along the ambient swap.
  rw [full C, full ((ihom K).obj C), range_ihom_map_fullSubcategory_ι_eq,
    ← Subcomplex.image_eq_range]
  let e := functorSwapIso A K C
  suffices h : fullSubcategory _ (P ((ihom K).obj C)) =
      (coefficientDiagrams K _ (P C)).preimage e.hom by
    rw [h]
    exact Subcomplex.preimage_image_of_isIso _ _
  have test (D : SSet.{u}) (F : A ⟶ D) :
      P D (HomotopyCategory.mk (functionSpaceVertexEquiv A D F)) ↔
        IsExcisive F ∧ IsReduced F := by
    change IsExcisive ((functionSpaceVertexEquiv A D).symm (functionSpaceVertexEquiv A D F)) ∧
      IsReduced ((functionSpaceVertexEquiv A D).symm (functionSpaceVertexEquiv A D F)) ↔ _
    rw [Equiv.symm_apply_apply]
  have vertex (x : ((ihom A).obj ((ihom K).obj C)) _⦋0⦌) :
      P ((ihom K).obj C) (HomotopyCategory.mk x) ↔
        coefficientDiagramObjects K _ (P C) (HomotopyCategory.mk (e.hom.app (op ⦋0⦌) x)) := by
    obtain ⟨F, rfl⟩ := (functionSpaceVertexEquiv _ _).surjective x
    rw [test, isExcisive_iff_evalAtVertex hp, isReduced_iff_evalAtVertex ht,
      ← forall_and]
    apply forall_congr'
    intro k
    have hk := functorSwapIso_hom_vertex_eval F k
    change _ ↔ P C (HomotopyCategory.mk (((functionSpaceVertexEquiv K _).symm
      ((functorSwapIso A K C).hom.app (op ⦋0⦌) (functionSpaceVertexEquiv A _ F))).app (op ⦋0⦌) k))
    rw [hk, test]
  -- Both sides test all vertices of a simplex, and the swap is simplicial.
  ext n σ
  rw [mem_fullSubcategory_obj]
  apply forall_congr'
  intro v
  rw [← e.hom.naturality_apply v.op σ]
  exact vertex _

/-- Reduced excisive functors into a functor category are canonically
isomorphic to diagrams of reduced excisive functors. -/
noncomputable def reducedExcisiveFunctorCategoryIso (ht : ∃ t, IsFinal C t)
    (hp : AdmitsPullbacks C) :
    (reducedExcisiveFunctors A ((ihom K).obj C) : SSet.{u}) ≅
      (ihom K).obj (reducedExcisiveFunctors A C : SSet.{u}) := by
  let j := (ihom K).map (reducedExcisiveFunctors A C).ι
  let : Mono j := mono_ihom_map _ _
  exact asIso (Subcomplex.toRange ((reducedExcisiveFunctors A ((ihom K).obj C)).ι ≫
    (functorSwapIso A K C).hom)) ≪≫
    Subcomplex.eqToIso (range_reducedExcisiveFunctors_swap A K ht hp) ≪≫
    (asIso (Subcomplex.toRange j)).symm

/-- On the ambient functor categories the comparison is the exchange of variables. -/
theorem reducedExcisiveFunctorCategoryIso_hom_ι :
    (reducedExcisiveFunctorCategoryIso A K ht hp).hom ≫
      (ihom K).map (reducedExcisiveFunctors A C).ι =
    (reducedExcisiveFunctors A ((ihom K).obj C)).ι ≫ (functorSwapIso A K C).hom := by
  let j := (ihom K).map (reducedExcisiveFunctors A C).ι
  let : Mono j := mono_ihom_map _ _
  have h : (asIso (Subcomplex.toRange j)).inv ≫ j = (Subcomplex.range j).ι := by
    exact (asIso (Subcomplex.toRange j)).inv_comp_eq.mpr (Subcomplex.toRange_ι j).symm
  unfold reducedExcisiveFunctorCategoryIso
  rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Category.assoc, Category.assoc, h]
  rfl

/-- Evaluation of the resulting diagram at a parameter is postcomposition
by evaluation at that parameter. -/
theorem reducedExcisiveFunctorCategoryIso_hom_evalAtVertex (k : K _⦋0⦌) :
    (reducedExcisiveFunctorCategoryIso A K ht hp).hom ≫
      evalAtVertex k (reducedExcisiveFunctors A C : SSet.{u}) ≫ (reducedExcisiveFunctors A C).ι =
    (reducedExcisiveFunctors A ((ihom K).obj C)).ι ≫ (ihom A).map (evalAtVertex k C) := by
  rw [← ihom_map_comp_evalAtVertex, ← Category.assoc,
    reducedExcisiveFunctorCategoryIso_hom_ι, Category.assoc, functorSwapIso_hom_evalAtVertex]

end HigherAlgebra.Excision
