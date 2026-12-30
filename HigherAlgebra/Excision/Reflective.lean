module

public import HigherAlgebra.Excision.Defs
public import HigherToposTheory.Chapter5.StronglyReflectiveSubcategories
import HigherToposTheory.Chapter4.FiniteProductDiagrams
import HigherToposTheory.Chapter5.PresentableFunctorQuasicategories
import all HigherToposTheory.Chapter5.LocallySmallQuasicategories

/-!
# Reflective subcategories defined by cone conditions

Restriction along a cone has a left adjoint given by left Kan extension.
Pull back the strongly reflective subcategory of limit cones along each
restriction, then intersect over the specified small family. This applies
both to empty cones at final objects and to cospan cones of pushout squares.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open HigherToposTheory.PresentableSectionLocalization (IsStronglyReflectiveSubcategory)
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u v

namespace HigherAlgebra

variable {C D : SSet.{u + 1}} [hC : FunctorToTypes.Small.{u} C] [D.Quasicategory]
  (hD : IsPresentableQuasicategory.{u, u + 1} D)

include hD in
/-- Functors carrying a small family of cones to limit cones form a strongly
reflective full subcategory. The shapes can vary with the index. -/
theorem Localization.isStronglyReflective_of_coneTests {I : Type v} [Small.{u} I]
    (K : I → SSet.{u + 1}) (hK : ∀ i, FunctorToTypes.Small.{u} (K i))
    (c : ∀ i, simplicialJoin (Δ[0] : SSet.{u + 1}) (K i) ⟶ C)
    (P : ObjectProperty ((ihom C).obj D).HomotopyCategory)
    (hP : ∀ F : C ⟶ D, P (SSet.HomotopyCategory.mk (functionSpaceVertexEquiv C D F)) ↔
      ∀ i, IsLimitDiagram (c i ≫ F)) :
    IsStronglyReflectiveSubcategory.{u, u + 1} P := by
  let T (i : I) := (limitConeObjects (K i) D).inverseImage
    (SSet.mapHomotopyCategory ((pre (c i)).app D))
  have he : P = fun X => ∀ i, T i X := by
    funext X
    induction X using SSet.HomotopyCategory.rec with
    | mk x =>
      obtain ⟨F, rfl⟩ := (functionSpaceVertexEquiv C D).surjective x
      apply propext
      refine (hP F).trans (forall_congr' fun i => ?_)
      change _ ↔ IsLimitDiagram ((functionSpaceVertexEquiv _ D).symm
        (((pre (c i)).app D).app (op ⦋0⦌) (functionSpaceVertexEquiv C D F)))
      rw [functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply]
  rw [he]
  refine IsStronglyReflectiveSubcategory.iInf hD.functorQuasicategory T fun i => ?_
  have := hK i
  -- The size lemmas for joins, tensors and simplices are private in the pinned HTT library.
  have := smallJoin (smallStdSimplex 0) (hK i)
  have := functorSimplicialSet_quasicategory C D
  have := functorSimplicialSet_quasicategory (simplicialJoin (Δ[0] : SSet.{u + 1}) (K i)) D
  obtain ⟨L, hL⟩ := SmallSetLocality.exists_leftKanExtension_leftAdjoint_of_admitsSmallColimits
    (c i) hD.2
  exact IsStronglyReflectiveSubcategory.inverseImage_rightAdjoint hD.functorQuasicategory
    hD.functorQuasicategory hL (isStronglyReflectiveSubcategory_limitConeObjects hD)

namespace Excision

open CategoryTheory.Limits (initial initialIsInitial)

include hD in
/-- Reduced functors into a presentable target form a strongly reflective subcategory.
Each final vertex specifies a cone on the empty diagram. -/
theorem isStronglyReflective_reduced :
    IsStronglyReflectiveSubcategory.{u, u + 1} (C := (ihom C).obj D) fun X =>
      IsReduced ((functionSpaceVertexEquiv C D).symm (SSet.HomotopyCategory.objEquiv X)) := by
  let I := {x : C _⦋0⦌ // IsFinal C x}
  have := hC (op ⦋0⦌)
  have : Small.{u} I := inferInstanceAs (Small.{u} {x : C _⦋0⦌ // IsFinal C x})
  have h₀ : FunctorToTypes.Small.{u} (⊥_ SSet.{u + 1}) := by
    intro n
    let E : SSet.{u + 1} := (Functor.const _).obj PEmpty
    have : IsEmpty ((⊥_ SSet.{u + 1}).obj n) := ⟨fun x => PEmpty.elim ((initial.to E).app n x)⟩
    infer_instance
  refine Localization.isStronglyReflective_of_coneTests hD (fun _ : I => ⊥_ SSet.{u + 1})
    (fun _ => h₀) (fun x => SSet.const x.val) _ ?_
  intro F
  change IsReduced ((functionSpaceVertexEquiv C D).symm (functionSpaceVertexEquiv C D F)) ↔ _
  rw [Equiv.symm_apply_apply]
  have test (x : I) : IsLimitDiagram
      ((SSet.const x.val : simplicialJoin (Δ[0] : SSet.{u + 1}) (⊥_ SSet.{u + 1}) ⟶ C) ≫ F) ↔
      IsFinal D (F.app (op ⦋0⦌) x.val) := by
    rw [SSet.const_comp, isLimitDiagram_iff_isFinal_of_isInitial
      (K := ⊥_ SSet.{u + 1}) initialIsInitial, SSet.comp_const, SSet.yonedaEquiv_const]
  exact ⟨fun h x => (test x).mpr (h _ x.property),
    fun h x hx => (test ⟨x, hx⟩).mp (h ⟨x, hx⟩)⟩

private theorem small_squares : Small.{u} ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ C) := by
  let S := (Δ[1] : SSet.{u + 1}) ⊗ Δ[1]
  have hs : FunctorToTypes.Small.{u} S := smallTensor (smallStdSimplex 1) (smallStdSimplex 1)
  have (n : SimplexCategoryᵒᵖ) := hs n
  have (n : SimplexCategoryᵒᵖ) := hC n
  refine small_of_injective (f := fun (f : S ⟶ C) (n : SimplexCategoryᵒᵖ) (x : S.obj n) =>
    f.app n x) ?_
  intro f g e
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  exact fun x => congrFun (congrFun e n) x

include hD in
/-- Excisive functors into a presentable target form a strongly reflective subcategory.
Each pushout square specifies a cone on a cospan. -/
theorem isStronglyReflective_excisive :
    IsStronglyReflectiveSubcategory.{u, u + 1} (C := (ihom C).obj D) fun X =>
      IsExcisive ((functionSpaceVertexEquiv C D).symm (SSet.HomotopyCategory.objEquiv X)) := by
  let I := {σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ C // IsPushoutSquare σ}
  have := small_squares (C := C)
  have : Small.{u} I := by
    unfold I
    infer_instance
  have hK : FunctorToTypes.Small.{u} (Λ[2, 2] : SSet.{u + 1}) := by
    intro n
    have := smallStdSimplex.{u, u + 1} 2 n
    exact small_of_injective (f := fun x => x.val) Subtype.val_injective
  refine Localization.isStronglyReflective_of_coneTests hD (fun _ : I => Λ[2, 2])
    (fun _ => hK) (fun σ => horn22LeftConeIsoSquare.hom ≫ σ.val) _ ?_
  intro F
  change IsExcisive ((functionSpaceVertexEquiv C D).symm (functionSpaceVertexEquiv C D F)) ↔ _
  rw [Equiv.symm_apply_apply]
  constructor
  · intro h σ
    have hs := h _ σ.property
    rwa [IsPullbackSquare, ← Category.assoc] at hs
  · intro h σ hσ
    rw [IsPullbackSquare, ← Category.assoc]
    exact h ⟨σ, hσ⟩

include hD in
/-- The two conditions together still define a strongly reflective subcategory. -/
theorem isStronglyReflective_reducedExcisive :
    IsStronglyReflectiveSubcategory.{u, u + 1} (C := (ihom C).obj D) fun X =>
      let F := (functionSpaceVertexEquiv C D).symm (SSet.HomotopyCategory.objEquiv X)
      IsExcisive F ∧ IsReduced F := by
  let T (b : Bool) : ObjectProperty ((ihom C).obj D).HomotopyCategory := fun X =>
    let F := (functionSpaceVertexEquiv C D).symm (SSet.HomotopyCategory.objEquiv X)
    if b then IsReduced F else IsExcisive F
  have hT (b : Bool) : IsStronglyReflectiveSubcategory.{u, u + 1} (T b) := by
    cases b
    · exact isStronglyReflective_excisive hD
    · exact isStronglyReflective_reduced hD
  have e : (fun X => ∀ b, T b X) = fun X => T false X ∧ T true X := by
    funext X
    exact propext Bool.forall_bool
  have h := IsStronglyReflectiveSubcategory.iInf hD.functorQuasicategory T hT
  rw [e] at h
  exact h

end Excision

end HigherAlgebra
