module

public import HigherToposTheory.Chapter2.InitialSectionEvaluation
public import HigherToposTheory.Chapter5.LimitClosedSectionCategories
public import HigherToposTheory.Chapter5.LocallyCocartesianCriterion
import HigherAlgebra.Fibrations.LocallyCocartesianEdges
import HigherToposTheory.Chapter5.LocalObjectLimits

/-!
# Values of sections

We describe the value of a section of `p : Y ⟶ S` at a vertex and at an edge of `S`.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory
open HigherAlgebra.Quasicategory
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint sectionSpace)
open scoped Simplicial

universe u

namespace HigherAlgebra.Fibrations

variable {Y S : SSet.{u}}

/-- The evaluation of sections at a vertex is given by the evaluation of maps. -/
@[reassoc]
theorem strictFiberSectionEvaluation_fst (p : Y ⟶ S) (s : S _⦋0⦌) :
    strictFiberSectionEvaluation p s ≫ pullback.fst p (SSet.const s) =
      pullback.fst _ _ ≫ evalAtVertex s Y := by
  have h := comp_strictFiberSectionEvaluation_fst p s (𝟙 _)
  rw [Category.id_comp] at h
  rw [h, comp_evalAtVertex]
  exact congrArg (fun k ↦ lift (SSet.const s) (𝟙 _) ≫ uncurry k) (Category.id_comp _)

/-- A section is coCartesian over an edge `e` in the pullback of `p` to `e` exactly if it sends `e`
to a locally coCartesian edge. -/
theorem isCocartesianEdge_sectionEdge_iff (p : Y ⟶ S)
    (σ : (sectionSpace p (𝟙 S)) _⦋0⦌) (e : (Δ[1] : SSet.{u}) ⟶ S) :
    IsCocartesianEdge (pullback.snd p e) (sectionEdge p σ e) ↔
      IsLocallyCocartesianEdge p (e ≫ sectionOfVertex p σ) := by
  have h₁ : sectionEdge p σ e ≫ pullback.fst _ _ =
      e ≫ sectionOfVertex p σ := pullback.lift_fst _ _ _
  have h₂ : sectionEdge p σ e ≫ pullback.snd _ _ = 𝟙 _ := pullback.lift_snd _ _ _
  rw [← h₁, ← isLocallyCocartesianEdge_iff_of_isPullback
    (IsPullback.of_hasPullback p e)]
  exact ⟨fun h ↦ h.isLocallyCocartesianEdge,
    isCocartesianEdge_of_isLocallyCocartesianEdge_of_comp_eq_id _ _ h₂⟩

/-- The map underlying a section, computed in the function space. -/
theorem sectionOfVertex_eq (p : Y ⟶ S)
    (σ : (sectionSpace p (𝟙 S)) _⦋0⦌) :
    sectionOfVertex p σ = (functionSpaceVertexEquiv S Y).symm
      ((pullback.fst ((ihom S).map p) (functionSpaceDiagramPoint (𝟙 S))).app (op ⦋0⦌) σ) := by
  have e : (SSet.yonedaEquiv.symm σ).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) = σ := by
    rw [SSet.yonedaEquiv_symm_zero, SSet.const_app]
    simp
  have h := LocalEquivalences.functionSpaceVertexEquiv_symm_app
    (SSet.yonedaEquiv.symm σ ≫ pullback.fst ((ihom S).map p) (functionSpaceDiagramPoint (𝟙 S)))
    (SSet.stdSimplex.obj₀Equiv.symm 0)
  rw [NatTrans.comp_app, types_comp_apply, e] at h
  exact h.symm

/-- The section given by a member of a family of sections. -/
theorem sectionOfVertex_app (p : Y ⟶ S) {K : SSet.{u}} (a : K ⟶ sectionSpace p (𝟙 S)) (k : K _⦋0⦌) :
    sectionOfVertex p (a.app (op ⦋0⦌) k) =
      lift (𝟙 S) (SSet.const k) ≫ uncurry (a ≫ pullback.fst _ _) :=
  (sectionOfVertex_eq p _).trans
    (LocalEquivalences.functionSpaceVertexEquiv_symm_app (a ≫ pullback.fst _ _) k)

end HigherAlgebra.Fibrations
