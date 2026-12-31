module

public import HigherToposTheory.Chapter4.ColimitMappingSpaceCriterion
public import HigherToposTheory.Chapter5.CompactFilteredLifts
import HigherAlgebra.Quasicategories.SimplexVertices
import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter5.FilteredContractible
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
-- Use pointwise colimit detection for the two ends of an arrow.
import all HigherToposTheory.Chapter5.StronglySaturatedUndercategories
import HigherToposTheory.Chapter6.YonedaPullbackDetection

/-!
# Filtered colimit presentations of arrows, one endpoint at a time

A presentation of the source lifts over a fixed target with the prescribed arrow at
the cone point. For a compact source, a presentation of the target lifts after cofinal
reindexing, with the prescribed class of the arrow in the homotopy category.
-/

open CategoryTheory Limits MonoidalCategory Opposite SSet HigherToposTheory
open HigherAlgebra.Quasicategories
open LeanFormalizations.Quasicategories (arrowEndpoint fixedSourceArrowsInclusion
  fixedSourceArrowsTarget)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable.Generation

variable {C K : SSet.{u+1}} [C.Quasicategory]

variable [FunctorToTypes.Small.{u} K] {κ : Cardinal.{u}}
  (hK : IsKappaFiltered K κ) (q : simplicialRightCone K ⟶ C) (hq : IsColimitDiagram q)
  {x y : C _⦋0⦌} (a : Edge x y)

include hK hq in
/-- Vary the source and keep the target constant. -/
public theorem varySource (hx : colimitConeApex q = x) :
    ∃ (J : SSet.{u+1}) (_ : FunctorToTypes.Small.{u} J)
      (d : simplicialRightCone J ⟶ (ihom (Δ[1] : SSet.{u+1})).obj C),
      IsColimitDiagram d ∧
      (∃ a' : Edge x y, homMk a' = homMk a ∧
        colimitConeApex d = functionSpaceVertexEquiv _ C (SSet.yonedaEquiv.symm a'.edge)) ∧
      ∀ j : J _⦋0⦌, ∃ k : K _⦋0⦌,
        let w := (simplicialRightConeDiagram.app J ≫ d).app (op ⦋0⦌) j
        let z := (simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k
        (arrowEndpoint C 0).app (op ⦋0⦌) w = z ∧ (arrowEndpoint C 1).app (op ⦋0⦌) w = y := by
  let v := functionSpaceVertexEquiv _ C (SSet.yonedaEquiv.symm a.edge)
  let p : (Δ[0] : SSet.{u+1}) ⟶ C := SSet.const y
  let b : (Δ[0] : SSet.{u+1}) ⟶ fixedTargetArrowFiber p :=
    pullback.lift (SSet.const v) (𝟙 _) (by
      rw [SSet.const_comp, Category.id_comp]
      exact congrArg SSet.const ((evalAtVertex_app_functionSpaceVertexEquiv _
        (stdSimplex.obj₀Equiv.symm 1)).trans (edge_app_one a)))
  let i := pullback.fst (arrowEndpoint C 1) p
  have hb : b ≫ i = SSet.const v := pullback.lift_fst _ _ _
  have hs : b ≫ fixedTargetSource p = simplicialRightConePoint.app K ≫ q := by
    change b ≫ i ≫ arrowEndpoint C 0 = _
    rw [← Category.assoc, hb, SSet.const_comp]
    refine Eq.trans ?_ (colimitConeApex_const q)
    rw [hx]
    exact congrArg SSet.const ((evalAtVertex_app_functionSpaceVertexEquiv _
      (stdSimplex.obj₀Equiv.symm 0)).trans (edge_app_zero a))
  obtain ⟨Q, hQ, hQ'⟩ := exists_fixedTargetArrowFiber_cone p b q hs
  let d := Q ≫ i
  have h₀ : d ≫ arrowEndpoint C 0 = q := (Category.assoc _ _ _).trans hQ'
  have h₁ : d ≫ arrowEndpoint C 1 = SSet.const y := by
    unfold d i
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact SSet.comp_const _ _
  refine ⟨K, inferInstance, d, ?_,
    ⟨a, rfl, ?_⟩, fun j ↦ ⟨j, ?_, ?_⟩⟩
  · apply LocalEquivalences.colimit_of_arrowEndpoints
    intro j
    fin_cases j
    · erw [h₀]
      exact hq
    · erw [h₁]
      exact isColimitDiagram_const_of_isWeaklyContractible hK.isWeaklyContractible _
  · change SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ Q ≫ i) = v
    rw [← Category.assoc, hQ, hb, SSet.yonedaEquiv_const]
  · rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, Category.assoc, h₀]
  · rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, Category.assoc, h₁,
      SSet.comp_const, constMap_app_vertex]

include hK hq in
/-- Vary the target along a cofinal diagram and keep the compact source constant. -/
public theorem varyTarget (hy : colimitConeApex q = y) (hc : IsKappaCompactObject.{u+1,u,u} κ x) :
    ∃ (J : SSet.{u+1}) (_ : FunctorToTypes.Small.{u} J)
      (d : simplicialRightCone J ⟶ (ihom (Δ[1] : SSet.{u+1})).obj C),
      IsColimitDiagram d ∧
      (∃ a' : Edge x y, homMk a' = homMk a ∧
        colimitConeApex d = functionSpaceVertexEquiv _ C (SSet.yonedaEquiv.symm a'.edge)) ∧
      ∀ j : J _⦋0⦌, ∃ k : K _⦋0⦌,
        let w := (simplicialRightConeDiagram.app J ≫ d).app (op ⦋0⦌) j
        let z := (simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k
        (arrowEndpoint C 0).app (op ⦋0⦌) w = x ∧ (arrowEndpoint C 1).app (op ⦋0⦌) w = z := by
  have ht : simplicialRightConePoint.app K ≫ q = SSet.const y :=
    (colimitConeApex_const q).symm.trans (congrArg SSet.const hy)
  obtain ⟨J, _, hJ, r, hr, Φ, a', hΦ, he, ha'⟩ :=
    hc.exists_fixedSourceArrows_lift hK q hq ht a
  let d := Φ ≫ fixedSourceArrowsInclusion x
  have h₀ : d ≫ arrowEndpoint C 0 = SSet.const x := by
    unfold d
    rw [Category.assoc, fixedSourceArrowsInclusion_comp_arrowEndpoint, SSet.comp_const]
  have h₁ : d ≫ arrowEndpoint C 1 = simplicialRightConeFunctor.map r ≫ q :=
    (Category.assoc _ _ _).trans hΦ
  refine ⟨J, inferInstance, d, ?_,
    ⟨a', ha', ?_⟩, fun j ↦ ⟨r.app (op ⦋0⦌) j, ?_, ?_⟩⟩
  · apply LocalEquivalences.colimit_of_arrowEndpoints
    intro j
    fin_cases j
    · erw [h₀]
      exact isColimitDiagram_const_of_isWeaklyContractible hJ.isWeaklyContractible _
    · erw [h₁]
      exact (hr.isColimitDiagram_reindex_iff q).mpr hq
  · refine (SSet.yonedaEquiv_comp (simplicialRightConePoint.app J) d).trans ?_
    change a'.edge = (arrowVertexEdge (d.app (op ⦋0⦌) (simplicialRightConeVertex J))).edge at he
    obtain ⟨f, hf⟩ := (functionSpaceVertexEquiv _ C).surjective
      (d.app (op ⦋0⦌) (simplicialRightConeVertex J))
    rw [← hf, arrowVertexEdge_functionSpaceVertex] at he
    rw [he, Equiv.symm_apply_apply]
    exact hf.symm
  · rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, Category.assoc, h₀,
      SSet.comp_const, constMap_app_vertex]
  · rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, Category.assoc, h₁,
      ← Category.assoc, ← simplicialRightConeDiagram.naturality, Category.assoc]
    rfl

end HigherAlgebra.Stable.Generation
