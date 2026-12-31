module

public import HigherAlgebra.Stable.Generation.CofiberAction
public import HigherToposTheory.Chapter5.YonedaColimitGeneration
public import HigherToposTheory.Chapter5.AdjointCompactObjects
import HigherAlgebra.Stable.Generation.ArrowLifts
import HigherToposTheory.Chapter5.CompactFilteredLifts
import HigherToposTheory.Chapter6.FiniteLimitStableSubcategories
import HigherToposTheory.Chapter6.StronglySaturatedReflections
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# Reduction to the compact stages of one endpoint

Apply a colimit-preserving cofiber functor to each lifted cone of arrows. The
comparison of arrows in the homotopy category allows the presented endpoint to
be merely isomorphic to the apex and the lifted edge to represent the chosen class.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (arrowEndpoint exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable.Generation

variable {C : SSet.{u+1}}

/-- The values of the cofiber functor on all arrows from x to y lie in A. -/
@[expose] public def Accepts (A : ObjectProperty C.HomotopyCategory) (F : Ar C ⟶ C) (x y : C _⦋0⦌) : Prop :=
  ∀ a : Edge x y, A (mk (F.app (op ⦋0⦌) (arr a)))

variable [C.Quasicategory] {A : ObjectProperty C.HomotopyCategory} {F : Ar C ⟶ C}
  (hA : IsStableUnderSmallColimits.{u,u+1} A) (hF : Computes F)
  {K : SSet.{u+1}} [FunctorToTypes.Small.{u} K] {κ : Cardinal.{u}}
  (hK : IsKappaFiltered K κ) (q : simplicialRightCone K ⟶ C) (hq : IsColimitDiagram q)
  {x y : C _⦋0⦌}

include hA hF in
omit [C.Quasicategory] in
private theorem acceptsCone {J : SSet.{u+1}} [FunctorToTypes.Small.{u} J]
    (d : simplicialRightCone J ⟶ Ar C) (hd : IsColimitDiagram d)
    (h : ∀ j : J _⦋0⦌,
      let w := (simplicialRightConeDiagram.app J ≫ d).app (op ⦋0⦌) j
      Accepts A F ((arrowEndpoint C 0).app (op ⦋0⦌) w) ((arrowEndpoint C 1).app (op ⦋0⦌) w)) :
    A (mk (F.app (op ⦋0⦌) (colimitConeApex d))) := by
  have hval (w : (Ar C) _⦋0⦌) : arr (arrowVertexEdge w) = w := by
    obtain ⟨f, rfl⟩ := (functionSpaceVertexEquiv _ C).surjective w
    rw [arr, arrowVertexEdge_functionSpaceVertex, Equiv.symm_apply_apply]
  erw [← colimitConeApex_comp_app, ← app_simplicialRightConeVertex]
  apply isStableUnderSmallColimits_iff.mp hA _ (hF.colim d hd)
  intro j
  have hv := h j (arrowVertexEdge _)
  rw [hval] at hv
  exact hv

include hA hF hK hq in
/-- Reduce the source to the stages of a filtered presentation. -/
public theorem bySource (i : mk (colimitConeApex q) ≅ mk x)
    (hStages : ∀ k : K _⦋0⦌,
      Accepts A F ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k) y) :
    Accepts A F x y := by
  intro a
  obtain ⟨b, hb⟩ := exists_edge_of_homotopyCategory_hom (i.hom ≫ homMk a)
  obtain ⟨J, _, d, hd, ⟨c, hc, hapex⟩, stages⟩ := varySource hK q hq b rfl
  obtain ⟨e⟩ := changeArrow F c a i (Iso.refl _)
    ((Category.comp_id _).trans (hc.trans hb))
  apply hA.mem_of_iso e
  change colimitConeApex d = arr c at hapex
  rw [← hapex]
  apply acceptsCone hA hF d hd
  intro j
  obtain ⟨k, h₀, h₁⟩ := stages j
  dsimp only
  rw [h₀, h₁]
  exact hStages k

include hA hF hK hq in
/-- For a compact source, reduce the target to the stages of a filtered presentation. -/
public theorem byTarget (i : mk (colimitConeApex q) ≅ mk y) (hc : IsKappaCompactObject.{u+1,u,u} κ x)
    (hStages : ∀ k : K _⦋0⦌,
      Accepts A F x ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k)) :
    Accepts A F x y := by
  intro a
  obtain ⟨b, hb⟩ := exists_edge_of_homotopyCategory_hom (homMk a ≫ i.inv)
  obtain ⟨J, _, d, hd, ⟨c, he, hapex⟩, stages⟩ := varyTarget hK q hq b rfl hc
  obtain ⟨e⟩ := changeArrow F c a (Iso.refl _) i (by
    refine Eq.trans ?_ (Category.id_comp _).symm
    erw [he, hb, Category.assoc, i.inv_hom_id]
    exact Category.comp_id _)
  apply hA.mem_of_iso e
  change colimitConeApex d = arr c at hapex
  rw [← hapex]
  apply acceptsCone hA hF d hd
  intro j
  obtain ⟨k, h₀, h₁⟩ := stages j
  dsimp only
  rw [h₀, h₁]
  exact hStages k

end HigherAlgebra.Stable.Generation
