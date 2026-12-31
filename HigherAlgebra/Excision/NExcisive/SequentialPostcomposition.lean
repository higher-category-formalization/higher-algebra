module

public import HigherAlgebra.Excision.NExcisive.ApproximationTower
import HigherAlgebra.Excision.NExcisive.ApproximationPostcomposition
import HigherAlgebra.Quasicategories.Triangles
import HigherAlgebra.Quasicategory.LocalizationHorns
import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms

/-!
# Postcomposition of n-excisive equivalences

We prove a one-variable comparison for
[HA 6.2.1.20](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=1079)
for all functors and arbitrary degree. Approximate the two endpoints of an arrow by
sequential towers. An arrow inverted by all n-excisive functors induces an equivalence between
the two approximations. After postcomposition the two comparison maps are still inverted by
all n-excisive test functors, so the same holds for the original arrow.
-/

public section

open CategoryTheory MonoidalClosed Opposite SSet HigherToposTheory
open HigherAlgebra.Limits HigherAlgebra.Localization HigherAlgebra.Quasicategories
open HigherAlgebra.Quasicategory (arrowsInvertedBy_twoOfThree
  mem_arrowsInvertedBy_of_isEquivalenceEdge)
open HigherToposTheory.LocalEquivalences (representedEdge)
open HigherToposTheory.UniversalToposSheafMorphisms (IsEquivalenceEdge.comp_functor)
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

namespace HigherAlgebra.Excision

/-- To preserve the arrows inverted by a class of objects, it suffices to preserve one
localization arrow out of each object. -/
private theorem mem_arrowsInvertedBy_of_comparisons
    {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (P : ObjectProperty X.HomotopyCategory) (Q : ObjectProperty Y.HomotopyCategory) (H : X ⟶ Y)
    (h : ∀ x : X _⦋0⦌, ∃ (x' : X _⦋0⦌) (a : (Δ[1] : SSet.{u}) ⟶ X),
      IsArrow a x x' ∧ P (.mk x') ∧ a ∈ arrowsInvertedBy P ∧ a ≫ H ∈ arrowsInvertedBy Q)
    {e : (Δ[1] : SSet.{u}) ⟶ X} (he : e ∈ arrowsInvertedBy P) :
    e ≫ H ∈ arrowsInvertedBy Q := by
  let x := e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  let y := e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)
  have he' : IsArrow e x y := ⟨rfl, rfl⟩
  obtain ⟨x', a, ha, hx', haP, haQ⟩ := h x
  obtain ⟨y', b, hb, hy', hbP, hbQ⟩ := h y
  -- Factor the composite of e and b through a to compare the local objects.
  obtain ⟨c, hc, t⟩ := exists_isTriangle he' hb
  obtain ⟨d, hd, s⟩ := exists_isTriangle_of_isEquivalenceEdge_representedEdge ha hc (haP y' hy')
  obtain ⟨σ, h₂, h₀, h₁⟩ := t
  obtain ⟨τ, h₂', h₀', h₁'⟩ := s
  have hσ := arrowsInvertedBy_twoOfThree P σ
  have hτ := arrowsInvertedBy_twoOfThree P τ
  rw [h₂, h₀, h₁] at hσ
  rw [h₂', h₀', h₁'] at hτ
  have hdP := hτ.2.1 haP (hσ.1 he hbP)
  have hd' := isEquivalenceEdge_of_representedEdge hd (hdP x' hx') (hdP y' hy')
  -- In the image of the same square we can now cancel the comparison at y.
  have hdQ := mem_arrowsInvertedBy_of_isEquivalenceEdge Q (IsEquivalenceEdge.comp_functor hd' H)
  have hσ' := arrowsInvertedBy_twoOfThree Q (σ ≫ H)
  have hτ' := arrowsInvertedBy_twoOfThree Q (τ ≫ H)
  simp only [← Category.assoc, h₂, h₀, h₁] at hσ'
  simp only [← Category.assoc, h₂', h₀', h₁'] at hτ'
  exact hσ'.2.2 hbQ (hτ'.1 haQ hdQ)

/-- Postcomposition by a functor preserving sequential colimits takes every n-excisive
equivalence to an n-excisive equivalence. We test inversion on mapping spaces into n-excisive
functors, so the target of postcomposition need not admit an excisive reflector. -/
theorem isEquivalenceEdge_postcomp_of_nExcisiveEquivalence
    {C D D' : SSet.{u}} [C.Quasicategory] [D.Quasicategory] [D'.Quasicategory]
    (hC : AdmitsFiniteColimits C) (ht : ∃ t : C _⦋0⦌, IsFinal C t) (hD : IsDifferentiable D)
    {g : D ⟶ D'} (hg : ∀ q : simplicialRightCone (nerve (ULift.{u} ℕ)) ⟶ D,
      IsColimitDiagram q → IsColimitDiagram (q ≫ g))
    {n : ℕ} {e : (Δ[1] : SSet.{u}) ⟶ (ihom C).obj D}
    (he : ∀ F : C ⟶ D, IsNExcisive n F →
      IsEquivalenceEdge (representedEdge (functionSpaceVertexEquiv C D F) e))
    {G : C ⟶ D'} (hG : IsNExcisive n G) :
    IsEquivalenceEdge (representedEdge (functionSpaceVertexEquiv C D' G)
      (e ≫ (ihom C).map g)) := by
  have : ((ihom C).obj D).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : ((ihom C).obj D').Quasicategory := functorSimplicialSet_quasicategory _ _
  let P (B : SSet.{u}) : ObjectProperty ((ihom C).obj B).HomotopyCategory := fun x ↦
    IsNExcisive n ((functionSpaceVertexEquiv C B).symm (HomotopyCategory.objEquiv x))
  refine mem_arrowsInvertedBy_of_comparisons (P D) (P D') ((ihom C).map g) ?_
    (e := e) ?_ (functionSpaceVertexEquiv C D' G) ?_
  · obtain ⟨t, ht⟩ := ht
    obtain ⟨J, hJ⟩ := exists_isJoinCube (S := ULift.{u} (Fin (n + 1))) hC ht
    intro x
    obtain ⟨X, hX, h₀⟩ := hJ.exists_isApproximationTower hD.1 hD.2.1
      ((functionSpaceVertexEquiv C D).symm x)
    rw [Equiv.apply_symm_apply] at h₀
    refine ⟨X.app _ (nerveVertex ⊤), nerveLEEdge (le_top : stage 0 ≤ ⊤) ≫ X, ?_,
      hX.isCubeExcisive hJ hD, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · rw [← h₀]
      exact (isArrow_nerveLEEdge _).map X
    · have h := hX.isEquivalenceEdge_representedEdge hJ hD.1
        (G := (functionSpaceVertexEquiv C D).symm z) hz
      rwa [Equiv.apply_symm_apply] at h
    · have h := hX.isEquivalenceEdge_representedEdge_postcomp hJ hD.1 hg
        (G := (functionSpaceVertexEquiv C D').symm z) hz
      rwa [Equiv.apply_symm_apply] at h
  · intro z hz
    have h := he ((functionSpaceVertexEquiv C D).symm z) hz
    rwa [Equiv.apply_symm_apply] at h
  · change IsNExcisive n ((functionSpaceVertexEquiv C D').symm (functionSpaceVertexEquiv C D' G))
    rwa [Equiv.symm_apply_apply]

end HigherAlgebra.Excision
