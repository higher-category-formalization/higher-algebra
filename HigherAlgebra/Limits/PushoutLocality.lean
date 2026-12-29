module

public import HigherToposTheory.Chapter4.PushoutPasting
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
import HigherToposTheory.Chapter1.WeakContractibility
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter6.RepresentedConeLocality
import HigherToposTheory.Chapter6.SaturatedClassCriterion
import HigherToposTheory.Chapter7.ClosedComplementLocality

/-!
# Pushouts of arrows that are inverted by the maps to an object

Let `z` be an object of a quasicategory. An arrow `f : a ⟶ b` is inverted by the maps to `z` if
precomposition with `f` is an equivalence from the space of maps `b ⟶ z` to the space of maps
`a ⟶ z`. We show that this property is stable under pushouts if the quasicategory has all pushouts.
We also show that `f` has the property if both spaces are contractible.

A pushout of `f` is a pushout of arrows, formed from `f` and two identities. The maps to `z` send
this pushout to a limit of arrows between spaces, and a limit of equivalences is an equivalence.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.LocalEquivalences
open HigherToposTheory.StronglySaturatedClasses (squareLeftEdge squareRightEdge)
open LeanFormalizations.Quasicategories (leftMappingSpace leftJoinExtensionsProjection
  rightFibrations_leftJoinExtensionsProjection KanHomotopyCategory)
open SSet (Edge stdSimplex)
open scoped Simplicial

universe u

namespace HigherAlgebra.Limits

/-- A map between contractible Kan complexes is an isomorphism in the homotopy category of
spaces. -/
private theorem isIso_of_isWeaklyContractible {A B : KanHomotopyCategory.{u}} (f : A ⟶ B)
    (hA : IsWeaklyContractible A.obj) (hB : IsWeaklyContractible B.obj) : IsIso f := by
  have := A.isKan
  have := B.isKan
  have : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  obtain ⟨f, rfl⟩ := Quot.exists_rep f
  refine (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse f).2
    ((LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan f).1
      ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).1 ?_))
  refine simplicialGeometricWeakEquivalences.of_postcomp f (stdSimplex.isTerminalObj₀.from _) hB ?_
  rwa [stdSimplex.isTerminalObj₀.hom_ext (f ≫ _) (stdSimplex.isTerminalObj₀.from _)]

variable {C : SSet.{u}} [C.Quasicategory]

/-- An edge `e : a ⟶ b` is inverted by the maps to `z` if the mapping spaces from `a` to `z` and
from `b` to `z` are contractible. -/
theorem isIso_nativePrecomposition_of_isWeaklyContractible {a b z : C _⦋0⦌} (e : Edge a b)
    (ha : IsWeaklyContractible (leftMappingSpace a z))
    (hb : IsWeaklyContractible (leftMappingSpace b z)) :
    IsIso (nativePrecomposition z (SSet.yonedaEquiv.symm e.edge)) := by
  have key {x : C _⦋0⦌} (hx : IsWeaklyContractible (leftMappingSpace x z)) {f : Δ[0] ⟶ C}
      (hf : f = SSet.const x) : IsWeaklyContractible (KanHomotopyCategory.rightVertexFiber
        (leftJoinExtensionsProjection (SSet.const (X := Δ[0]) z))
        (rightFibrations_leftJoinExtensionsProjection _) f).obj := by
    subst hf
    exact (ClosedComplementLocality.isWeaklyContractible_leftMappingSpace_iff_rightMappingSpace
      x z).1 hx
  refine isIso_of_isWeaklyContractible _ (key hb ?_) (key ha ?_)
  · rw [e.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  · rw [e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]

/-- Let `C` have all pushouts. If the edge `00 ⟶ 01` of a pushout square is inverted by the maps to
`z`, then so is the edge `10 ⟶ 11`. -/
theorem _root_.HigherToposTheory.IsPushoutSquare.isIso_nativePrecomposition
    (hC : ∀ p : (Λ[2, 0] : SSet.{u}) ⟶ C, ∃ c : simplicialRightCone (Λ[2, 0] : SSet.{u}) ⟶ C,
      simplicialRightConeDiagram.app _ ≫ c = p ∧ IsColimitDiagram c)
    {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hσ : IsPushoutSquare σ) (z : C _⦋0⦌)
    (h : IsIso (nativePrecomposition z (squareLeftEdge σ))) :
    IsIso (nativePrecomposition z (squareRightEdge σ)) := by
  rw [isIso_nativePrecomposition_iff_representedEdge] at h ⊢
  refine (StronglySaturatedClasses.isStableUnderPushouts_iff_left_right _).1
    ((StronglySaturatedClasses.isStableUnderPushouts_iff_arrowCoherentPushoutSquare
      {f | IsEquivalenceEdge (representedEdge z f)}).2 fun hs ↦
        mem_of_isColimitDiagram_arrowCoherentPushoutSquare (fun q hq hbase ↦ ?_)
          (fun f hf ↦ representedEdge_of_equivalence z hf) hs) σ hσ h
  exact representedEquivalences_apex_of_endpointLimits z q (fun i ↦
    isLimitDiagram_representedCocone z
      ((isColimitDiagram_functorSimplicialSet_iff q fun _ ↦ hC _).1 hq _)) hbase

end HigherAlgebra.Limits
