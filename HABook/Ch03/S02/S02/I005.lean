module

public import HASpec.Ch03.S02.S02.I005
import HABook.Ch03.S02.S02.I004
import HigherAlgebra.Operad.CocartesianFibrationCriterion
import HigherToposTheory.Chapter4.DiagramExistenceTransport
import HigherToposTheory.Chapter6.ProductLimits

open CategoryTheory HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory
open Limits Opposite SSet
open HigherToposTheory
open HigherToposTheory.PresentableFibrations (strictFiber)
open scoped Simplicial

universe u

namespace HABook

private abbrev HasShapeLimits (K C : SSet.{u}) : Prop :=
  ∀ d : K ⟶ C, ∃ q : simplicialLeftCone K ⟶ C,
    simplicialLeftConeDiagram.app K ≫ q = d ∧ IsLimitDiagram q

/-- Higher Algebra, Corollary 3.2.2.5, from the product decomposition of
operadic fibers and the pointwise criterion of Corollary 3.2.2.4. -/
public theorem relativeAlgebraLimits : HASpec.relativeAlgebraLimits.{u} := by
  -- HA 2.1.2.12 identifies each strict fiber with the product of its unary fibers.
  have unaryFiberLimits_iff {O C : SSet.{u}} [O.Quasicategory] [C.Quasicategory]
      {r : O ⟶ FinitePointed.nerve.{u}} {p : C ⟶ O}
      (hr : IsInfinityOperad r) (hp : IsCocartesianFibration p)
      (hc : IsInfinityOperad (p ≫ r)) (K : SSet.{u}) :
      (∀ X : O _⦋0⦌, r.app (op ⦋0⦌) X = ComposableArrows.mk₀ (FinitePointed.obj 1) →
        HasShapeLimits K (strictFiber p X)) ↔ ∀ X : O _⦋0⦌, HasShapeLimits K (strictFiber p X) := by
    refine ⟨?_, fun h X _ ↦ h X⟩
    intro h X d
    obtain ⟨N, hN⟩ := ComposableArrows.mk₀_surjective (r.app (op ⦋0⦌) X)
    obtain ⟨X', g, hX', hg⟩ := hr.1.exists_isDirectSum hN
    choose F hF using fun i ↦ exists_isEdgeTransport hp (g i)
    have hEquiv := hr.categoricalEquivalences_lift hp hc hg hF
    have : InnerFibration p :=
      ((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
    let (Y : O _⦋0⦌) : (strictFiber p Y).Quasicategory := quasicategory_strictFiber Y
    let : (∏ᶜ fun i ↦ strictFiber p (X' i)).Quasicategory :=
      quasicategory_pi_of_factors fun _ ↦ inferInstance
    obtain ⟨G, hFG, hGF⟩ := (categoricalEquivalences_iff_exists_inverse (Pi.lift F)).1 hEquiv
    have hG := (categoricalEquivalences_iff_exists_inverse G).2 ⟨Pi.lift F, hGF, hFG⟩
    exact exists_limitDiagram_of_categoricalEquivalence hG d fun z ↦
      exists_isLimitDiagram_pi (fun _ ↦ inferInstance) z fun i ↦ h (X' i) (hX' i) _
  intro O C _ _ r p hr hp
  obtain ⟨ev, hev, hLimits⟩ := relativeAlgebraDiagramLimits.{u} O C r p hr hp
  refine ⟨ev, hev, fun K ↦ ⟨unaryFiberLimits_iff hr hp.1 hp.2 K, ?_⟩⟩
  intro hUnary
  refine ⟨fun d ↦ (hLimits K d (fun X hX ↦ hUnary X hX (d ≫ ev X))).1, ?_⟩
  intro q
  exact (hLimits K (simplicialLeftConeDiagram.app K ≫ q)
    (fun X hX ↦ hUnary X hX _)).2 q rfl

end HABook
