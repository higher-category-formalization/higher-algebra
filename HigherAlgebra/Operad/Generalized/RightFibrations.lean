module

public import HigherAlgebra.Operad.Generalized.PullbackFibers
public import HigherAlgebra.Operad.OperadMap
public import HigherToposTheory.Chapter2.CartesianFibrations
import HigherAlgebra.BrownRepresentability.SliceSquares
import HigherAlgebra.Operad.InertEdge
import HigherAlgebra.Operad.OperadMapLifts
import HigherAlgebra.Quasicategories.LocalizationMorphisms
import HigherAlgebra.Quasicategory.RelativeLimit
import HigherToposTheory.Chapter4.LeftFibrationRelativeColimits
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter5.RightFibrationPresheaves
import HigherToposTheory.Chapter7.PostnikovDiagonalTower
import LeanFormalizations.Quasicategories.ArrowHomotopyFull

/-!
# Right fibrations over generalized ∞-operads

Let `q : X ⟶ N(Fin∗)` be a generalized ∞-operad and let `r : E ⟶ X` be a right fibration. Suppose
that each coCartesian lift of an inert morphism can be chosen such that it lifts to a coCartesian
edge of `E` with a given source. Then `r ≫ q` is a generalized ∞-operad
(`IsGeneralizedOperad.comp_of_isRightFibration`).

The proof uses two facts on right fibrations. Every cone on a weakly contractible simplicial set is
a limit relative to a right fibration (`isRelativeLimitDiagram_of_isRightFibration`). A commutative
square in `X` lifts to `E` if its right and bottom edges are given in `E`.
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory Limits MonoidalCategory Opposite SSet
open HigherToposTheory (IsCocartesianEdge IsRightFibration IsWeaklyContractible
  nerveEdge isRightFibration_iff_isCartesianFibration_and_isCartesianEdge simplicialLeftCone)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open HigherAlgebra.BrownRepresentability (exists_edge_of_comp_eq)
open HigherAlgebra.Quasicategories (exists_edge_yonedaEquiv_symm)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open scoped Simplicial

universe u

namespace HigherAlgebra

variable {E X S : SSet.{u}} {r : E ⟶ X}

/-- Every cone on a weakly contractible simplicial set is a limit relative to a right fibration. -/
theorem Quasicategory.isRelativeLimitDiagram_of_isRightFibration (hr : IsRightFibration r)
    {K : SSet.{u}} (hK : IsWeaklyContractible K) (c : simplicialLeftCone K ⟶ E) :
    IsRelativeLimitDiagram r c :=
  (HigherToposTheory.PointwiseKanExtension.isRelativeColimitDiagram_iff_relativeColimits _ _).2
    (HigherToposTheory.isRelativeColimitDiagram_of_isLeftFibration _
      (HigherToposTheory.isLeftFibration_op_of_isRightFibration hr)
      ((HigherToposTheory.isWeaklyContractible_op_iff K).2 hK) _)

/-- An edge of the base of a right fibration lifts to an edge with given target. -/
private theorem exists_edge_lift (hr : IsRightFibration r) {w : E _⦋0⦌} {x₀ : X _⦋0⦌}
    (c₀ : Edge x₀ (r.app (op ⦋0⦌) w)) :
    ∃ (x : E _⦋0⦌) (c : Edge x w), r.app (op ⦋1⦌) c.edge = c₀.edge := by
  have hr' := (isRightFibration_iff_isCartesianFibration_and_isCartesianEdge r).1 hr
  obtain ⟨γ, hγ₀, hγ, -⟩ := hr'.1.2 (SSet.yonedaEquiv.symm c₀.edge) (SSet.const w) (by
    rw [Edge.δ_zero_yonedaEquiv_symm, SSet.const_comp, SSet.yonedaEquiv_symm_zero])
  obtain ⟨c, hc⟩ := exists_edge_yonedaEquiv_symm γ rfl (b := w) (by
    rw [stdSimplex.δ_zero_eq_const, SSet.const_comp] at hγ₀
    exact SSet.yonedaEquiv.symm.injective
      ((SSet.yonedaEquiv_symm_zero _).trans (hγ₀.trans (SSet.yonedaEquiv_symm_zero _).symm)))
  refine ⟨_, c, SSet.yonedaEquiv.symm.injective ?_⟩
  rw [← SSet.yonedaEquiv_symm_comp, hc, hγ]

namespace Operad

open FinitePointed (IsInert)

variable {q : X ⟶ FinitePointed.nerve.{u}}

/-- A map of ∞-operads sends coCartesian lifts of inert morphisms to coCartesian lifts. -/
theorem IsOperadMap.isCocartesianLift {p : E ⟶ FinitePointed.nerve.{u}} (hF : IsOperadMap p q r)
    {x y : E _⦋0⦌} {e : Edge x y} {M N : FinitePointed.{u}} {f : M ⟶ N} (hf : IsInert f)
    (he : IsCocartesianLift p e f) : IsCocartesianLift q (e.map r) f := by
  refine ⟨Eq.trans (ConcreteCategory.congr_hom (congr_app hF.1 (op ⦋1⦌)) e.edge) he.1, ?_⟩
  have h := (hF.2 _ (isInertEdge_iff.2 ⟨M, N, f, hf, he⟩)).2
  rwa [SSet.yonedaEquiv_symm_comp] at h

variable [E.Quasicategory] [X.Quasicategory]

/-- **Right fibrations over generalized ∞-operads.** Let `q` be a generalized ∞-operad and `r` a
right fibration. Suppose that an edge of `E` is a coCartesian lift relative to `r ≫ q` if its image
under `r` is a coCartesian lift relative to `q`, and that each inert morphism has such a lift for
each object of `E` over its source. Then `r ≫ q` is a generalized ∞-operad, and `r` is a map of
∞-operads. -/
theorem IsGeneralizedOperad.comp_of_isRightFibration (hq : IsGeneralizedOperad q)
    (hr : IsRightFibration r)
    (h : ∀ (M N : FinitePointed.{u}) (f : M ⟶ N), IsInert f → ∀ x : E _⦋0⦌,
      (r ≫ q).app (op ⦋0⦌) x = ComposableArrows.mk₀ M → ∃ (y : E _⦋0⦌) (e : Edge x y),
        IsCocartesianLift q (e.map r) f)
    (h' : ∀ {x y : E _⦋0⦌} (e : Edge x y) {M N : FinitePointed.{u}} (f : M ⟶ N),
      IsCocartesianLift q (e.map r) f → IsCocartesianLift (r ≫ q) e f) :
    IsGeneralizedOperad (r ≫ q) ∧ IsOperadMap (r ≫ q) q r := by
  have hop : IsOperadMap (r ≫ q) q r := isOperadMap_of_exists_lift rfl fun M N f hf x hx ↦ by
    obtain ⟨y, e, he⟩ := h M N f hf x hx
    exact ⟨y, e, h' e f he, he⟩
  have h₁ : HasInertLifts (r ≫ q) := fun M N f hf x hx ↦ by
    obtain ⟨y, e, he⟩ := h M N f hf x hx
    exact ⟨y, e, h' e f he⟩
  have : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  have : InnerFibration r := hr.innerFibration
  have h₂ : HasRelativeLimitSquares (r ≫ q) (r ≫ q) := by
    intro M N M' N' f g h k H σ σ' hσ hσ' ht hl hr' hb
    subst hσ'
    have key {L L' : FinitePointed.{u}} {m : L ⟶ L'} (hm : IsInert m) {e : Δ[1] ⟶ E}
        (he : e ≫ r ≫ q = nerveEdge m) (he' : IsCocartesianEdge (r ≫ q) e) :
        IsCocartesianEdge q (e ≫ r) := (hop.2 e ⟨⟨L, L', m, he, hm⟩, he'⟩).2
    refine (isRelativeLimitDiagram_iff_comp r q ?_).1
      (isRelativeLimitDiagram_of_isRightFibration hr
        HigherToposTheory.isWeaklyContractible_horn22 _)
    exact hq.2.2 M N M' N' f g h k H _ (σ' ≫ r) hσ (Category.assoc _ _ _)
      (key H.2.1 hσ.1 ht) (key H.2.2.1 hσ.2.1 hl) (key H.2.2.2.1 hσ.2.2.1 hr')
      (key H.2.2.2.2.1 hσ.2.2.2 hb)
  refine ⟨⟨h₁, (hasPullbackFibers_iff h₁ h₂).2 ?_, h₂⟩, hop⟩
  intro M N M' N' f g h k H y y' w d e hd he
  obtain ⟨x₀, a₀, b₀, c₀, ha₀, hb₀, ⟨τ⟩, ⟨τ'⟩⟩ := (hasPullbackFibers_iff hq.1 hq.2.2).1 hq.2.1
    M N M' N' f g h k H _ _ _ _ _ (hop.isCocartesianLift H.2.2.2.1 hd)
      (hop.isCocartesianLift H.2.2.2.2.1 he)
  obtain ⟨x, c, hc⟩ := exists_edge_lift hr c₀
  obtain rfl : r.app (op ⦋0⦌) x = x₀ :=
    ((c.map r).src_eq.symm.trans (congrArg (X.δ 1) hc)).trans c₀.src_eq
  obtain rfl : c.map r = c₀ := Edge.ext hc
  obtain ⟨a, rfl, hs⟩ := exists_edge_of_comp_eq hr c d a₀ (HomotopyCategory.homMk_comp_homMk τ)
  obtain ⟨b, rfl, hs'⟩ := exists_edge_of_comp_eq hr c e b₀ (HomotopyCategory.homMk_comp_homMk τ')
  exact ⟨x, a, b, c, h' _ _ ha₀, h' _ _ hb₀, compStruct_of_homMk_comp_eq hs,
    compStruct_of_homMk_comp_eq hs'⟩

end Operad

end HigherAlgebra
