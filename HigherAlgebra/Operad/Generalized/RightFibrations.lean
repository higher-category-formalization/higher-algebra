module

public import HigherAlgebra.Operad.Generalized.PullbackFibers
public import HigherAlgebra.Operad.OperadMap
public import HigherToposTheory.Chapter2.CartesianFibrations
import HigherAlgebra.Operad.InertEdge
import HigherAlgebra.Operad.OperadMapLifts
import HigherAlgebra.Quasicategories.LocalizationMorphisms
import HigherAlgebra.Quasicategory.RelativeLimit
import HigherToposTheory.Chapter4.LeftFibrationRelativeColimits
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter5.RightFibrationPresheaves
import HigherToposTheory.Chapter7.PostnikovDiagonalTower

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
  horn22LeftConeIsoSquare nerveEdge isRightFibration_iff_isCartesianFibration_and_isCartesianEdge
  simplicialLeftCone)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open HigherAlgebra.Quasicategories (exists_edge_yonedaEquiv_symm)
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

/-- A commutative triangle in the base of a right fibration lifts if two edges with the same target
are given. -/
private theorem exists_compStruct_lift (hr : IsRightFibration r) {x y w : E _⦋0⦌} (d : Edge y w)
    (c : Edge x w) {x₀ : X _⦋0⦌} {a₀ : Edge x₀ (r.app (op ⦋0⦌) y)}
    {c₀ : Edge x₀ (r.app (op ⦋0⦌) w)} (τ : Edge.CompStruct a₀ (d.map r) c₀)
    (hc : r.app (op ⦋1⦌) c.edge = c₀.edge) :
    ∃ a : Edge x y, r.app (op ⦋1⦌) a.edge = a₀.edge ∧ Nonempty (Edge.CompStruct a d c) := by
  have hd := ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge r).1 hr).2
    (SSet.yonedaEquiv.symm d.edge)
  obtain ⟨σ, hσ₀, hσ₁, hσ⟩ := hd.exists_triangle (SSet.yonedaEquiv.symm c.edge)
    (by rw [Edge.δ_zero_yonedaEquiv_symm, Edge.δ_zero_yonedaEquiv_symm])
    (SSet.yonedaEquiv.symm τ.simplex)
    (by rw [Edge.CompStruct.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp]; rfl)
    (by rw [Edge.CompStruct.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp, hc])
  have h (i : Fin 3) : E.δ i (SSet.yonedaEquiv σ) = SSet.yonedaEquiv (stdSimplex.δ i ≫ σ) :=
    (stdSimplex.yonedaEquiv_δ_comp σ i).symm
  have h₀ : E.δ 0 (SSet.yonedaEquiv σ) = d.edge := by rw [h, hσ₀, Equiv.apply_symm_apply]
  have h₁ : E.δ 1 (SSet.yonedaEquiv σ) = c.edge := by rw [h, hσ₁, Equiv.apply_symm_apply]
  let a : Edge x y := Edge.mk (SSet.yonedaEquiv (stdSimplex.δ 2 ≫ σ))
    (by
      have w : (stdSimplex.δ 1 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ stdSimplex.δ (2 : Fin 3) =
        stdSimplex.δ 1 ≫ stdSimplex.δ 1 := (stdSimplex.δ_comp_δ_self (i := (1 : Fin 2))).symm
      rw [← stdSimplex.yonedaEquiv_δ_comp, reassoc_of% w, hσ₁, Edge.δ_one_yonedaEquiv_symm,
        Equiv.apply_symm_apply])
    (by
      have w : (stdSimplex.δ 0 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ stdSimplex.δ (2 : Fin 3) =
        stdSimplex.δ 1 ≫ stdSimplex.δ 0 :=
          stdSimplex.δ_comp_δ (i := (0 : Fin 2)) (j := 1) (by decide)
      rw [← stdSimplex.yonedaEquiv_δ_comp, reassoc_of% w, hσ₀, Edge.δ_one_yonedaEquiv_symm,
        Equiv.apply_symm_apply])
  refine ⟨a, ?_, ⟨Edge.CompStruct.mk (SSet.yonedaEquiv σ) (h 2) h₀ h₁⟩⟩
  change r.app _ (SSet.yonedaEquiv (stdSimplex.δ 2 ≫ σ)) = _
  rw [← SSet.yonedaEquiv_comp, Category.assoc, hσ, Edge.CompStruct.δ_two_yonedaEquiv_symm,
    Equiv.apply_symm_apply]

namespace Operad

open FinitePointed (IsInert IsInertPushoutSquare)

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
  obtain ⟨a, ha, hs⟩ := exists_compStruct_lift hr d c τ hc
  obtain ⟨b, hb, hs'⟩ := exists_compStruct_lift hr e c τ' hc
  have key {y₀ : E _⦋0⦌} {a : Edge x y₀} {a₀ : Edge x₀ (r.app (op ⦋0⦌) y₀)}
      (ha : r.app (op ⦋1⦌) a.edge = a₀.edge) {L L' : FinitePointed.{u}} {m : L ⟶ L'}
      (h₀ : IsCocartesianLift q a₀ m) : IsCocartesianLift q (a.map r) m :=
    ⟨(congrArg _ ha).trans h₀.1, (congrArg (fun s ↦ IsCocartesianEdge q (SSet.yonedaEquiv.symm s))
      ha).mpr h₀.2⟩
  exact ⟨x, a, b, c, h' _ _ (key ha ha₀), h' _ _ (key hb hb₀), hs, hs'⟩

end Operad

end HigherAlgebra
