module

public import HigherAlgebra.AdjointableDiagrams.CylinderComma
public import HigherAlgebra.Operad.Approximation
public import HigherAlgebra.Operad.ApproximationMonoids
public import HigherAlgebra.Quasicategory.NerveFiberMap
import HigherAlgebra.AdjointableDiagrams.CylinderCones
import HigherAlgebra.AdjointableDiagrams.CylinderInvertingFunctors
import HigherAlgebra.AdjointableDiagrams.CylinderMappingSpaces
import HigherAlgebra.AdjointableDiagrams.CylinderRightKan
import HigherAlgebra.Operad.UnaryCommaLimits
import HigherAlgebra.Operad.UnaryCommaProjections
import HigherToposTheory.Chapter4.WeakExponentialLimit.LimitTransport
-- Use the coCartesian lifts of the projections of an object of an operad.
import all HigherAlgebra.Operad.TrivialOperadAlgebras

/-!
# Monoid objects and the Cartesian cylinder of a weak approximation

Let `p : O ⟶ N(Fin∗)` be a functor and let the categorical fibration `f : E ⟶ O` satisfy the
conditions of a weak approximation and induce an equivalence on unary fibers. The source of the
Cartesian cylinder of `f` is `O` and its target is `E`. Let `F` be a functor on the cylinder whose
restriction to `E` is a monoid object for `f ≫ p`. This file contains the two comparisons in part
(b) of the proof of [HA 2.4.2.11](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=295).

* If `F` is a right Kan extension from the target, it inverts the Cartesian edges. At an object `y`
  of `E`, the cones of projections from `y` and from `f(y)` both become product cones.
* Let `p` have inert lifts. If `F` inverts the Cartesian edges, it is a right Kan extension from the
  target if and only if its restriction to `O` is a monoid object for `p`.

Both follow from a test for the limit condition at an object of the source. It is enough to consider
one cone in the cylinder that lies over coCartesian lifts of the projections.
-/

public section

open CategoryTheory Limits Opposite SSet HigherToposTheory
open HigherToposTheory.CartesianIntervalCorrespondence
open HigherToposTheory.PointwiseKanExtension
open HigherAlgebra.AdjointableDiagrams.CartesianCylinder
open HigherAlgebra.Quasicategory
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

variable {E O C : SSet.{u}} [E.Quasicategory] [O.Quasicategory] [C.Quasicategory]
  {p : O ⟶ FinitePointed.nerve.{u}} {f : E ⟶ O} {F : cylinder f ⟶ C}
  (hf : categoricalFibrations f)
  (he : categoricalEquivalences (nerveFiberMap f (p := p) rfl (FinitePointed.obj 1)))
  (h₁ : HasProjectionLifts p f) (h₂ : HasContractibleInertFactorizations p f)
  (hF : IsApproximationMonoid (𝟙 E) (f ≫ p) ((correspondence f).targetInclusion ≫ F))

include hf he h₁ h₂ hF

/-- The limit condition for a right Kan extension at an object `a` of the source can be tested on
one cone `d` in the cylinder with cone point `a`. Its diagram is in the target and its legs lie over
coCartesian lifts of the projections of `a`. -/
private theorem isLimitDiagram_sourceInclusion_iff {a : O _⦋0⦌}
    {N : FinitePointed.{u}} (hn : p.app (op ⦋0⦌) a = nerveVertex N)
    {d : simplicialLeftCone (nerve (Discrete (ULift.{u} (Fin N.arity)))) ⟶ cylinder f}
    (hpt : simplicialLeftConePoint.app _ ≫ d = SSet.const a ≫ (correspondence f).sourceInclusion)
    {l : nerve (Discrete (ULift.{u} (Fin N.arity))) ⟶ E}
    (hl : simplicialLeftConeDiagram.app _ ≫ d = l ≫ (correspondence f).targetInclusion)
    (ho : ∀ i, discreteConeLeg i ≫ d ≫ toBase f ≫ p = nerveEdge (FinitePointed.ρ N i))
    (hc : ∀ i, IsCocartesianEdge p (discreteConeLeg i ≫ d ≫ toBase f)) :
    IsLimitDiagram (inducedRightCommaCone (targetProperty f) F
      ((correspondence f).sourceInclusion.app (op ⦋0⦌) a)) ↔ IsLimitDiagram (d ≫ F) := by
  let z : (cylinder f) _⦋0⦌ := (correspondence f).sourceInclusion.app (op ⦋0⦌) a
  have hz : (toBase f).app (op ⦋0⦌) z = a :=
    ConcreteCategory.congr_hom (congr_app (sourceInclusion_sourceCoordinate f) (op ⦋0⦌)) a
  have hpt' : simplicialLeftConePoint.app _ ≫ d = SSet.const z := hpt.trans (SSet.const_comp _ _)
  let e (i : ULift.{u} (Fin N.arity)) := discreteConeLeg i ≫ d ≫ toBase f
  have hs (i) : stdSimplex.δ 1 ≫ e i = SSet.const ((toBase f).app (op ⦋0⦌) z) := by
    unfold e
    rw [← Category.assoc, δ_one_discreteConeLeg, ← Category.assoc, hpt', SSet.const_comp]
  let y (i : ULift.{u} (Fin N.arity)) : E _⦋0⦌ := SSet.yonedaEquiv (discreteVertex i ≫ l)
  have hy (i) : SSet.const (y i) = discreteVertex i ≫ l := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have hlf : l ≫ f = simplicialLeftConeDiagram.app _ ≫ d ≫ toBase f := by
    refine (congrArg (l ≫ ·) (targetInclusion_sourceCoordinate f).symm).trans ?_
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ toBase f) hl.symm).trans (Category.assoc _ _ _))
  have hye (i) : SSet.const (y i) ≫ f = stdSimplex.δ 0 ≫ e i := by
    unfold e
    rw [hy, Category.assoc, hlf, ← Category.assoc (stdSimplex.δ 0), δ_zero_discreteConeLeg,
      Category.assoc]
  obtain ⟨j, hj, hj', htest⟩ := hF.exists_projections_isLimitDiagram_iff hf he h₁ h₂
    ((congrArg (p.app (op ⦋0⦌)) hz).trans hn) hs
    (fun i ↦ by simpa only [e, Category.assoc] using ho i) hc hye
  refine isLimitDiagram_rightCommaCone_iff_of_test f F z (not_targetProperty_sourceInclusion f a) d
    hpt' j (fun i ↦ ?_) (fun i ↦ (hj i).symm) htest
  refine (congrArg (discreteVertex i ≫ ·) hl).trans ?_
  have h := (hy i).symm.trans (hj' i).symm
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (correspondence f).targetInclusion) h).trans ?_)
  simp only [Category.assoc]

/-- Let the restriction of `F` to the target of the cylinder be a monoid object. If `F` is a right
Kan extension from the target, it sends Cartesian edges to equivalences. -/
theorem isEquivalenceEdge_comp_of_isPointwiseRightKan
    (hkan : IsPointwiseRightKan (targetProperty f) F)
    {e : (Δ[1] : SSet.{u}) ⟶ cylinder f} (h : IsCartesianEdge (projection f) e) :
    IsEquivalenceEdge (e ≫ F) := by
  refine isEquivalenceEdge_comp_of_isCartesianEdge (fun y ↦ ?_) h
  let N := ((f ≫ p).app (op ⦋0⦌) y).obj 0
  have hn : (f ≫ p).app (op ⦋0⦌) y = nerveVertex N := ComposableArrows.ext₀ rfl
  choose e hs ho hc hi using h₁ y N hn
  obtain ⟨c, ⟨hy, hl⟩, -⟩ := existsUnique_discreteCone y e hs
  have htarget : IsLimitDiagram (c ≫ (correspondence f).targetInclusion ≫ F) := by
    refine hF N y (by rw [Category.id_comp]; exact hn) c hy (fun i ↦ ?_) (fun i ↦ ?_)
    · rw [Category.comp_id, hl]
      exact hc i
    · rw [Category.id_comp, ← Category.assoc, hl]
      exact ho i
  obtain ⟨d, hpt, hb, ht, hcompare⟩ := exists_cone_isEquivalenceEdge_crossEdge f hy
  refine hcompare F ((isLimitDiagram_sourceInclusion_iff hf he h₁ h₂ hF hn hpt ht
    (fun i ↦ ?_) fun i ↦ ?_).mp (hkan _)) htarget
  · rw [← Category.assoc d, hb, Category.assoc, ← Category.assoc, hl]
    exact ho i
  · rw [hb, ← Category.assoc, hl]
    exact (hi i).2

/-- Let the restriction of `F` to the target of the cylinder be a monoid object and let `F` send
Cartesian edges to equivalences. Then `F` is a right Kan extension from the target if and only if
its restriction to the source is a monoid object. -/
theorem isPointwiseRightKan_iff_isOperadMonoid (hp : HasInertLifts p)
    (hi : ∀ e, IsCartesianEdge (projection f) e → IsEquivalenceEdge (e ≫ F)) :
    IsPointwiseRightKan (targetProperty f) F ↔
      IsOperadMonoid p ((correspondence f).sourceInclusion ≫ F) := by
  let M := (correspondence f).sourceInclusion ≫ F
  have key (a : O _⦋0⦌) (N : FinitePointed.{u}) (hn : p.app (op ⦋0⦌) a = nerveVertex N)
      (c : simplicialLeftCone (nerve (Discrete (ULift.{u} (Fin N.arity)))) ⟶ O)
      (hc : simplicialLeftConePoint.app _ ≫ c = SSet.const a)
      (hi' : ∀ i, IsInertEdge p (discreteConeLeg i ≫ c))
      (ho : ∀ i, discreteConeLeg i ≫ c ≫ p = nerveEdge (FinitePointed.ρ N i)) :
      IsLimitDiagram (inducedRightCommaCone (targetProperty f) F
        ((correspondence f).sourceInclusion.app (op ⦋0⦌) a)) ↔ IsLimitDiagram (c ≫ M) := by
    -- lift the diagram of `c` to the target
    let K := nerve (Discrete (ULift.{u} (Fin N.arity)))
    have hv : (simplicialLeftConeDiagram.app K ≫ c) ≫ p =
        SSet.const (nerveVertex (FinitePointed.obj 1)) := by
      apply Cofan.IsColimit.hom_ext (nonempty_isColimit_discreteVertex _).some
      intro i
      change discreteVertex i ≫ (simplicialLeftConeDiagram.app K ≫ c) ≫ p =
        discreteVertex i ≫ SSet.const _
      rw [SSet.comp_const, Category.assoc, ← Category.assoc, ← δ_zero_discreteConeLeg,
        Category.assoc, ho, δ_zero_nerveEdge]
    obtain ⟨l, hl⟩ := exists_lift_diagram_over_unary hf he _ hv
    obtain ⟨d, hpt, hb, ht⟩ := exists_cone_of_lift f hc hl
    refine (isLimitDiagram_sourceInclusion_iff hf he h₁ h₂ hF hn hpt ht
      (fun i ↦ ?_) (fun i ↦ ?_)).trans ?_
    · rw [← Category.assoc d, hb, ho]
    · rw [hb]
      exact (hi' i).2
    -- replace `F` by the composite of the projection with its restriction to the source
    · refine Iff.trans ?_ (iff_of_eq (congrArg IsLimitDiagram
        ((Category.assoc d (toBase f) M).symm.trans (congrArg (· ≫ M) hb))))
      apply WeakExponentialLimit.isLimitDiagram_iff_of_coneEquivalence
      exact (pre_functionSpaceIsoClass d F).symm.trans
        ((congrArg (fun z ↦ (hoFunctor ⋙ isomorphismClasses).map ((MonoidalClosed.pre d).app C) z)
          (functionSpaceIsoClass_eq_toBase_comp hi)).trans (pre_functionSpaceIsoClass d _))
  rw [isOperadMonoid_iff_projections]
  constructor
  · exact fun hk N a hn c hc hi' ho ↦ (key a N hn c hc hi' ho).mp (hk _)
  · intro h z
    by_cases hz : targetProperty f (vertexAt z 0)
    · -- at objects of the target the condition is automatic
      have : (⊤_ SSet.{u}).Quasicategory :=
        (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
      have : InnerFibration (terminal.from C) :=
        (quasicategory_iff_innerFibration C).1 inferInstance
      exact (isRelativeLimitDiagram_terminal_iff _).1
        (isRelativeLimitDiagram_inducedRightCommaCone_of_included _ (terminal.from C) F z hz)
    obtain ⟨a, rfl⟩ := exists_sourceInclusion_eq f hz
    let N := (p.app (op ⦋0⦌) a).obj 0
    have hn : p.app (op ⦋0⦌) a = nerveVertex N := ComposableArrows.ext₀ rfl
    obtain ⟨e, h₃⟩ := exists_isInertFamily hp hn
    obtain ⟨c, ⟨hc, hl⟩, -⟩ := existsUnique_discreteCone a e h₃.source
    have h₄ (i) : IsInertEdge p (discreteConeLeg i ≫ c) := by
      rw [hl]
      exact ⟨⟨_, _, _, h₃.over i, FinitePointed.isInert_ρ N i⟩, h₃.cocartesian i⟩
    have h₅ (i) : discreteConeLeg i ≫ c ≫ p = nerveEdge (FinitePointed.ρ N i) := by
      rw [← Category.assoc, hl]
      exact h₃.over i
    exact (key a N hn c hc h₄ h₅).mpr (h N a hn c hc h₄ h₅)

end HigherAlgebra.Operad
