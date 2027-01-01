module

public import HigherAlgebra.Operad.Approximation
public import HigherAlgebra.Operad.ApproximationMonoids
public import HigherAlgebra.Quasicategory.InitialObjectUndercategory
public import HigherAlgebra.Quasicategory.NerveFiberMap
import HigherAlgebra.Limits.RightKanExtensionLimits
import HigherAlgebra.Operad.UnaryComma
import HigherAlgebra.Operad.UnaryCommaProjections
import HigherToposTheory.Chapter4.CofinalPushouts
import HigherToposTheory.Chapter4.SmallDiagramNerveReduction
-- Use the coCartesian lifts of the projections of an object of an operad.
import all HigherAlgebra.Operad.TrivialOperadAlgebras

/-!
# Limits over the comma category of a weak approximation

Let `p : O ⟶ N(Fin∗)` have inert lifts and let the categorical fibration `f : E ⟶ O` satisfy the
two conditions of a weak approximation and induce an equivalence on unary fibers. Let `M` be a
monoid object for `f ≫ p` and let `x` be an object of `O`. This file computes the limit of `M` over
the comma category of pairs `(y, x ⟶ f(y))`, as in part (a) of the proof of
[HA 2.4.2.11, p. 296](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=296).

The second condition makes the inert pairs left cofinal. On inert pairs, `M` is a right Kan
extension from the pairs with unary target, by the first condition and the product condition on `M`.
Among the pairs with unary target, one pair for each element of the arity of `x` suffices. Thus the
limit is a finite product. It exists if the target admits finite products, and whether a cone is a
limit cone can be tested on any choice of the projections.
-/

public section

open CategoryTheory Limits Opposite SSet HigherToposTheory

open HigherAlgebra.Limits (exists_limitDiagram_of_pointwiseRightKanExtension
  isLimitDiagram_iff_restrict_of_pointwiseRightKanExtension)
open HigherAlgebra.Quasicategory
open HigherToposTheory.PointwiseKanExtension
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

noncomputable section

variable {E O C : SSet.{u}} [O.Quasicategory] {p : O ⟶ FinitePointed.nerve.{u}} {f : E ⟶ O}

section RightKanExtension

variable [C.Quasicategory] (x : (Δ[0] : SSet.{u}) ⟶ O) {M : E ⟶ C}

/-- On the category of inert pairs under `x`, a monoid object is a right Kan extension from the
pairs with unary target. -/
private theorem isPointwiseRightKanExtension_inertCommaForget (hf : HasProjectionLifts p f)
    (hM : IsApproximationMonoid (𝟙 E) (f ≫ p) M) :
    IsPointwiseRightKanExtension (overOne (inertCommaForget p f x ≫ f ≫ p))
      ((unaryInertComma p f x).ι ≫ inertCommaForget p f x ≫ M) (inertCommaForget p f x ≫ M) := by
  rw [isPointwiseRightKanExtension_iff]
  refine ⟨rfl, fun b ↦ ?_⟩
  let y := (inertCommaForget p f x).app (op ⦋0⦌) b
  let N := ((f ≫ p).app (op ⦋0⦌) y).obj 0
  have hn : (f ≫ p).app (op ⦋0⦌) y = nerveVertex N := ComposableArrows.ext₀ rfl
  choose e hs he hc hi using hf y N hn
  -- lift the projections of `y` to the inert pairs
  choose l hsrc hl hloc using fun i ↦ exists_localComma_lift p f x b (e i) (hs i) (hi i) (hc i)
  have hover (i) : l i ≫ inertCommaForget p f x ≫ f ≫ p = nerveEdge (FinitePointed.ρ N i) := by
    rw [← Category.assoc, hl, he]
  refine (isProductCone_iff_isLimitDiagram_rightCommaCone (range_inertCommaProjection p f x)
    hn hsrc hover hloc (inertCommaForget p f x ≫ M)).mp ?_
  obtain ⟨c, ⟨hp, hlc⟩, -⟩ := existsUnique_discreteCone y e hs
  simp only [IsApproximationMonoid, Category.comp_id, Category.id_comp] at hM
  refine ⟨c ≫ M, by rw [← Category.assoc, hp, SSet.const_comp]; rfl,
    fun j ↦ by rw [← Category.assoc, hlc, ← hl, Category.assoc], hM _ y hn c hp ?_ ?_⟩
  · intro j
    rw [hlc]
    exact hc j
  · intro j
    rw [← Category.assoc, hlc, he]

end RightKanExtension

variable [E.Quasicategory] [C.Quasicategory]

private theorem quasicategory_inertComma (x : (Δ[0] : SSet.{u}) ⟶ O) :
    (inertCommaSubcomplex p f x : SSet.{u}).Quasicategory := by
  let π := simplicialUndercategoryProjection x
  have hf := LeanFormalizations.Quasicategories.leftFibrations.pullback_fst f π
    ((isLeftFibration_iff_leftFibrations π).mp
      (isLeftFibration_simplicialUndercategoryProjection x))
  let : InnerFibration (pullback.fst f π) :=
    ⟨LeanFormalizations.Quasicategories.leftFibrations_le_innerFibrations _ hf⟩
  let : (pullback f π).Quasicategory := SSet.quasicategory_of_innerFibration (pullback.fst f π)
  exact fullSubcategory_quasicategory _

variable (hf : categoricalFibrations f)
  (he : categoricalEquivalences (nerveFiberMap f (p := p) rfl (FinitePointed.obj 1)))
  (h₁ : HasProjectionLifts p f) (h₂ : HasContractibleInertFactorizations p f)
  {M : E ⟶ C} (hM : IsApproximationMonoid (𝟙 E) (f ≫ p) M)

include hf he h₁ h₂ hM

/-- If the target admits finite products, a monoid object has a limit over the comma category of
pairs `(y, x ⟶ f(y))` of a weak approximation `f`. -/
theorem IsApproximationMonoid.exists_isLimitDiagram_comma (hp : HasInertLifts p)
    (hC : AdmitsFiniteProducts C) (x : (Δ[0] : SSet.{u}) ⟶ O) :
    ∃ q : simplicialLeftCone (pullback f (simplicialUndercategoryProjection x)) ⟶ C,
      simplicialLeftConeDiagram.app _ ≫ q = pullback.fst _ _ ≫ M ∧ IsLimitDiagram q := by
  have := quasicategory_inertComma (p := p) (f := f) x
  obtain ⟨a, rfl⟩ : ∃ a, x = SSet.const a :=
    ⟨SSet.yonedaEquiv x, by rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]⟩
  let N := (p.app (op ⦋0⦌) a).obj 0
  have hn : p.app (op ⦋0⦌) a = nerveVertex N := ComposableArrows.ext₀ rfl
  obtain ⟨e, h⟩ := exists_isInertFamily hp hn
  choose y hy using fun i ↦ exists_lift_diagram_over_unary hf he (stdSimplex.δ 0 ≫ e i)
    (by rw [Category.assoc, h.over, δ_zero_nerveEdge]; rfl)
  -- the product over the chosen projections
  obtain ⟨k, hk, -⟩ := exists_isCofinal_op_unaryInertComma hn h.source h.over h.cocartesian hf he
    (y := fun i ↦ SSet.yonedaEquiv (y i))
    (fun i ↦ by rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply, hy])
  obtain ⟨c, hc, hlc⟩ := hC _ (k ≫ unaryInertCommaToSource p f _ ≫ M)
  obtain ⟨t, ht, hlt⟩ := exists_limitDiagram_of_op_cofinal_restriction hk _ hc hlc
  have ht' : simplicialLeftConeDiagram.app _ ≫ t =
      (unaryInertComma p f _).ι ≫ inertCommaForget p f _ ≫ M := by
    rw [ht]
    simp only [unaryInertCommaToSource, inertCommaForget, Category.assoc]
  -- extend it to all inert pairs and then to all pairs
  obtain ⟨c', hc', -, hlc'⟩ := exists_limitDiagram_of_pointwiseRightKanExtension
    (isPointwiseRightKanExtension_inertCommaForget (SSet.const a) h₁ hM) ht' hlt
  refine exists_limitDiagram_of_op_cofinal_restriction ((isLeftCofinal_iff_isCofinal_opFunctor _).1
    (isLeftCofinal_inertCommaInclusion p f (SSet.const a) h₂)) _ ?_ hlc'
  rw [hc', inertCommaForget, Category.assoc]

/-- Choose coCartesian lifts `e i` of the projections of `a` and objects `y i` of `E` over their
targets. Restricting to the pairs `(y i, e i)` detects whether a cone on `M` over the comma category
of pairs `(y, a ⟶ f(y))` is a limit cone. -/
theorem IsApproximationMonoid.exists_projections_isLimitDiagram_iff
    {a : O _⦋0⦌} {N : FinitePointed.{u}} (hn : p.app (op ⦋0⦌) a = nerveVertex N)
    {e : ULift.{u} (Fin N.arity) → ((Δ[1] : SSet.{u}) ⟶ O)}
    (hs : ∀ i, stdSimplex.δ 1 ≫ e i = SSet.const a)
    (ho : ∀ i, e i ≫ p = nerveEdge (FinitePointed.ρ N i))
    (hc : ∀ i, IsCocartesianEdge p (e i))
    {y : ULift.{u} (Fin N.arity) → E _⦋0⦌}
    (hy : ∀ i, SSet.const (y i) ≫ f = stdSimplex.δ 0 ≫ e i) :
    let π := simplicialUndercategoryProjection (SSet.const a : (Δ[0] : SSet.{u}) ⟶ O)
    ∃ j : nerve (Discrete (ULift.{u} (Fin N.arity))) ⟶ pullback f π,
      (∀ i, undercategoryArrow (SSet.yonedaEquiv (discreteVertex i ≫ j ≫ pullback.snd _ _)) =
        e i) ∧
      (∀ i, discreteVertex i ≫ j ≫ pullback.fst _ _ = SSet.const (y i)) ∧
      ∀ c : simplicialLeftCone (pullback f π) ⟶ C,
        simplicialLeftConeDiagram.app _ ≫ c = pullback.fst f π ≫ M →
        (IsLimitDiagram c ↔ IsLimitDiagram (simplicialLeftConeFunctor.map j ≫ c)) := by
  intro π
  let A := inertCommaSubcomplex p f (SSet.const a)
  let U := unaryInertComma p f (SSet.const a)
  have : (A : SSet.{u}).Quasicategory := quasicategory_inertComma _
  obtain ⟨k, hk, har, ht⟩ := exists_isCofinal_op_unaryInertComma hn hs ho hc hf he hy
  refine ⟨k ≫ U.ι ≫ A.ι, fun i ↦ ?_, fun i ↦ ?_, fun c hbase ↦ ?_⟩
  · rw [Category.assoc]
    simpa only [unaryInertCommaToUnder, Category.assoc] using har i
  · rw [Category.assoc]
    simpa only [unaryInertCommaToSource, Category.assoc] using ht i
  · let r := simplicialLeftConeFunctor.map A.ι ≫ c
    have hr : simplicialLeftConeDiagram.app _ ≫ r = inertCommaForget p f _ ≫ M := by
      unfold r inertCommaForget
      rw [← simplicialLeftConeDiagram.naturality_assoc, hbase, Category.assoc]
      rfl
    have eq := (simplicialLeftConeFunctor.map_comp_assoc k (U.ι ≫ A.ι) c).trans
      (congrArg (simplicialLeftConeFunctor.map k ≫ ·)
        (simplicialLeftConeFunctor.map_comp_assoc U.ι A.ι c))
    refine Iff.trans ?_ (iff_of_eq (congrArg IsLimitDiagram eq.symm))
    exact (isLimitDiagram_restrict_iff_of_op_cofinal ((isLeftCofinal_iff_isCofinal_opFunctor _).1
        (isLeftCofinal_inertCommaInclusion p f _ h₂)) c).trans
      ((isLimitDiagram_iff_restrict_of_pointwiseRightKanExtension
        (isPointwiseRightKanExtension_inertCommaForget _ h₁ hM) r hr).trans
          (isLimitDiagram_restrict_iff_of_op_cofinal hk _))

end

end HigherAlgebra.Operad
