module

public import HASpec.Ch04.S05.S01.I003
public import HigherToposTheory.Chapter1.GeometricEnrichedComparison
public import HigherToposTheory.Chapter2.CartesianEdges
public import HigherToposTheory.Chapter5.LocallyCocartesianCriterion

open CategoryTheory HigherAlgebra MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift)
open HASpec.Ch04S05S01
open HigherToposTheory (IsCartesianEdge IsLocallyCocartesianEdge nerveEdge)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence IsCategoricalFibration)
open scoped Simplicial

universe u

/-- Higher Algebra, Remark 4.2.2.8 (September 2017, p. 515).
The transformation from LCut to Cut forgets the full cut and retains all
proper cuts. Its interval map is an approximation in the sense of 2.3.3.6.
The vertex and edge formulas refer to the same map used in 4.2.2.12 and
4.2.2.17. The lifting conditions apply after factoring that map. -/
@[expose] public def HASpec.gammaIsApproximation : Prop :=
  let γ := γMap.{u}
  let p := lmProj.{u}
  let active (a : (Δ[1] : SSet.{u}) ⟶ lmNerve.{u}) : Prop :=
    ∃ (M N : FinitePointed.{u}) (f : M ⟶ N),
      a ≫ p = nerveEdge f ∧ f.toFun ⁻¹' {none} = {none}
  (∀ n : ℕ,
    let θ := (LMHom.toAssoc (thetaLMHom.{u} n)).toFinStar.toFun
    θ none = none ∧
    θ (some (ULift.up (Fin.last n))) = none ∧
    (∀ j : Fin n, θ (some (ULift.up j.castSucc)) = some (ULift.up j)) ∧
    lift (SSet.const (ComposableArrows.mk₀ (AsSmall.up.obj (op ⦋n⦌)))) (𝟙 (Δ[1] : SSet.{u})) ≫
      γ = nerveEdge (thetaLMHom.{u} n)) ∧
  (∀ (m n : ℕ) (α : ⦋m⦌ ⟶ ⦋n⦌),
    nerveEdge (AsSmall.up.map α.op) ≫ (ι₀ : deltaOpNerve.{u} ⟶ _) ≫ γ =
      nerveEdge (lcutHom.{u} α)) ∧
  deltaOpInclOne.{u} ≫ γ = cutMap.{u} ≫ assocToLMMap.{u} ∧
  ∃ (C : SSet.{u}) (_ : C.Quasicategory)
      (i : deltaOpNerve.{u} ⊗ (Δ[1] : SSet.{u}) ⟶ C) (q : C ⟶ lmNerve.{u}),
    i ≫ q = γ ∧ IsCategoricalEquivalence i ∧ IsCategoricalFibration q ∧
    (∀ (c : C _⦋0⦌) (N : FinitePointed.{u}),
      (q ≫ p).app (op ⦋0⦌) c = ComposableArrows.mk₀ N →
      ∀ j : ULift.{u} (Fin N.arity), ∃ (d : C _⦋0⦌) (e : Edge c d),
        (q ≫ p).app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ (finStarRho N j) ∧
        IsLocallyCocartesianEdge (q ≫ p) (SSet.yonedaEquiv.symm e.edge) ∧
        isInertEdge p (SSet.yonedaEquiv.symm e.edge ≫ q)) ∧
    ∀ (c : C _⦋0⦌) (x : lmNerve.{u} _⦋0⦌) (a : Edge x (q.app (op ⦋0⦌) c)),
      active (SSet.yonedaEquiv.symm a.edge) →
      ∃ (d : C _⦋0⦌) (e : Edge d c),
        q.app (op ⦋1⦌) e.edge = a.edge ∧ IsCartesianEdge q (SSet.yonedaEquiv.symm e.edge)
