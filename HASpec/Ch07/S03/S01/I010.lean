module

public import HigherAlgebra.Excision.Defs
public import HigherAlgebra.FiniteSpaces.Defs
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter5.PresentableFibrations
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects
public import LeanFormalizations.Quasicategories.StableQuasicategories

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open HigherAlgebra.Excision (excisiveFunctors)
open HigherAlgebra.FiniteSpaces (finiteSpaces pointedFiniteSpaces)
open HigherToposTheory.PresentableFibrations (IsPresentableFibration strictFiber)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open HigherToposTheory.StronglySaturatedClasses (squareRightEdge)
open LeanFormalizations.Quasicategories (IsFinal IsInitial IsStableQuasicategory arrowEndpoint)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Proposition 7.3.1.10 (September 2017, p. 1284). Let `C` be a presentable
∞-category, and let `e : Exc(S_*^fin, C) ⟶ Fun(Δ[1], C)` carry an excisive functor
`X : S_*^fin ⟶ C` to the morphism `X(S⁰) ⟶ X(*)`. Then `e` exhibits `Exc(S_*^fin, C)` as a
tangent bundle to `C` (Definition 7.3.1.9), i.e. a stable envelope of the target evaluation
presentable fibration `arrowEndpoint C 1 : Fun(Δ[1], C) ⟶ C`.

Here `S⁰ ∈ S_*^fin` is characterized as a pointed finite space whose underlying morphism
`Δ[1] ⟶ S^fin` is the right edge of a pushout square `σ : Δ[1] ⊗ Δ[1] ⟶ S^fin` with initial
vertex at `(0,0)` and final vertices at `(1,0)` and `(0,1)` (so `σ(1,1) ≃ * ⨿ *`), and
`α : Δ[1] ⟶ S_*^fin` is a morphism from `S⁰` to a final (zero) object `*` of `S_*^fin`.
Existence of such `α` is asserted alongside the stable-envelope property of precomposition
with `α`. -/
def excisiveTangentBundle : Prop :=
  let RFun (E C : SSet.{u + 1}) : ((ihom E).obj C).Subcomplex :=
    fullSubcategory ((ihom E).obj C) fun F ↦
      ∃ L : C ⟶ E, IsQuasicategoryLeftAdjoint L
        ((functionSpaceVertexEquiv E C).symm (HomotopyCategory.objEquiv F))
  let IsStableEnvelope (C : SSet.{u + 1}) {C' : SSet.{u + 1}} (u : C' ⟶ C) : Prop :=
    IsCategoricalFibration u ∧
    IsStableQuasicategory C' ∧
    IsPresentableQuasicategory.{u, u + 1} C' ∧
    (∃ L : C ⟶ C', IsQuasicategoryLeftAdjoint L u) ∧
    ∀ (E : SSet.{u + 1}) [E.Quasicategory],
      IsPresentableQuasicategory.{u, u + 1} E → IsStableQuasicategory E →
      ∃ φ : (RFun E C' : SSet.{u + 1}) ⟶ (RFun E C : SSet.{u + 1}),
        φ ≫ (RFun E C).ι = (RFun E C').ι ≫ (ihom E).map u ∧ SSet.categoricalEquivalences φ
  let IsStableEnvelopeOfFibration {C D : SSet.{u + 1}} (p : C ⟶ D) {C' : SSet.{u + 1}}
      (u : C' ⟶ C) : Prop :=
    IsCategoricalFibration u ∧
    IsPresentableFibration.{u, u + 1} (u ≫ p) ∧
    (∀ e : (Δ[1] : SSet.{u + 1}) ⟶ C',
      IsCartesianEdge (u ≫ p) e → IsCartesianEdge p (e ≫ u)) ∧
    ∀ d : D _⦋0⦌,
      let C'd : SSet.{u + 1} := strictFiber (u ≫ p) d
      let Cd : SSet.{u + 1} := strictFiber p d
      let ud : C'd ⟶ Cd :=
        pullback.lift (pullback.fst _ _ ≫ u) (pullback.snd _ _)
          (by rw [Category.assoc, pullback.condition])
      IsStableEnvelope Cd ud
  let Sfin : SSet.{u + 1} := (finiteSpaces.{u} : SSet.{u + 1})
  let SpFin : SSet.{u + 1} := (pointedFiniteSpaces.{u} : SSet.{u + 1})
  let IsZeroSphereArrow (α : (Δ[1] : SSet.{u + 1}) ⟶ SpFin) : Prop :=
    let s0 : SpFin _⦋0⦌ := α.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
    let z : SpFin _⦋0⦌ := α.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)
    (∃ σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ Sfin,
      IsPushoutSquare σ ∧
      IsInitial Sfin (σ.app (op ⦋0⦌) (squareShapeVertex 0 0)) ∧
      IsFinal Sfin (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)) ∧
      IsFinal Sfin (σ.app (op ⦋0⦌) (squareShapeVertex 0 1)) ∧
      (functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) Sfin).symm s0.1 = squareRightEdge σ) ∧
    IsFinal SpFin z
  (∃ α : (Δ[1] : SSet.{u + 1}) ⟶ SpFin, IsZeroSphereArrow α) ∧
  ∀ (C : SSet.{u + 1}) [C.Quasicategory], IsPresentableQuasicategory.{u, u + 1} C →
    ∀ α : (Δ[1] : SSet.{u + 1}) ⟶ SpFin, IsZeroSphereArrow α →
      let e : (excisiveFunctors SpFin C : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj C :=
        (excisiveFunctors SpFin C).ι ≫ (pre α).app C
      IsStableEnvelopeOfFibration (arrowEndpoint C 1) e

end HASpec
