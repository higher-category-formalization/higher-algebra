module

public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
public import HigherToposTheory.Chapter4.RelativeColimits
public import HigherToposTheory.Chapter5.PresentableFibrations
public import HigherToposTheory.Chapter7.PointedObjects
public import LeanFormalizations.Quasicategories.StableQuasicategories

@[expose] public section

open CategoryTheory Limits MonoidalClosed Opposite SSet HigherToposTheory
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open HigherToposTheory.PresentableFibrations (IsPresentableFibration strictFiber)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open LeanFormalizations.Quasicategories (IsStableQuasicategory arrowEndpoint)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Proposition 7.3.1.12 (September 2017, p. 1285).
Let `TC` be a tangent bundle of a presentable quasicategory `C`. Write `p` for its
projection to `C` by target evaluation. A small cocone in `TC` is a colimit exactly
when it is a relative colimit over `p` and its image is a colimit in `C`. Dually,
a small cone in `TC` is a limit exactly when it is a relative limit over `p`
and its image is a limit in `C`. -/
def tangentBundleLimitsColimits : Prop :=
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
  ∀ (C : SSet.{u + 1}) [C.Quasicategory], IsPresentableQuasicategory.{u, u + 1} C →
    ∀ (TC : SSet.{u + 1}) [TC.Quasicategory] (e : TC ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj C),
      IsStableEnvelopeOfFibration (arrowEndpoint C 1) e →
      let p := e ≫ arrowEndpoint C 1
      (∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] (q : simplicialRightCone K ⟶ TC),
        IsColimitDiagram q ↔ IsRelativeColimitDiagram p q ∧ IsColimitDiagram (q ≫ p)) ∧
      (∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] (q : simplicialLeftCone K ⟶ TC),
        IsLimitDiagram q ↔ IsRelativeLimitDiagram p q ∧ IsLimitDiagram (q ≫ p))

end HASpec
