module

public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter5.PresentableFibrations
public import LeanFormalizations.Quasicategories.StableQuasicategories

@[expose] public section

open CategoryTheory Limits MonoidalClosed Opposite SSet HigherToposTheory
open HigherToposTheory.PresentableFibrations (IsPresentableFibration strictFiber)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open LeanFormalizations.Quasicategories (IsStableQuasicategory)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Definition 7.3.1.1 and Remark 7.3.1.2 (September 2017, pp. 1280–1281).
For a presentable ∞-category `C`, a stable envelope of `C` is a categorical fibration
`u : C' ⟶ C` such that:
(i) `C'` is stable and presentable;
(ii) `u` admits a left adjoint;
(iii) for every presentable stable ∞-category `E`, postcomposition with `u` induces a
categorical equivalence `Fun^R(E, C') ⟶ Fun^R(E, C)` on right-adjoint functors.

More generally, for a presentable fibration `p : C ⟶ D`, a stable envelope of `p` is a
categorical fibration `u : C' ⟶ C` such that `u ≫ p` is a presentable fibration, `u` preserves
Cartesian edges, and each fiber map `u_d : C'_d ⟶ C_d` is a stable envelope of `C_d`.

Remark 7.3.1.2 supplies the comparison: for a presentable ∞-category `C`, `C ⟶ Δ[0]` is a
presentable fibration, and `u : C' ⟶ C` is a stable envelope of `C` if and only if `u` is a
stable envelope of `C ⟶ Δ[0]`. We work in universe `u + 1` with smallness relative to `u`. -/
def stableEnvelope : Prop :=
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
    let p : C ⟶ (Δ[0] : SSet.{u + 1}) := stdSimplex.isTerminalObj₀.from C
    IsPresentableFibration.{u, u + 1} p ∧
    ∀ (C' : SSet.{u + 1}) [C'.Quasicategory] (u : C' ⟶ C),
      IsStableEnvelope C u ↔ IsStableEnvelopeOfFibration p u

end HASpec
