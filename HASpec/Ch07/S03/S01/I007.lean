module

public import HigherToposTheory.Chapter1.EquivalenceCore
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter5.PresentableFibrations
public import LeanFormalizations.Quasicategories.StableQuasicategories
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary

@[expose] public section

open CategoryTheory Limits MonoidalClosed Opposite SSet HigherToposTheory
open HigherToposTheory.PresentableFibrations (IsPresentableFibration strictFiber)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open LeanFormalizations.Quasicategories (IsStableQuasicategory)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Proposition 7.3.1.7 (September 2017, p. 1282). Let `p : C ⟶ D` be a
presentable fibration of ∞-categories. Then there exists a functor `u : C' ⟶ C` such that:
(1) `u` is a stable envelope of `p` (Definition 7.3.1.1);
(2) for every presentable fibration `q : E ⟶ D` whose fibers are stable ∞-categories,
    postcomposition with `u` induces a trivial Kan fibration
    `Fun^R_D(E, C')^≃ ⟶ Fun^R_D(E, C)^≃`;
(3) every stable envelope `v : E ⟶ C` of `p` factors as `E ⟶ C' ⟶ C` through `u` via a
    categorical equivalence `E ⟶ C'`.

Here `Fun^R_D(E, C)` is the full subcategory of `Fun_D(E, C)` spanned by functors over `D`
that preserve Cartesian edges and admit fiberwise left adjoints, and `(-)^≃` is its largest
Kan subcomplex (`equivalenceCore`). Trivial Kan fibrations are maps with the right lifting
property against all boundary inclusions `∂Δ[n] ↪ Δ[n]`. -/
def stableEnvelopeExistence : Prop :=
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
  let FunROver {E C D : SSet.{u + 1}} (q : E ⟶ D) (p : C ⟶ D) :
      (overMappingSpace (Over.mk q) (Over.mk p)).Subcomplex :=
    fullSubcategory (overMappingSpace (Over.mk q) (Over.mk p)) fun F ↦
      let gHom := overMappingSpaceVertexEquiv (Over.mk q) (Over.mk p) (HomotopyCategory.objEquiv F)
      (∀ e : (Δ[1] : SSet.{u + 1}) ⟶ E,
        IsCartesianEdge q e → IsCartesianEdge p (e ≫ gHom.left)) ∧
      ∀ d : D _⦋0⦌,
        let gd : strictFiber q d ⟶ strictFiber p d :=
          pullback.lift (pullback.fst _ _ ≫ gHom.left) (pullback.snd _ _)
            (by rw [Category.assoc]; exact (congrArg (pullback.fst _ _ ≫ ·) gHom.w).trans pullback.condition)
        ∃ Ld : strictFiber p d ⟶ strictFiber q d, IsQuasicategoryLeftAdjoint Ld gd
  let iCore {E C D : SSet.{u + 1}} (q : E ⟶ D) (p : C ⟶ D) :
      (equivalenceCore (FunROver q p : SSet.{u + 1}) : SSet.{u + 1}) ⟶ (ihom E).obj C :=
    (equivalenceCore (FunROver q p : SSet.{u + 1})).ι ≫ (FunROver q p).ι ≫ pullback.fst _ _
  ∀ (C D : SSet.{u + 1}) [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D),
    IsPresentableFibration.{u, u + 1} p →
    ∃ (C' : SSet.{u + 1}) (_ : C'.Quasicategory) (u : C' ⟶ C),
      IsStableEnvelopeOfFibration p u ∧
      (∀ (E : SSet.{u + 1}) [E.Quasicategory] (q : E ⟶ D),
        IsPresentableFibration.{u, u + 1} q →
        (∀ d : D _⦋0⦌, IsStableQuasicategory (strictFiber q d)) →
        ∃ ψ : (equivalenceCore (FunROver q (u ≫ p) : SSet.{u + 1}) : SSet.{u + 1}) ⟶
            (equivalenceCore (FunROver q p : SSet.{u + 1}) : SSet.{u + 1}),
          ψ ≫ iCore q p = iCore q (u ≫ p) ≫ (ihom E).map u ∧
          ∀ n : ℕ, HasLiftingProperty (SSet.boundary n).ι ψ) ∧
      ∀ (E : SSet.{u + 1}) [E.Quasicategory] (v : E ⟶ C),
        IsStableEnvelopeOfFibration p v →
        ∃ vbar : E ⟶ C', vbar ≫ u = v ∧ SSet.categoricalEquivalences vbar

end HASpec
