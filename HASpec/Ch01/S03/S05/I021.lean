module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter5.Filtered
public import HigherToposTheory.Chapter5.Localizations
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SlicePresentability
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.CartesianEdges
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.InitialObjects
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty

@[expose] public section

open CategoryTheory CategoryTheory.Limits Finset MonoidalCategory MonoidalClosed Opposite
  HigherToposTheory
open CartesianMonoidalCategory (snd lift)
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (IsPointed IsZero opEdgeMap)
open scoped Simplicial ZeroObject

universe w v u

namespace HASpec

/-- Higher Algebra, Proposition 1.3.5.21 (p. 129). Let `A` be a Grothendieck abelian category.
Then:
(1) The derived ∞-category `D(A)` is presentable.
(2) The pair of subcategories `(D(A)≥0, D(A)≤0)` determines a t-structure on `D(A)`.
(3) This t-structure is accessible, right complete, and compatible with filtered colimits.

`IsGrothendieckAbelian.{w} A` uses `w` as the smallness universe, matching `IsPresentableQuasicategory.{w, max u v}`
(HTT Definition 5.5.0.1) and `FunctorToTypes.Small.{w}` for small filtered colimits.

`NerveData Fibrant N` is `D(A)` (Definition 1.3.5.8), the differential graded nerve of fibrant
integer-graded chain complexes in `A` for the injective model structure of Proposition 1.3.5.3.
`geZero` and `leZero` are the classes `D(A)≥0` and `D(A)≤0` of Definition 1.3.5.16.

In clause (3):
* **Accessible** is Definition 1.4.4.12 (p. 160): the full subcategory `D(A)≥0` is presentable
  (`IsPresentableQuasicategory.{w, max u v} (fullSubcategory N geZero)`).
* **Right complete** is `RightComplete geZero`, written with the exact `IsCotower`, `cocompletion`,
  and `Cocanonical` definitions of Remark 1.2.1.20 (`HASpec.rightCompletion`).
* **Compatible with filtered colimits** is Definition 1.3.5.20: `fullSubcategory N leZero` is closed
  under all `w`-small filtered colimits in `N`. -/
def grothendieckDerivedPresentableTStructure : Prop :=
  ∀ (A : Type u) [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{w} A],
    let trivialCofibrations : MorphismProperty (ChainComplex A ℤ) :=
      fun _ _ i => (∀ k : ℤ, Mono (i.f k)) ∧ QuasiIso i
    let Fibrant : ObjectProperty (ChainComplex A ℤ) :=
      fun Q => trivialCofibrations.rlp (0 : Q ⟶ 0)
    let Map (M N : ChainComplex A ℤ) (p : ℤ) : Type v := ∀ k : ℤ, M.X k ⟶ N.X (k + p)
    let d {M N : ChainComplex A ℤ} {p q : ℤ} (h : p = q + 1) (f : Map M N p) : Map M N q :=
      fun k => f k ≫ N.d (k + p) (k + q) -
        p.negOnePow • M.d k (k - 1) ≫ f (k - 1) ≫ (N.XIsoOfEq (by lia)).hom
    let comp {M N P : ChainComplex A ℤ} {p q r : ℤ} (h : p + q = r)
        (g : Map N P p) (f : Map M N q) : Map M P r :=
      fun k => f k ≫ g (k + q) ≫ (P.XIsoOfEq (by lia)).hom
    let IsSub {n : ℕ} (I : Finset (Fin (n + 1))) (a b : Fin (n + 1)) (m : ℤ) : Prop :=
      a ∈ I ∧ b ∈ I ∧ a < b ∧ (∀ i ∈ I, a ≤ i ∧ i ≤ b) ∧ #I = m + 2
    let Fam (Q : ObjectProperty (ChainComplex A ℤ)) (n : ℕ) : Type (max u v) :=
      Σ M : Fin (n + 1) → Q.FullSubcategory, ∀ (I : Finset (Fin (n + 1))) {a b : Fin (n + 1)}
        {m : ℤ}, IsSub I a b m → ∀ k : ℤ, (M a).obj.X k ⟶ (M b).obj.X (k + m)
    let Eqn {Q : ObjectProperty (ChainComplex A ℤ)} {n : ℕ} (x : Fam Q n) : Prop :=
      ∀ (I : Finset (Fin (n + 1))) (a b : Fin (n + 1)) (m : ℤ) (h : IsSub I a b m) (k : ℤ),
        d (by lia : m = m - 1 + 1) (x.2 I h) k =
          ∑ i : {i // i ∈ I ∧ a < i ∧ i < b}, (-1 : ℤ) ^ #(I.filter (i.1 < ·)) •
            (x.2 (I.erase i) (by grind : IsSub _ a b (m - 1)) k -
              comp (by
                  grind [card_union_add_card_inter,
                    show I.filter (i.1 ≤ ·) ∪ I.filter (· ≤ i.1) = I by grind,
                    show I.filter (i.1 ≤ ·) ∩ I.filter (· ≤ i.1) = {i.1} by grind] :
                  (#(I.filter (i.1 ≤ ·)) - 2 : ℤ) + (#(I.filter (· ≤ i.1)) - 2) = m - 1)
                (x.2 (I.filter (i.1 ≤ ·)) (by grind : IsSub _ i b _))
                (x.2 (I.filter (· ≤ i.1)) (by grind : IsSub _ a i _)) k)
    let op {Q : ObjectProperty (ChainComplex A ℤ)} {m n : ℕ}
        (α : Fin (m + 1) →o Fin (n + 1)) (x : Fam Q n) : Fam Q m :=
      ⟨fun j => x.1 (α j), fun J {a b} {q} h =>
        open Classical in
        if hα : Set.InjOn α J then
          x.2 (J.image α) (by
            grind [card_image_of_injOn, Set.InjOn, α.monotone h.2.2.1.le, OrderHom.monotone,
              Monotone] : IsSub _ (α a) (α b) q)
        else if hJ : #J = 2 ∧ α a = α b then fun k =>
          eqToHom (by simp only [hJ.2, show q = 0 by grind, add_zero])
        else 0⟩
    let NerveData (Q : ObjectProperty (ChainComplex A ℤ)) (N : SSet.{max u v}) : Type (max u v) :=
      {e : ∀ n : ℕ, N _⦋n⦌ ≃ {x : Fam Q n // Eqn x} //
        ∀ (m n : ℕ) (α : ⦋m⦌ ⟶ ⦋n⦌) (s : N _⦋n⦌),
          (e m (N.map α.op s)).1 = op α.toOrderHom (e n s).1}
    let vertex {C : SSet.{max u v}} (σ : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ C) (i j : Fin 2) :
        C _⦋0⦌ := σ.app (.op ⦋0⦌) (squareShapeVertex i j)
    let FiberSequence {C : SSet.{max u v}} (σ : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ C) : Prop :=
      IsZero C (vertex σ 0 1) ∧ IsPullbackSquare σ
    let CofiberSequence {C : SSet.{max u v}} (σ : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ C) : Prop :=
      IsZero C (vertex σ 0 1) ∧ IsPushoutSquare σ
    let Stable (C : SSet.{max u v}) : Prop :=
      IsPointed C ∧
      (∀ f : Δ[1] ⟶ C, (∃ σ, FiberSequence σ ∧ squareRightEdge σ = f) ∧
        ∃ σ, CofiberSequence σ ∧ squareTopEdge σ = f) ∧
      ∀ σ : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ C, IsZero C (vertex σ 0 1) →
        (FiberSequence σ ↔ CofiberSequence σ)
    let Suspension {C : SSet.{max u v}} (x y : C _⦋0⦌) : Prop :=
      ∃ σ : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ C, CofiberSequence σ ∧ IsZero C (vertex σ 1 0) ∧
        vertex σ 0 0 = x ∧ vertex σ 1 1 = y
    let shift {C : SSet.{max u v}} (P : ObjectProperty C.HomotopyCategory) (n : ℤ) :
        ObjectProperty C.HomotopyCategory := fun X =>
      ∃ s : ℤ → C _⦋0⦌, (∀ k, Suspension (s k) (s (k + 1))) ∧
        P (SSet.HomotopyCategory.mk (s 0)) ∧ SSet.HomotopyCategory.mk (s n) = X
    let IsTStructure {C : SSet.{max u v}} (P Q : ObjectProperty C.HomotopyCategory) : Prop :=
      P.IsClosedUnderIsomorphisms ∧ Q.IsClosedUnderIsomorphisms ∧
      (∀ X Y, P X → shift Q (-1) Y → Subsingleton (X ⟶ Y)) ∧
      (shift P 1 ≤ P ∧ shift Q (-1) ≤ Q) ∧
      ∀ x : C _⦋0⦌, ∃ σ : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ C, FiberSequence σ ∧
        vertex σ 1 0 = x ∧ P (SSet.HomotopyCategory.mk (vertex σ 0 0)) ∧
        shift Q (-1) (SSet.HomotopyCategory.mk (vertex σ 1 1))
    let Z : SSet.{max u v} := nerve (ULift.{max u v} ℤ)
    let point (n : ℤ) : Z _⦋0⦌ := ComposableArrows.mk₀ (ULift.up n)
    let arrow (m n : ℤ) (h : m ≤ n) : (Δ[1] : SSet.{max u v}) ⟶ Z :=
      SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (homOfLE (ULift.up_le.2 h)))
    let diagram {K C : SSet.{max u v}} (X : ((ihom K).obj C).HomotopyCategory) : K ⟶ C :=
      (SSet.functionSpaceVertexEquiv K C).symm (SSet.HomotopyCategory.objEquiv X)
    let opposite {C : SSet.{max u v}} (R : ObjectProperty C.HomotopyCategory) :
        ObjectProperty C.op.HomotopyCategory := fun X =>
      R (SSet.HomotopyCategory.mk (SSet.opObjEquiv (SSet.HomotopyCategory.objEquiv X)))
    let IsCotower {C : SSet.{max u v}} (P : ObjectProperty C.HomotopyCategory) (F : Z ⟶ C) :
        Prop :=
      (∀ n, shift P (-n) (SSet.HomotopyCategory.mk (F.app (.op ⦋0⦌) (point n)))) ∧
      ∀ (m n : ℤ) (h : m ≤ n),
        IsLocalizationMorphism (opposite (shift P (-m))) (opEdgeMap (arrow m n h ≫ F))
    let cocompletion {C : SSet.{max u v}} (P : ObjectProperty C.HomotopyCategory) :
        ((ihom Z).obj C).Subcomplex :=
      fullSubcategory ((ihom Z).obj C) fun X => IsCotower P (diagram X)
    let Cocanonical {C : SSet.{max u v}} (P : ObjectProperty C.HomotopyCategory)
        (θ : C ⟶ cocompletion P) : Prop :=
      ∃ η : SSet.Homotopy (uncurry (θ ≫ (cocompletion P).ι)) (snd Z C), ∀ (n : ℤ) (x : C _⦋0⦌),
        IsLocalizationMorphism (opposite (shift P (-n)))
          (opEdgeMap (lift (SSet.const (point n, x)) (𝟙 Δ[1]) ≫ η.h))
    let RightComplete {C : SSet.{max u v}} (P : ObjectProperty C.HomotopyCategory) : Prop :=
      ∃ θ : C ⟶ cocompletion P, Cocanonical P θ ∧ SSet.categoricalEquivalences θ
    ∀ (N : SSet.{max u v}) (e : NerveData Fibrant N),
      let cx (x : N _⦋0⦌) : ChainComplex A ℤ := ((e.1 0 x).1.1 0).obj
      let geZero : ObjectProperty N.HomotopyCategory := fun X =>
        ∃ x : N _⦋0⦌, SSet.HomotopyCategory.mk x = X ∧
          ∀ k < 0, Limits.IsZero ((cx x).homology k)
      let leZero : ObjectProperty N.HomotopyCategory := fun X =>
        ∃ x : N _⦋0⦌, SSet.HomotopyCategory.mk x = X ∧
          ∀ k > 0, Limits.IsZero ((cx x).homology k)
      N.Quasicategory ∧
      IsPresentableQuasicategory.{w, max u v} N ∧
      Stable N ∧
      IsTStructure geZero leZero ∧
      IsPresentableQuasicategory.{w, max u v} (fullSubcategory N geZero : SSet.{max u v}) ∧
      RightComplete geZero ∧
      ∀ (K : SSet.{max u v}) [FunctorToTypes.Small.{w} K], IsFiltered K →
        ∀ q : simplicialRightCone K ⟶ N, IsColimitDiagram q →
          SSet.Subcomplex.range (simplicialRightConeDiagram.app K ≫ q) ≤
              fullSubcategory N leZero →
            SSet.Subcomplex.range q ≤ fullSubcategory N leZero

end HASpec
