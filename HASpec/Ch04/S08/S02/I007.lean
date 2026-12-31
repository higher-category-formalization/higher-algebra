module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter5.AdjunctionUnit
public import HigherToposTheory.Chapter5.FactorizationSystems
public import HigherToposTheory.Chapter5.LocalizationUnitCriterion
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst lift snd)
open HigherToposTheory (AdjunctionUnitTransformation AreHomotopic IsCocartesianEdge
  IsCocartesianFibration IsEquivalenceEdge IsLocalizationEndofunctor fullSubcategory nerveEdge)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Proposition 4.8.2.7 (September 2017, p. 718).

Let `p : X ⟶ N(Fin∗)` be a symmetric monoidal ∞-category with underlying ∞-category `C`, unit
object `1 ∈ C`, and binary tensor product `T : C ⊗ C ⟶ C`, and let `e : 1 ⟶ E` exhibit `E` as an
idempotent object of `C`. Let `L : C ⟶ C` be the functor `C ↦ E ⊗ C`. Then:
1. `L` is a localization functor on `C`;
2. `L` is compatible with the symmetric monoidal structure on `X` in the sense of Definition
   2.2.1.6 (`L`-equivalences are preserved by every `n`-ary tensor product functor `G : C^n ⟶ C`);
3. Letting `(LC)⊗ ⊆ X` be the full subcategory spanned by finite sums of objects in the image of
   `L` (Proposition 2.2.1.9), `(LC)⊗ ⟶ N(Fin∗)` is a symmetric monoidal ∞-category, its inclusion
   into `X` is a map of ∞-operads, and there exists a symmetric monoidal localization functor
   `F : X ⟶ (LC)⊗` left adjoint to the inclusion via a unit over `N(Fin∗)`. -/
def idempotentLocalizationSymmetricMonoidal : Prop :=
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
  let ρ (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) : N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
  let β (N : FinitePointed.{u}) : N ⟶ FinitePointed.obj 1 := ⟨Option.map fun _ ↦ ⟨0⟩, rfl⟩
  let one : FinitePointed.nerve.{u} _⦋0⦌ := ComposableArrows.mk₀ (FinitePointed.obj 1)
  let isInfinityOperad (X : SSet.{u}) [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u}) : Prop :=
    let over (x : X _⦋0⦌) (M : FinitePointed.{u}) : Prop :=
      p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M
    let edgeOver {x y : X _⦋0⦌} (e : Edge x y) {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
      p.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ f
    let cocartesian {x y : X _⦋0⦌} (e : Edge x y) : Prop :=
      IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge)
    let mapOver (x y : X _⦋0⦌) {M N : FinitePointed.{u}} (f : M ⟶ N) :
        (rightMappingSpace x y).Subcomplex :=
      { obj n := {s | ∀ v : ⦋0⦌ ⟶ n.unop,
          edgeOver (rightMappingSpaceVertexEquiv x y ((rightMappingSpace x y).map v.op s)) f}
        map g s hs v := by simpa using hs (v ≫ g.unop) }
    let comparison {M N : FinitePointed.{u}} (f : M ⟶ N) (x y : X _⦋0⦌)
        (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)) : Prop :=
      ∃ φ : (mapOver x y f : SSet.{u}) ⟶ ∏ᶜ fun i ↦ (mapOver x (z i) (f ≫ ρ N i) : SSet.{u}),
        (∀ i, φ ≫ Pi.π _ i ≫ (mapOver x (z i) (f ≫ ρ N i)).ι =
          (mapOver x y f).ι ≫ rightMappingSpacePostcompose x (e i)) ∧
        HasSimplicialHomotopyInverse φ
    let oneC : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N), inert f →
      ∀ x, over x M → ∃ (y : X _⦋0⦌) (e : Edge x y), edgeOver e f ∧ cocartesian e
    let twoC : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N) (x y : X _⦋0⦌),
      over x M → over y N → ∀ (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        (∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)) → comparison f x y z e
    let threeC : Prop := ∀ (N : FinitePointed.{u}) (z : ULift.{u} (Fin N.arity) → X _⦋0⦌),
      (∀ i, over (z i) (FinitePointed.obj 1)) → ∃ (y : X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        over y N ∧ ∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)
    oneC ∧ twoC ∧ threeC
  let inertEdge {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
    (∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ inert f) ∧
      IsCocartesianEdge p e
  let isOperadMap {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
    F ≫ q = p ∧ ∀ e : (Δ[1] : SSet.{u}) ⟶ X, inertEdge p e → inertEdge q (e ≫ F)
  let isOperadCocartesianFibration {X O : SSet.{u}} [X.Quasicategory]
      (r : O ⟶ FinitePointed.nerve.{u}) (p : X ⟶ O) : Prop :=
    IsCocartesianFibration p ∧ isInfinityOperad X (p ≫ r)
  let preserves {X Y S : SSet.{u}} (p : X ⟶ S) (q : Y ⟶ S) (F : X ⟶ Y) : Prop :=
    ∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsCocartesianEdge p e → IsCocartesianEdge q (e ≫ F)
  let isMonoidal {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
    F ≫ q = p ∧ isOperadMap p q F ∧ preserves p q F
  let fiber {X S : SSet.{u}} (p : X ⟶ S) (T : S _⦋0⦌) : SSet.{u} :=
    pullback p (SSet.const T : (Δ[0] : SSet.{u}) ⟶ S)
  let inc {X S : SSet.{u}} (p : X ⟶ S) (T : S _⦋0⦌) : fiber p T ⟶ X := pullback.fst _ _
  let isSum {X : SSet.{u}} (q : X ⟶ FinitePointed.nerve.{u}) {N : FinitePointed.{u}}
      (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (x : X _⦋0⦌) (e : ∀ i, Edge x (z i)) : Prop :=
    q.app (op ⦋0⦌) x = ComposableArrows.mk₀ N ∧
      ∀ i, q.app (op ⦋1⦌) (e i).edge = ComposableArrows.mk₁ (ρ N i) ∧
        IsCocartesianEdge q (SSet.yonedaEquiv.symm (e i).edge)
  let sums {X : SSet.{u}} (q : X ⟶ FinitePointed.nerve.{u}) (D : X _⦋0⦌ → Prop) : X.Subcomplex :=
    fullSubcategory X fun x ↦ ∃ (N : FinitePointed.{u}) (z : ULift.{u} (Fin N.arity) → X _⦋0⦌)
      (e : ∀ i, Edge (HomotopyCategory.objEquiv x) (z i)), isSum q z _ e ∧ ∀ i, D (z i)
  let induced {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) {M N : FinitePointed.{u}}
      (f : M ⟶ N) (F : fiber p (ComposableArrows.mk₀ M) ⟶ fiber p (ComposableArrows.mk₀ N)) :
      Prop :=
    ∃ H : fiber p (ComposableArrows.mk₀ M) ⊗ Δ[1] ⟶ X,
      ι₀ ≫ H = inc p _ ∧ ι₁ ≫ H = F ≫ inc p _ ∧
      H ≫ p = snd _ _ ≫ nerveEdge f ∧
      ∀ c : (fiber p (ComposableArrows.mk₀ M)) _⦋0⦌,
        IsCocartesianEdge p (lift (SSet.const c) (𝟙 _) ≫ H)
  let isUnit {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) (u : (fiber p one) _⦋0⦌) : Prop :=
    ∃ (x₀ : (fiber p (ComposableArrows.mk₀ (FinitePointed.obj 0))) _⦋0⦌)
      (d : Edge ((inc p _).app (op ⦋0⦌) x₀) ((inc p one).app (op ⦋0⦌) u)),
      p.app (op ⦋1⦌) d.edge = ComposableArrows.mk₁ (β (FinitePointed.obj 0)) ∧
      IsCocartesianEdge p (SSet.yonedaEquiv.symm d.edge)
  let isTensorN {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) (N : FinitePointed.{u})
      (G : (∏ᶜ fun _ : ULift.{u} (Fin N.arity) ↦ fiber p one) ⟶ fiber p one) : Prop :=
    ∃ (F : ULift.{u} (Fin N.arity) → (fiber p (ComposableArrows.mk₀ N) ⟶ fiber p one))
      (H : fiber p (ComposableArrows.mk₀ N) ⟶ fiber p one),
      (∀ i, induced p (ρ N i) (F i)) ∧ induced p (β N) H ∧ AreHomotopic (Pi.lift F ≫ G) H
  let isTensor2 {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (T : fiber p one ⊗ fiber p one ⟶ fiber p one) : Prop :=
    ∃ (F₀ F₁ H : fiber p (ComposableArrows.mk₀ (FinitePointed.obj 2)) ⟶ fiber p one),
      induced p (ρ (FinitePointed.obj 2) ⟨0⟩) F₀ ∧
      induced p (ρ (FinitePointed.obj 2) ⟨1⟩) F₁ ∧
      induced p (β (FinitePointed.obj 2)) H ∧
      AreHomotopic (lift F₀ F₁ ≫ T) H
  ∀ (X : SSet.{u}) [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u}),
    isOperadCocartesianFibration (𝟙 FinitePointed.nerve.{u}) p →
    let C : SSet.{u} := fiber p one
    ∀ (unit E : C _⦋0⦌) (e : Edge unit E) (T : C ⊗ C ⟶ C),
      isUnit p unit → isTensor2 p T →
      let eMap : (Δ[1] : SSet.{u}) ⟶ C := SSet.yonedaEquiv.symm e.edge
      IsEquivalenceEdge (lift (SSet.const E) eMap ≫ T) →
      IsEquivalenceEdge (lift eMap (SSet.const E) ≫ T) →
        let L : C ⟶ C := lift (SSet.const E) (𝟙 C) ≫ T
        let images : X _⦋0⦌ → Prop := fun x ↦ ∃ c : C _⦋0⦌, (L ≫ inc p one).app (op ⦋0⦌) c = x
        let LC : X.Subcomplex := sums p images
        IsLocalizationEndofunctor L ∧
        (∀ (N : FinitePointed.{u})
          (G : (∏ᶜ fun _ : ULift.{u} (Fin N.arity) ↦ C) ⟶ C), isTensorN p N G →
          ∀ g : ULift.{u} (Fin N.arity) → ((Δ[1] : SSet.{u}) ⟶ C),
            (∀ i, IsEquivalenceEdge (g i ≫ L)) → IsEquivalenceEdge (Pi.lift g ≫ G ≫ L)) ∧
        (∃ _ : (LC : SSet.{u}).Quasicategory,
          isOperadCocartesianFibration (𝟙 FinitePointed.nerve.{u}) (LC.ι ≫ p)) ∧
        isOperadMap (LC.ι ≫ p) p LC.ι ∧
        ∃ (F : X ⟶ (LC : SSet.{u})) (α : AdjunctionUnitTransformation F LC.ι),
          F ≫ LC.ι ≫ p = p ∧ α.h ≫ p = fst _ _ ≫ p ∧ α.IsUnit ∧ isMonoidal p (LC.ι ≫ p) F

end HASpec
