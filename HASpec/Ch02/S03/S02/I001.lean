module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
public import HigherToposTheory.Chapter4.PushoutPasting
public import HigherToposTheory.Chapter5.FactorizationSystems
public import HigherToposTheory.Chapter5.PresentableFibrationClassifiers
public import HigherToposTheory.Chapter5.StronglySaturatedClasses

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open HigherToposTheory (ClassifiesCocartesianFibration IsCocartesianEdge IsPullbackSquare
  catInfinity horn22LeftConeIsoSquare nerveEdge)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open HigherToposTheory.StronglySaturatedClasses (squareBottomEdge squareLeftEdge
  squareRightEdge squareTopEdge)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Definition 2.3.2.1 (pp. 249–250). A generalized ∞-operad is an ∞-category `X`
equipped with a map `q : X ⟶ N(Fin∗)` satisfying three conditions:
(1) Every inert morphism `f : M ⟶ N` in `Fin∗` admits a `q`-coCartesian lift starting at any
    object of `X` over `M`.
(2) For every commutative square `σ : Δ[1] ⊗ Δ[1] ⟶ N(Fin∗)` of inert morphisms whose opposite
    injections exhibit `⟨m⟩°` as the pushout `⟨m'⟩° ⨿_{⟨n'⟩°} ⟨n⟩°`, the induced square of fibers
    classified by the pullback coCartesian fibration `X ×_{N(Fin∗)} (Δ[1] ⊗ Δ[1]) ⟶ Δ[1] ⊗ Δ[1]`
    is a pullback square in `Cat_∞`.
(3) For every such square `σ` and every lift `σ' : Δ[1] ⊗ Δ[1] ⟶ X` whose edges are `q`-coCartesian,
    the associated cone `horn22LeftConeIsoSquare.hom ≫ σ' : (Λ²₂)◁ ⟶ X` is a `q`-limit diagram.

The pushout condition on finite sets `⟨m'⟩° ⨿_{⟨n'⟩°} ⟨n⟩° ≅ ⟨m⟩°` is expressed directly via the
inertness of the four maps: every ordinary element of `M` is preserved by at least one of `f` or
`g`, and any element preserved by both is preserved by `f ≫ h`.

The definition prints no theorem claim. The checks below verify non-vacuity and immediate
consequences: `N(Fin∗)` with the identity is a generalized ∞-operad, every generalized ∞-operad
structure map is a categorical fibration, and every fiber over an object of `Fin∗` is a
quasicategory. -/
def generalizedInfinityOperad : Prop :=
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
  let isInertPushoutSquare {M N M' N' : FinitePointed.{u}}
      (f : M ⟶ N) (g : M ⟶ M') (h : N ⟶ N') (k : M' ⟶ N') : Prop :=
    f ≫ h = g ≫ k ∧ inert f ∧ inert g ∧ inert h ∧ inert k ∧
      ∀ x : ULift.{u} (Fin M.arity),
        (f.toFun (some x) ≠ none ∨ g.toFun (some x) ≠ none) ∧
        (f.toFun (some x) ≠ none → g.toFun (some x) ≠ none → (f ≫ h).toFun (some x) ≠ none)
  let uliftSquareIso : ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) ≅
      (SSet.uliftFunctor.{u + 1, u}).obj ((Δ[1] : SSet.{u}) ⊗ Δ[1]) :=
    NatIso.ofComponents (fun _ ↦ Equiv.toIso
      { toFun := fun p ↦ ULift.up (ULift.up p.1.down, ULift.up p.2.down)
        invFun := fun p ↦ (ULift.up p.down.1.down, ULift.up p.down.2.down)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }) (by intros; rfl)
  let uliftSquare := uliftSquareIso.hom
  let isGeneralizedInfinityOperad (X : SSet.{u}) [X.Quasicategory]
      (q : X ⟶ FinitePointed.nerve.{u}) : Prop :=
    let over (x : X _⦋0⦌) (M : FinitePointed.{u}) : Prop :=
      q.app (op ⦋0⦌) x = ComposableArrows.mk₀ M
    let edgeOver {x y : X _⦋0⦌} (e : Edge x y) {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
      q.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ f
    let cocartesian {x y : X _⦋0⦌} (e : Edge x y) : Prop :=
      IsCocartesianEdge q (SSet.yonedaEquiv.symm e.edge)
    let isSquareOf {M N M' N' : FinitePointed.{u}}
        (f : M ⟶ N) (g : M ⟶ M') (h : N ⟶ N') (k : M' ⟶ N')
        (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ FinitePointed.nerve.{u}) : Prop :=
      squareTopEdge σ = nerveEdge f ∧ squareLeftEdge σ = nerveEdge g ∧
        squareRightEdge σ = nerveEdge h ∧ squareBottomEdge σ = nerveEdge k
    let one : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N), inert f →
      ∀ x, over x M → ∃ (y : X _⦋0⦌) (e : Edge x y), edgeOver e f ∧ cocartesian e
    let two : Prop := ∀ (M N M' N' : FinitePointed.{u})
        (f : M ⟶ N) (g : M ⟶ M') (h : N ⟶ N') (k : M' ⟶ N'),
        isInertPushoutSquare f g h k →
        ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ FinitePointed.nerve.{u},
          isSquareOf f g h k σ →
          ∃ χ : (SSet.uliftFunctor.{u + 1, u}).obj ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶ catInfinity.{u},
            ClassifiesCocartesianFibration (pullback.snd q σ) χ ∧
            IsPullbackSquare (uliftSquare ≫ χ)
    let three : Prop := ∀ (M N M' N' : FinitePointed.{u})
        (f : M ⟶ N) (g : M ⟶ M') (h : N ⟶ N') (k : M' ⟶ N'),
        isInertPushoutSquare f g h k →
        ∀ (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ FinitePointed.nerve.{u})
          (σ' : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X),
          isSquareOf f g h k σ → σ' ≫ q = σ →
          IsCocartesianEdge q (squareTopEdge σ') → IsCocartesianEdge q (squareLeftEdge σ') →
          IsCocartesianEdge q (squareRightEdge σ') → IsCocartesianEdge q (squareBottomEdge σ') →
          IsRelativeLimitDiagram q (horn22LeftConeIsoSquare.hom ≫ σ')
    one ∧ two ∧ three
  isGeneralizedInfinityOperad FinitePointed.nerve.{u} (𝟙 _) ∧
    ∀ (X : SSet.{u}) [X.Quasicategory] (q : X ⟶ FinitePointed.nerve.{u}),
      isGeneralizedInfinityOperad X q →
      IsCategoricalFibration q ∧
        ∀ M : FinitePointed.{u},
          (pullback q (SSet.const (ComposableArrows.mk₀ M) :
            (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u})).Quasicategory

end HASpec
