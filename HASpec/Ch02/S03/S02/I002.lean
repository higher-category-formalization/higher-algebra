module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter3.SharpSliceEnrichment
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
public import HigherToposTheory.Chapter4.PushoutPasting
public import HigherToposTheory.Chapter5.FactorizationSystems
public import HigherToposTheory.Chapter5.PresentableFibrationClassifiers
public import HigherToposTheory.Chapter5.StronglySaturatedClasses

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open HigherToposTheory (ClassifiesCocartesianFibration IsCocartesianEdge IsPullbackSquare
  MarkedSSet catInfinity fullSubcategory horn22LeftConeIsoSquare nerveEdge overMappingSpace
  overMappingSpaceVertexEquiv)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open HigherToposTheory.StronglySaturatedClasses (squareBottomEdge squareLeftEdge
  squareRightEdge squareTopEdge)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Definition 2.3.2.2 (p. 250). Let `q : X ⟶ N(Fin∗)` be a generalized ∞-operad.
An edge `e : Δ[1] ⟶ X` is inert if `q(e)` is inert in `Fin∗` and `e` is `q`-coCartesian. The
marked simplicial set `X♮` marks precisely the inert edges of `X`. A map `F : X ⟶ Y` between
generalized ∞-operads is a map of generalized ∞-operads if it commutes over `N(Fin∗)` and carries
inert edges to inert edges. `Alg_X(Y)` is the full subcategory of `Fun_{N(Fin∗)}(X, Y)` spanned by
the maps of generalized ∞-operads.

The definition prints no theorem claim. The checks below verify that:
* the marked edges of `natural X p` are precisely the inert edges of `X`;
* the vertices of `Alg_X(Y)` are precisely the maps of generalized ∞-operads, the property is
  closed under equivalence in `Fun_{N(Fin∗)}(X, Y)`, and `Alg_X(Y)` is a quasicategory;
* the identity is a map of generalized ∞-operads and maps of generalized ∞-operads are closed
  under composition. -/
def generalizedOperadMap : Prop :=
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
  let inertEdge {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
    (∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ inert f) ∧
      IsCocartesianEdge p e
  let naturalMarked (X : SSet.{u}) (p : X ⟶ FinitePointed.nerve.{u}) : MarkedSSet.{u} :=
    MarkedSSet.ofEdges X {e | inertEdge p e}
  let isGenOperadMap {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
    F ≫ q = p ∧ ∀ e : (Δ[1] : SSet.{u}) ⟶ X, inertEdge p e → inertEdge q (e ≫ F)
  (∀ (X : SSet.{u}) [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u}),
      isGeneralizedInfinityOperad X p →
      ∀ e : (Δ[1] : SSet.{u}) ⟶ X, e ∈ (naturalMarked X p).marked ↔ inertEdge p e) ∧
    (∀ (X Y : SSet.{u}) [X.Quasicategory] [Y.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u})
        (q : Y ⟶ FinitePointed.nerve.{u}),
      isGeneralizedInfinityOperad X p → isGeneralizedInfinityOperad Y q →
      let Fun : SSet.{u} := overMappingSpace (Over.mk p) (Over.mk q)
      let map (F : Fun _⦋0⦌) : X ⟶ Y := (overMappingSpaceVertexEquiv (Over.mk p) (Over.mk q) F).left
      let P : ObjectProperty Fun.HomotopyCategory :=
        fun F ↦ isGenOperadMap p q (map (HomotopyCategory.objEquiv F))
      let Alg : Fun.Subcomplex := fullSubcategory Fun P
      (∀ F : X ⟶ Y, isGenOperadMap p q F ↔ ∃ A ∈ Alg.obj (op ⦋0⦌), map A = F) ∧
        P.IsClosedUnderIsomorphisms ∧ (Alg : SSet.{u}).Quasicategory) ∧
    (∀ (X : SSet.{u}) [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u}),
      isGeneralizedInfinityOperad X p → isGenOperadMap p p (𝟙 X)) ∧
    ∀ (X Y Z : SSet.{u}) [X.Quasicategory] [Y.Quasicategory] [Z.Quasicategory]
      (p : X ⟶ FinitePointed.nerve.{u}) (q : Y ⟶ FinitePointed.nerve.{u})
      (r : Z ⟶ FinitePointed.nerve.{u}),
      isGeneralizedInfinityOperad X p → isGeneralizedInfinityOperad Y q →
      isGeneralizedInfinityOperad Z r →
      ∀ (F : X ⟶ Y) (G : Y ⟶ Z), isGenOperadMap p q F → isGenOperadMap q r G →
        isGenOperadMap p r (F ≫ G)

end HASpec
