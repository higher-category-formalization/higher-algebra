module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
public import HigherToposTheory.Chapter4.PushoutPasting
public import HigherToposTheory.Chapter5.FactorizationSystems
public import HigherToposTheory.Chapter5.PresentableFibrationClassifiers
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory (AreHomotopic ClassifiesCocartesianFibration IsCocartesianEdge
  IsPullbackSquare catInfinity fullSubcategory horn22LeftConeIsoSquare nerveEdge
  overMappingSpace overMappingSpaceVertexEquiv)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence)
open HigherToposTheory.StronglySaturatedClasses (squareBottomEdge squareLeftEdge
  squareRightEdge squareTopEdge)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Definition 2.3.3.1 (p. 259). Let `p : X ⟶ N(Fin∗)` be a generalized ∞-operad
(Definition 2.3.2.1) and let `q : Y ⟶ N(Fin∗)` be an ∞-operad (Definition 2.1.1.10). A map
`γ : X ⟶ Y` of generalized ∞-operads (Definition 2.3.2.2) assembles `X` to `Y` if, for every
∞-operad `r : Z ⟶ N(Fin∗)`, precomposition with `γ` induces a categorical equivalence
`Alg_Y(Z) ⟶ Alg_X(Z)`.

The definition prints no theorem claim. The checks below verify non-vacuity and uniqueness:
* for any ∞-operad `(X, p)`, the identity `𝟙 X` assembles `X` to itself;
* for any generalized ∞-operad `(X, p)` and any two assemblies `γ₁ : X ⟶ Y₁` and `γ₂ : X ⟶ Y₂`
  into ∞-operads, there exists an ∞-operad equivalence `h : Y₁ ⟶ Y₂` such that `γ₁ ≫ h` is
  homotopic to `γ₂`. -/
def operadAssembly : Prop :=
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
  let ρ (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) : N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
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
    let one : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N), inert f →
      ∀ x, over x M → ∃ (y : X _⦋0⦌) (e : Edge x y), edgeOver e f ∧ cocartesian e
    let two : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N) (x y : X _⦋0⦌),
      over x M → over y N → ∀ (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        (∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)) → comparison f x y z e
    let three : Prop := ∀ (N : FinitePointed.{u}) (z : ULift.{u} (Fin N.arity) → X _⦋0⦌),
      (∀ i, over (z i) (FinitePointed.obj 1)) → ∃ (y : X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        over y N ∧ ∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)
    one ∧ two ∧ three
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
  let isGenOperadMap {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
    F ≫ q = p ∧ ∀ e : (Δ[1] : SSet.{u}) ⟶ X, inertEdge p e → inertEdge q (e ≫ F)
  let Alg {X Z : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (r : Z ⟶ FinitePointed.nerve.{u}) : (overMappingSpace (Over.mk p) (Over.mk r)).Subcomplex :=
    fullSubcategory (overMappingSpace (Over.mk p) (Over.mk r)) fun F ↦
      isGenOperadMap p r (overMappingSpaceVertexEquiv (Over.mk p) (Over.mk r)
        (HomotopyCategory.objEquiv F)).left
  let assembles {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) (γ : X ⟶ Y) : Prop :=
    isGenOperadMap p q γ ∧
      ∀ (Z : SSet.{u}) [Z.Quasicategory] (r : Z ⟶ FinitePointed.nerve.{u}),
        isInfinityOperad Z r →
        ∃ θ : (Alg q r : SSet.{u}) ⟶ (Alg p r : SSet.{u}),
          θ ≫ (Alg p r).ι ≫ pullback.fst _ _ =
            (Alg q r).ι ≫ pullback.fst _ _ ≫ (pre γ).app Z ∧
          IsCategoricalEquivalence θ
  (∀ (X : SSet.{u}) [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u}),
      isInfinityOperad X p → assembles p p (𝟙 X)) ∧
    ∀ (X Y₁ Y₂ : SSet.{u}) [X.Quasicategory] [Y₁.Quasicategory] [Y₂.Quasicategory]
      (p : X ⟶ FinitePointed.nerve.{u}) (q₁ : Y₁ ⟶ FinitePointed.nerve.{u})
      (q₂ : Y₂ ⟶ FinitePointed.nerve.{u}),
      isGeneralizedInfinityOperad X p → isInfinityOperad Y₁ q₁ → isInfinityOperad Y₂ q₂ →
      ∀ (γ₁ : X ⟶ Y₁) (γ₂ : X ⟶ Y₂), assembles p q₁ γ₁ → assembles p q₂ γ₂ →
        ∃ h : Y₁ ⟶ Y₂, isGenOperadMap q₁ q₂ h ∧ IsCategoricalEquivalence h ∧
          AreHomotopic (γ₁ ≫ h) γ₂

end HASpec
