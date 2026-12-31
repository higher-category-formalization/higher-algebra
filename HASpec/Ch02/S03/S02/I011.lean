module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
public import HigherToposTheory.Chapter4.PushoutPasting
public import HigherToposTheory.Chapter5.FactorizationSystems
public import HigherToposTheory.Chapter5.PresentableFibrationClassifiers
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra Limits MonoidalCategory Opposite SSet
open HigherToposTheory (ClassifiesCocartesianFibration IsCocartesianEdge IsEquivalenceEdge
  IsPullbackSquare catInfinity horn22LeftConeIsoSquare nerveEdge simplicialLeftCone
  simplicialLeftConeFunctor simplicialLeftConePoint)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open HigherToposTheory.StronglySaturatedClasses (squareBottomEdge squareLeftEdge
  squareRightEdge squareTopEdge)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv simplicialJoinStdIso)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Proposition 2.3.2.11 (p. 254). Let `C` be an ∞-category and let
`p : O ⟶ C ⊗ N(Fin∗)` be a categorical fibration of simplicial sets. The following conditions
are equivalent:
(1) `p` is a fibration of generalized ∞-operads (that is, `p ≫ snd` exhibits `O` as a generalized
    ∞-operad, `p` carries inert edges of `O` to inert edges of `C ⊗ N(Fin∗)`, and `p` is a
    categorical fibration), and the induced map `O_{⟨0⟩} ⟶ C` on the fiber over `⟨0⟩` is a
    trivial Kan fibration (has the right lifting property against all boundary inclusions
    `∂Δ[n] ⟶ Δ[n]`).
(2) `p` exhibits `O` as a `C`-family of ∞-operads (Definition 2.3.2.10). -/
def familyOfOperadsIffFibration : Prop :=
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
  let inertEdge {X : SSet.{u}} (q : X ⟶ FinitePointed.nerve.{u})
      (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
    (∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ q = nerveEdge f ∧ inert f) ∧
      IsCocartesianEdge q e
  let isFamilyInertEdge {C O : SSet.{u}} (p : O ⟶ C ⊗ FinitePointed.nerve.{u})
      (e : (Δ[1] : SSet.{u}) ⟶ O) : Prop :=
    IsCocartesianEdge p e ∧
      (∃ (M N : FinitePointed.{u}) (f : M ⟶ N),
        e ≫ p ≫ snd C FinitePointed.nerve.{u} = nerveEdge f ∧ inert f) ∧
      IsEquivalenceEdge (e ≫ p ≫ fst C FinitePointed.nerve.{u})
  let isFamilyOfOperads (C : SSet.{u}) [C.Quasicategory] {O : SSet.{u}}
      (p : O ⟶ C ⊗ FinitePointed.nerve.{u}) : Prop :=
    let condA : Prop := ∀ (c₀ : C _⦋0⦌) (M N : FinitePointed.{u}) (α : M ⟶ N), inert α →
      ∀ x : O _⦋0⦌,
        (p ≫ fst C FinitePointed.nerve.{u}).app (op ⦋0⦌) x = c₀ →
        (p ≫ snd C FinitePointed.nerve.{u}).app (op ⦋0⦌) x = ComposableArrows.mk₀ M →
        ∃ e : (Δ[1] : SSet.{u}) ⟶ O,
          stdSimplex.δ 1 ≫ e = SSet.const x ∧
          e ≫ p ≫ fst C FinitePointed.nerve.{u} = SSet.const c₀ ∧
          e ≫ p ≫ snd C FinitePointed.nerve.{u} = nerveEdge α ∧
          IsCocartesianEdge p e
    let condB : Prop := ∀ (c₀ : C _⦋0⦌) (N : FinitePointed.{u}) (x : O _⦋0⦌)
        (f : ULift.{u} (Fin N.arity) → ((Δ[1] : SSet.{u}) ⟶ O)),
      (p ≫ fst C FinitePointed.nerve.{u}).app (op ⦋0⦌) x = c₀ →
      (p ≫ snd C FinitePointed.nerve.{u}).app (op ⦋0⦌) x = ComposableArrows.mk₀ N →
      (∀ i, stdSimplex.δ 1 ≫ f i = SSet.const x ∧
        f i ≫ p ≫ fst C FinitePointed.nerve.{u} = SSet.const c₀ ∧
        f i ≫ p ≫ snd C FinitePointed.nerve.{u} = nerveEdge (ρ N i) ∧
        isFamilyInertEdge p (f i)) →
      let I : SSet.{u} := nerve (Discrete (ULift.{u} (Fin N.arity)))
      let leg (i : ULift.{u} (Fin N.arity)) : (Δ[1] : SSet.{u}) ⟶ simplicialLeftCone I :=
        (simplicialJoinStdIso 0 0).inv ≫
          simplicialLeftConeFunctor.map (SSet.const (ComposableArrows.mk₀ (Discrete.mk i)))
      let isCone (c : simplicialLeftCone I ⟶ O) : Prop :=
        simplicialLeftConePoint.app I ≫ c = SSet.const x ∧ ∀ i, leg i ≫ c = f i
      (∃! c, isCone c) ∧ ∀ c, isCone c → IsRelativeLimitDiagram p c
    let condC : Prop := ∀ c₀ : C _⦋0⦌,
      let fiberC : SSet.{u} :=
        pullback (p ≫ fst C FinitePointed.nerve.{u}) (SSet.const c₀ : (Δ[0] : SSet.{u}) ⟶ C)
      let fiberMap : fiberC ⟶ FinitePointed.nerve.{u} :=
        pullback.fst _ _ ≫ p ≫ snd C FinitePointed.nerve.{u}
      ∃ _ : fiberC.Quasicategory, isInfinityOperad fiberC fiberMap
    IsCategoricalFibration p ∧ condA ∧ condB ∧ condC
  ∀ (C : SSet.{u}) [C.Quasicategory] (O : SSet.{u}) (p : O ⟶ C ⊗ FinitePointed.nerve.{u}),
    IsCategoricalFibration p →
    let qO : O ⟶ FinitePointed.nerve.{u} := p ≫ snd C FinitePointed.nerve.{u}
    let qC : C ⊗ FinitePointed.nerve.{u} ⟶ FinitePointed.nerve.{u} :=
      snd C FinitePointed.nerve.{u}
    let fiber₀ : SSet.{u} :=
      pullback qO (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 0)) :
        (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u})
    let p₀ : fiber₀ ⟶ C := pullback.fst _ _ ≫ p ≫ fst C FinitePointed.nerve.{u}
    ((∃ _ : O.Quasicategory, isGeneralizedInfinityOperad O qO) ∧
      (∀ e : (Δ[1] : SSet.{u}) ⟶ O, inertEdge qO e → inertEdge qC (e ≫ p)) ∧
      (∀ n : ℕ, HasLiftingProperty (SSet.boundary.{u} n).ι p₀)) ↔
      isFamilyOfOperads C p

end HASpec
