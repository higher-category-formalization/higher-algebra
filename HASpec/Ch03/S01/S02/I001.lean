module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.PointFatJoinComparison
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open HigherToposTheory (IsCocartesianEdge nerveEdge simplicialLeftCone)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse cylinderToPrefixJoin
  rightMappingSpace rightMappingSpacePostcompose rightMappingSpaceVertexEquiv simplicialJoinInl)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Definition 3.1.2.1 (p. 329). A correspondence of ∞-operads
is a `Δ¹`-family of ∞-operads `p : M^⊗ ⟶ N(Fin∗) × Δ¹`, viewed as a
correspondence from `A^⊗ = M^⊗ ×_{Δ¹} {0}` to `B^⊗ = M^⊗ ×_{Δ¹} {1}`.

The clauses check that both endpoint fibers `A^⊗` and `B^⊗` are ∞-operads over
`N(Fin∗)` and that every ∞-operad `O^⊗` determines the trivial correspondence
`O^⊗ × Δ¹ ⟶ N(Fin∗) × Δ¹`. -/
def operadCorrespondence : Prop :=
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
  let coneEdge (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) :
      (Δ[1] : SSet.{u}) ⟶ simplicialLeftCone (nerve (Discrete (ULift.{u} (Fin N.arity)))) :=
    CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
      (SSet.const (ComposableArrows.mk₀ (Discrete.mk i))) ≫ cylinderToPrefixJoin _
  let isOperadFamily (B M : SSet.{u}) [B.Quasicategory] [M.Quasicategory]
      (p : M ⟶ FinitePointed.nerve.{u} ⊗ B) : Prop :=
    IsCategoricalFibration p ∧
    (∀ (b : B _⦋0⦌) (X Y : FinitePointed.{u}) (f : X ⟶ Y), inert f →
      ∀ x : M _⦋0⦌, p.app (op ⦋0⦌) x = (ComposableArrows.mk₀ X, b) →
        ∃ e : (Δ[1] : SSet.{u}) ⟶ M,
          e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x ∧
          e ≫ p = CartesianMonoidalCategory.lift (nerveEdge f) (SSet.const b) ∧
          IsCocartesianEdge p e) ∧
    (∀ (b : B _⦋0⦌) (N : FinitePointed.{u})
      (c : simplicialLeftCone (nerve (Discrete (ULift.{u} (Fin N.arity)))) ⟶ M),
      (simplicialJoinInl (Δ[0] : SSet.{u}) _ ≫ c ≫ p).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0) = (ComposableArrows.mk₀ N, b) →
      (∀ i : ULift.{u} (Fin N.arity),
        IsCocartesianEdge p (coneEdge N i ≫ c) ∧
        coneEdge N i ≫ c ≫ p =
          CartesianMonoidalCategory.lift (nerveEdge (ρ N i)) (SSet.const b)) →
      IsRelativeLimitDiagram p c) ∧
    (∀ b : B _⦋0⦌,
      let fiberB : SSet.{u} :=
        pullback p (CartesianMonoidalCategory.lift (𝟙 FinitePointed.nerve.{u}) (SSet.const b))
      ∃ (_ : fiberB.Quasicategory), isInfinityOperad fiberB (pullback.snd _ _))
  (∀ (M : SSet.{u}) [M.Quasicategory] (p : M ⟶ FinitePointed.nerve.{u} ⊗ (Δ[1] : SSet.{u})),
    isOperadFamily (Δ[1] : SSet.{u}) M p →
      let A : SSet.{u} :=
        pullback (p ≫ CartesianMonoidalCategory.snd _ _)
          (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
      let B : SSet.{u} :=
        pullback (p ≫ CartesianMonoidalCategory.snd _ _)
          (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
      (∃ (_ : A.Quasicategory),
        isInfinityOperad A (pullback.fst _ _ ≫ p ≫ CartesianMonoidalCategory.fst _ _)) ∧
      (∃ (_ : B.Quasicategory),
        isInfinityOperad B (pullback.fst _ _ ≫ p ≫ CartesianMonoidalCategory.fst _ _))) ∧
  ∀ (O : SSet.{u}) [O.Quasicategory] (r : O ⟶ FinitePointed.nerve.{u}),
    isInfinityOperad O r → IsCategoricalFibration r →
      ∃ (_ : (O ⊗ (Δ[1] : SSet.{u})).Quasicategory),
        isOperadFamily (Δ[1] : SSet.{u}) (O ⊗ (Δ[1] : SSet.{u})) (r ⊗ₘ 𝟙 (Δ[1] : SSet.{u}))

end HASpec
