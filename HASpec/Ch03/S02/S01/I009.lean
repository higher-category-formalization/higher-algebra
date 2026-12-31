module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.InitialObjects
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits Opposite SSet
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration IsEquivalenceEdge fullSubcategory
  nerveEdge overMappingSpace overMappingSpaceVertexEquiv)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse IsInitial rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Corollary 3.2.1.9 (p. 356). Let `p : X ⟶ N(Fin∗)` be a symmetric monoidal
∞-category with underlying ∞-category `C = X_{⟨1⟩}`, and let `CAlg` be the ∞-category of
commutative algebra objects of `X` (Definition 2.1.3.1: sections `A : N(Fin∗) ⟶ X` of `p` that
preserve inert edges).

For a commutative algebra object `A : N(Fin∗) ⟶ X`, let `β₀ : ⟨0⟩ ⟶ ⟨1⟩` be the unique active map
in `Fin∗`. A morphism `u : Δ[1] ⟶ C` in the underlying ∞-category `C` represents the unit map
`1 ⟶ A` (`isUnitMap A u`) if there is a `2`-simplex `σ : Δ[2] ⟶ X` covering `s₁(β₀)` whose `01`-edge
is a `p`-coCartesian lift of `β₀` (exhibiting its target as the unit object `1`), whose `02`-edge
is `nerveEdge β₀ ≫ A`, and whose `12`-edge is `u ≫ j` (where `j : C ⟶ X` is the fiber inclusion).

The corollary asserts:
* `CAlg` admits an initial object.
* For every commutative algebra object `A ∈ CAlg`, a unit map `u : 1 ⟶ A` in `C` exists, and for
  every such `u`, `A` is an initial object of `CAlg` if and only if `u` is an equivalence in `C`. -/
def commutativeAlgebraInitial : Prop :=
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
  let ρ (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) : N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
  let β₀ : FinitePointed.obj 0 ⟶ FinitePointed.obj 1 := ⟨Option.map fun _ ↦ ⟨0⟩, rfl⟩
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
  let isSymmetricMonoidal (X : SSet.{u}) [X.Quasicategory]
      (p : X ⟶ FinitePointed.nerve.{u}) : Prop :=
    IsCocartesianFibration p ∧ isInfinityOperad X p
  let inertEdge {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
    (∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ inert f) ∧
      IsCocartesianEdge p e
  let isOperadMap {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
    F ≫ q = p ∧ ∀ e : (Δ[1] : SSet.{u}) ⟶ X, inertEdge p e → inertEdge q (e ≫ F)
  ∀ (X : SSet.{u}) [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u}),
    isSymmetricMonoidal X p →
      let C : SSet.{u} :=
        pullback p (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1)) :
          (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve)
      let j : C ⟶ X := pullback.fst _ _
      let FunOver : SSet.{u} := overMappingSpace (Over.mk (𝟙 FinitePointed.nerve.{u})) (Over.mk p)
      let mapOver (F : FunOver _⦋0⦌) : FinitePointed.nerve.{u} ⟶ X :=
        (overMappingSpaceVertexEquiv (Over.mk (𝟙 FinitePointed.nerve.{u})) (Over.mk p) F).left
      let CAlg : FunOver.Subcomplex :=
        fullSubcategory FunOver fun F ↦
          isOperadMap (𝟙 FinitePointed.nerve.{u}) p (mapOver (HomotopyCategory.objEquiv F))
      let isUnitMap (A : FinitePointed.nerve.{u} ⟶ X) (u : (Δ[1] : SSet.{u}) ⟶ C) : Prop :=
        ∃ σ : (Δ[2] : SSet.{u}) ⟶ X,
          IsCocartesianEdge p (stdSimplex.δ 2 ≫ σ) ∧
          stdSimplex.δ 1 ≫ σ = nerveEdge β₀ ≫ A ∧
          stdSimplex.δ 0 ≫ σ = u ≫ j ∧
          σ ≫ p = stdSimplex.σ 1 ≫ nerveEdge β₀
      (∃ A : (CAlg : SSet.{u}) _⦋0⦌, IsInitial (CAlg : SSet.{u}) A) ∧
      ∀ A : (CAlg : SSet.{u}) _⦋0⦌,
        (∃ u : (Δ[1] : SSet.{u}) ⟶ C, isUnitMap (mapOver A.1) u) ∧
        ∀ u : (Δ[1] : SSet.{u}) ⟶ C, isUnitMap (mapOver A.1) u →
          (IsInitial (CAlg : SSet.{u}) A ↔ IsEquivalenceEdge u)

end HASpec
