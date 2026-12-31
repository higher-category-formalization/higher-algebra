module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra Limits MonoidalCategory Opposite SSet
open HigherToposTheory (IsCocartesianEdge IsEquivalenceEdge nerveEdge simplicialLeftCone
  simplicialLeftConeFunctor simplicialLeftConePoint)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv simplicialJoinStdIso)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Definition 2.3.2.10 (pp. 253–254). Let `C` be an ∞-category. A `C`-family
of ∞-operads is a categorical fibration `p : O ⟶ C ⊗ N(Fin∗)` satisfying:
(a) For every `c : C _⦋0⦌`, `x : O _⦋0⦌` over `(c, M)`, and inert morphism `α : M ⟶ N` in `Fin∗`,
    there exists a `p`-coCartesian edge `e : Δ[1] ⟶ O` starting at `x` and lying over
    `(SSet.const c, nerveEdge α)` (i.e. inside the fiber `O_c`).
    An edge `e` of `O` is called inert if it is `p`-coCartesian, its image in `N(Fin∗)` is inert,
    and its image in `C` is an equivalence.
(b) For every `x : O _⦋0⦌` over `(c, N)` and inert edges `f i : x ⟶ xᵢ` in `O_c` covering
    `ρⁱ : N ⟶ ⟨1⟩` (`1 ≤ i ≤ N.arity`), the edges `{f i}` uniquely determine a left cone
    `⟨n⟩°◁ ⟶ O` which is a `p`-limit diagram.
(c) For every `c : C _⦋0⦌`, the fiber `O_c ⟶ N(Fin∗)` is an ∞-operad.

The definition prints no theorem claim. The checks below verify non-vacuity and immediate
consequences: `𝟙 (C ⊗ N(Fin∗))` is a `C`-family of ∞-operads for every quasicategory `C`, the
total space of any `C`-family is a quasicategory, and every degenerate edge of a `C`-family is
inert. -/
def familyOfInfinityOperads : Prop :=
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
  ∀ (C : SSet.{u}) [C.Quasicategory],
    isFamilyOfOperads C (𝟙 (C ⊗ FinitePointed.nerve.{u})) ∧
      ∀ (O : SSet.{u}) (p : O ⟶ C ⊗ FinitePointed.nerve.{u}),
        isFamilyOfOperads C p →
        O.Quasicategory ∧ ∀ x : O _⦋0⦌, isFamilyInertEdge p (SSet.const x)

end HASpec
