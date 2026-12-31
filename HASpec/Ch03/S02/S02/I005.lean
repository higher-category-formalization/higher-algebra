module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalClosed Opposite SSet
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration IsLimitDiagram evalAtVertex
  fullSubcategory nerveEdge overMappingSpace overMappingSpaceVertexEquiv simplicialLeftCone
  simplicialLeftConeDiagram)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Corollary 3.2.2.5 (p. 359). Let `r : O ⟶ N(Fin∗)` be an ∞-operad, let
`p : C ⟶ O` be a coCartesian fibration of ∞-operads, and let `K` be a simplicial set. For each
vertex `X` of `O`, evaluation at `X` induces a functor `ev X : Alg_{/O}(C) ⟶ C_X` into the strict
fiber `C_X` of `p` over `X`.

The printed hypothesis asks that for every object `X ∈ O⊗` the fiber `C_X` admits `K`-indexed
limits. By Proposition 2.1.2.12, for `X` over `⟨n⟩` the fiber `C_X` is equivalent to the finite
product of the fibers `C_{X_i}` for `X_i` over `⟨1⟩`, so this condition is equivalent to asking
that `C_X` admits `K`-indexed limits for every `X` over `⟨1⟩`. The first clause states this
equivalence explicitly.

Under this hypothesis:
* (1) `Alg_{/O}(C)` admits `K`-indexed limits.
* (2) An arbitrary cone `q' : K^◁ ⟶ Alg_{/O}(C)` is a limit diagram if and only if for every
  object `X` of `O` over `⟨1⟩`, the composite `q' ≫ ev X : K^◁ ⟶ C_X` is a limit diagram. In
  particular, each evaluation functor `ev X` (for `X` over `⟨1⟩`) preserves `K`-indexed limits.

The three conditions of an ∞-operad are written out as in Definition 2.1.1.10. Condition (2) is
asked for every choice of coCartesian lifts of the maps `ρⁱ`. Inert edges are written out as in
Definition 2.1.2.3, and coCartesian fibrations of ∞-operads as in Definition 2.1.2.13. -/
def relativeAlgebraLimits : Prop :=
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
  let Fun {P X S : SSet.{u}} (a : P ⟶ S) (p : X ⟶ S) : SSet.{u} :=
    overMappingSpace (Over.mk a) (Over.mk p)
  let map {P X S : SSet.{u}} {a : P ⟶ S} {p : X ⟶ S} (F : (Fun a p) _⦋0⦌) : P ⟶ X :=
    (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk p) F).left
  let AlgOver {X O : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (p : X ⟶ O) :
      (Fun (𝟙 O) p).Subcomplex :=
    fullSubcategory (Fun (𝟙 O) p) fun F ↦
      isOperadMap r (p ≫ r) (map (HomotopyCategory.objEquiv F))
  let fiber {X O : SSet.{u}} (p : X ⟶ O) (X₀ : O _⦋0⦌) : SSet.{u} :=
    pullback p (SSet.const X₀ : (Δ[0] : SSet.{u}) ⟶ O)
  let admitsLimits (K E : SSet.{u}) : Prop :=
    ∀ d : K ⟶ E, ∃ d' : simplicialLeftCone K ⟶ E,
      simplicialLeftConeDiagram.app K ≫ d' = d ∧ IsLimitDiagram d'
  let one : FinitePointed.nerve.{u} _⦋0⦌ := ComposableArrows.mk₀ (FinitePointed.obj 1)
  ∀ (O C : SSet.{u}) [O.Quasicategory] [C.Quasicategory]
    (r : O ⟶ FinitePointed.nerve.{u}) (p : C ⟶ O),
    isInfinityOperad O r → isOperadCocartesianFibration r p →
      ∃ ev : ∀ X : O _⦋0⦌, (AlgOver r p : SSet.{u}) ⟶ fiber p X,
        (∀ X : O _⦋0⦌, ev X ≫ pullback.fst p _ =
          (AlgOver r p).ι ≫ pullback.fst _ _ ≫ evalAtVertex X C) ∧
        ∀ K : SSet.{u},
          ((∀ X : O _⦋0⦌, r.app (op ⦋0⦌) X = one → admitsLimits K (fiber p X)) ↔
            (∀ X : O _⦋0⦌, admitsLimits K (fiber p X))) ∧
          ((∀ X : O _⦋0⦌, r.app (op ⦋0⦌) X = one → admitsLimits K (fiber p X)) →
            admitsLimits K (AlgOver r p : SSet.{u}) ∧
            ∀ q' : simplicialLeftCone K ⟶ (AlgOver r p : SSet.{u}),
              IsLimitDiagram q' ↔
                ∀ X : O _⦋0⦌, r.app (op ⦋0⦌) X = one → IsLimitDiagram (q' ≫ ev X))

end HASpec
