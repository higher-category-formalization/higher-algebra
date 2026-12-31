module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.WeakContractibility
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.InitialObjects
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits Opposite SSet
open HigherToposTheory (IsCocartesianEdge IsWeaklyContractible nerveEdge)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse IsPointed rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Definition 2.3.4.1 (September 2017, p. 274). An ∞-operad `p : O ⟶ N(Fin∗)` is
*reduced* if `O` is unital (Definition 2.3.1.1: for every `s` over `⟨0⟩` and `x` over `⟨1⟩`, the
nullary multimorphism space `Mul_O(∅, x)` is weakly contractible) and its underlying ∞-category
`O_{⟨1⟩}` is a contractible Kan complex.

Since no library predicate exists for comparison, the proposition characterizes the literal
definition `isReduced` by four checks:
* Equivalence with `IsPointed O` for the unitality condition (Proposition 2.3.1.4).
* Equivalence of the contractible-Kan-complex condition on `O_{⟨1⟩}` with `O_{⟨1⟩}` being nonempty
  with weakly contractible mapping spaces (matching the prose before Definition 2.3.4.1: unary
  operation spaces are trivial) and with `O_{⟨1⟩} ⟶ Δ[0]` being a categorical equivalence.
* Invariance of `isReduced` under equivalences of ∞-operads (maps of ∞-operads that are categorical
  equivalences).
* The commutative ∞-operad `𝟙 : N(Fin∗) ⟶ N(Fin∗)` is reduced.

The conditions of an ∞-operad are written as in Definition 2.1.1.10, inert edges as in Definition
2.1.2.3, and maps of ∞-operads as in Definition 2.1.2.7. -/
def reducedInfinityOperad : Prop :=
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
  let ρ (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) : N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
  let β (N : FinitePointed.{u}) : N ⟶ FinitePointed.obj 1 := ⟨Option.map fun _ ↦ ⟨0⟩, rfl⟩
  let one : FinitePointed.nerve.{u} _⦋0⦌ := ComposableArrows.mk₀ (FinitePointed.obj 1)
  let fiber {X S : SSet.{u}} (p : X ⟶ S) (T : S _⦋0⦌) : SSet.{u} :=
    pullback p (SSet.const T : (Δ[0] : SSet.{u}) ⟶ S)
  let mapOver {X : SSet.{u}} [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u})
      (x y : X _⦋0⦌) {M N : FinitePointed.{u}} (f : M ⟶ N) :
      (rightMappingSpace x y).Subcomplex :=
    { obj n := {s | ∀ v : ⦋0⦌ ⟶ n.unop,
        p.app (op ⦋1⦌) (rightMappingSpaceVertexEquiv x y ((rightMappingSpace x y).map v.op s)).edge =
          ComposableArrows.mk₁ f}
      map g s hs v := by simpa using hs (v ≫ g.unop) }
  let isInfinityOperad (X : SSet.{u}) [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u}) : Prop :=
    let over (x : X _⦋0⦌) (M : FinitePointed.{u}) : Prop :=
      p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M
    let edgeOver {x y : X _⦋0⦌} (e : Edge x y) {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
      p.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ f
    let cocartesian {x y : X _⦋0⦌} (e : Edge x y) : Prop :=
      IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge)
    let comparison {M N : FinitePointed.{u}} (f : M ⟶ N) (x y : X _⦋0⦌)
        (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)) : Prop :=
      ∃ φ : (mapOver p x y f : SSet.{u}) ⟶ ∏ᶜ fun i ↦ (mapOver p x (z i) (f ≫ ρ N i) : SSet.{u}),
        (∀ i, φ ≫ Pi.π _ i ≫ (mapOver p x (z i) (f ≫ ρ N i)).ι =
          (mapOver p x y f).ι ≫ rightMappingSpacePostcompose x (e i)) ∧
        HasSimplicialHomotopyInverse φ
    let c1 : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N), inert f →
      ∀ x, over x M → ∃ (y : X _⦋0⦌) (e : Edge x y), edgeOver e f ∧ cocartesian e
    let c2 : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N) (x y : X _⦋0⦌),
      over x M → over y N → ∀ (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        (∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)) → comparison f x y z e
    let c3 : Prop := ∀ (N : FinitePointed.{u}) (z : ULift.{u} (Fin N.arity) → X _⦋0⦌),
      (∀ i, over (z i) (FinitePointed.obj 1)) → ∃ (y : X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        over y N ∧ ∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)
    c1 ∧ c2 ∧ c3
  let inertEdge {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
    (∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ inert f) ∧
      IsCocartesianEdge p e
  let isOperadMap {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
    F ≫ q = p ∧ ∀ e : (Δ[1] : SSet.{u}) ⟶ X, inertEdge p e → inertEdge q (e ≫ F)
  let isUnital (X : SSet.{u}) [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u}) : Prop :=
    ∀ (s x : X _⦋0⦌), p.app (op ⦋0⦌) s = ComposableArrows.mk₀ (FinitePointed.obj 0) →
      p.app (op ⦋0⦌) x = one →
        IsWeaklyContractible (mapOver p s x (β (FinitePointed.obj 0)) : SSet.{u})
  let isReduced (X : SSet.{u}) [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u}) : Prop :=
    isUnital X p ∧ (fiber p one).KanComplex ∧ IsWeaklyContractible (fiber p one)
  (∀ (X : SSet.{u}) [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u}), isInfinityOperad X p →
    (isReduced X p ↔ IsPointed X ∧ (fiber p one).KanComplex ∧ IsWeaklyContractible (fiber p one)) ∧
    (isReduced X p ↔ isUnital X p ∧ Nonempty ((fiber p one) _⦋0⦌) ∧
      ∀ x y : (fiber p one) _⦋0⦌, IsWeaklyContractible (rightMappingSpace x y)) ∧
    (isReduced X p ↔ isUnital X p ∧
      categoricalEquivalences (stdSimplex.isTerminalObj₀.from (fiber p one)))) ∧
  (∀ (X Y : SSet.{u}) [X.Quasicategory] [Y.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u})
    (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y),
    isInfinityOperad X p → isInfinityOperad Y q → isOperadMap p q F → categoricalEquivalences F →
      (isReduced X p ↔ isReduced Y q)) ∧
  (isInfinityOperad FinitePointed.nerve.{u} (𝟙 _) ∧ isReduced FinitePointed.nerve.{u} (𝟙 _))

end HASpec
