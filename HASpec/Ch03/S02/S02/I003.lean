module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalClosed Opposite SSet
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration evalAtVertex fullSubcategory
  nerveEdge overMappingSpace overMappingSpaceVertexEquiv simplicialLeftCone
  simplicialLeftConeDiagram)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Corollary 3.2.2.3 (p. 358). Let `r : O ⟶ N(Fin∗)` be an ∞-operad, let
`u : C ⟶ O` and `v : D ⟶ O` be coCartesian fibrations of ∞-operads, and let `p : C ⟶ D` be a
fibration of ∞-operads with `p ≫ v = u` which carries `u`-coCartesian edges to `v`-coCartesian
edges (i.e., `p` is an `O`-monoidal functor / morphism of coCartesian fibrations over `O`, as
required by the proof's invocation of HTT Corollary 4.3.1.15 and omitted from the printed display).
Postcomposition with `p` induces a map `q : Alg_{/O}(C) ⟶ Alg_{/O}(D)` between the ∞-categories of
`O`-algebra objects over `O` (Definition 2.1.3.1), and evaluation at each vertex `X` of `O` induces
`evC X : Alg_{/O}(C) ⟶ C_X` and `evD X : Alg_{/O}(D) ⟶ D_X` into the strict fibers `C_X` and `D_X`,
with `pX X : C_X ⟶ D_X` induced by `p`.

Suppose given a commutative square with `f : K ⟶ Alg_{/O}(C)` and `g : K^◁ ⟶ Alg_{/O}(D)` over
`q`, such that for every object `X` of `O` over `⟨1⟩`, the evaluated diagram `f ≫ evC X : K ⟶ C_X`
and `g ≫ evD X : K^◁ ⟶ D_X` admits an extension `h : K^◁ ⟶ C_X` compatible with `g ≫ evD X` which
is a `pX X`-limit diagram.

Then:
* (1) There exists an extension `f' : K^◁ ⟶ Alg_{/O}(C)` of `f` compatible with `g` which is a
  `q`-limit diagram.
* (2) An arbitrary extension `f' : K^◁ ⟶ Alg_{/O}(C)` of `f` compatible with `g` is a `q`-limit
  diagram if and only if for every object `X` of `O` over `⟨1⟩`, the evaluated cone
  `f' ≫ evC X : K^◁ ⟶ C_X` is a `pX X`-limit diagram (fixing the minor printed typo `K^◁ → C` for
  `K^◁ → C_X` in part (2)).

The three conditions of an ∞-operad are written out as in Definition 2.1.1.10. Condition (2) is
asked for every choice of coCartesian lifts of the maps `ρⁱ`. Inert edges are written out as in
Definition 2.1.2.3, fibrations of ∞-operads as in Definition 2.1.2.10, and coCartesian fibrations
of ∞-operads as in Definition 2.1.2.13. -/
def relativeAlgebraRelativeLimits : Prop :=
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
  let isOperadFibration {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
    isOperadMap p q F ∧ IsCategoricalFibration F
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
  let one : FinitePointed.nerve.{u} _⦋0⦌ := ComposableArrows.mk₀ (FinitePointed.obj 1)
  ∀ (O C D : SSet.{u}) [O.Quasicategory] [C.Quasicategory] [D.Quasicategory]
    (r : O ⟶ FinitePointed.nerve.{u}) (u : C ⟶ O) (v : D ⟶ O) (p : C ⟶ D),
    isInfinityOperad O r → isOperadCocartesianFibration r u → isOperadCocartesianFibration r v →
    ∀ (hpv : p ≫ v = u), isOperadFibration (u ≫ r) (v ≫ r) p →
      (∀ e : (Δ[1] : SSet.{u}) ⟶ C, IsCocartesianEdge u e → IsCocartesianEdge v (e ≫ p)) →
      let pX (X : O _⦋0⦌) : fiber u X ⟶ fiber v X :=
        pullback.lift (pullback.fst u _ ≫ p) (pullback.snd u _)
          (by rw [Category.assoc, hpv, pullback.condition])
      ∃ (q : (AlgOver r u : SSet.{u}) ⟶ (AlgOver r v : SSet.{u}))
        (evC : ∀ X : O _⦋0⦌, (AlgOver r u : SSet.{u}) ⟶ fiber u X)
        (evD : ∀ X : O _⦋0⦌, (AlgOver r v : SSet.{u}) ⟶ fiber v X),
        q ≫ (AlgOver r v).ι ≫ pullback.fst _ _ =
          (AlgOver r u).ι ≫ pullback.fst _ _ ≫ (ihom O).map p ∧
        (∀ X : O _⦋0⦌, evC X ≫ pullback.fst u _ =
          (AlgOver r u).ι ≫ pullback.fst _ _ ≫ evalAtVertex X C) ∧
        (∀ X : O _⦋0⦌, evD X ≫ pullback.fst v _ =
          (AlgOver r v).ι ≫ pullback.fst _ _ ≫ evalAtVertex X D) ∧
        ∀ (K : SSet.{u}) (f : K ⟶ (AlgOver r u : SSet.{u}))
          (g : simplicialLeftCone K ⟶ (AlgOver r v : SSet.{u})),
          simplicialLeftConeDiagram.app K ≫ g = f ≫ q →
          (∀ X : O _⦋0⦌, r.app (op ⦋0⦌) X = one →
            ∃ h : simplicialLeftCone K ⟶ fiber u X,
              simplicialLeftConeDiagram.app K ≫ h = f ≫ evC X ∧
              h ≫ pX X = g ≫ evD X ∧
              IsRelativeLimitDiagram (pX X) h) →
          (∃ f' : simplicialLeftCone K ⟶ (AlgOver r u : SSet.{u}),
            simplicialLeftConeDiagram.app K ≫ f' = f ∧
            f' ≫ q = g ∧
            IsRelativeLimitDiagram q f') ∧
          ∀ f' : simplicialLeftCone K ⟶ (AlgOver r u : SSet.{u}),
            simplicialLeftConeDiagram.app K ≫ f' = f →
            f' ≫ q = g →
            (IsRelativeLimitDiagram q f' ↔
              ∀ X : O _⦋0⦌, r.app (op ⦋0⦌) X = one →
                IsRelativeLimitDiagram (pX X) (f' ≫ evC X))

end HASpec
