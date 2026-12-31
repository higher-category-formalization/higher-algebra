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
open HigherToposTheory (IsCocartesianEdge evalAtVertex fullSubcategory nerveEdge
  overMappingSpace overMappingSpaceVertexEquiv simplicialLeftCone simplicialLeftConeDiagram)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Proposition 3.2.2.1 (p. 357). Let `r : O ⟶ N(Fin∗)` be an ∞-operad, and let
`p : C ⟶ D` be a fibration of ∞-operads (with structure maps `sC : C ⟶ N(Fin∗)` and
`sD : D ⟶ N(Fin∗)`). Postcomposition with `p` induces a map `q : Alg_O(C) ⟶ Alg_O(D)` between the
∞-categories of `O`-algebra objects (Definition 2.1.2.7), uniquely determined by its composite
with the inclusions into `Fun(O, D)`.

Suppose given a commutative square with `f : K ⟶ Alg_O(C)` and `g : K^◁ ⟶ Alg_O(D)` over `q`,
such that for every object `X` of the underlying ∞-category of `O` (i.e. `r X = ⟨1⟩`), the
evaluated diagram `f_X : K ⟶ C` and `g_X : K^◁ ⟶ D` admits an extension `h : K^◁ ⟶ C` compatible
with `g_X` which is a `p`-limit diagram (with respect to the full map `p : C ⟶ D`, as emphasized
in Warning 3.2.2.2; note that `h ≫ p = g_X` automatically forces `h` to take values in the
underlying ∞-category `C_{⟨1⟩}`).

Then:
* (1) There exists an extension `f' : K^◁ ⟶ Alg_O(C)` of `f` compatible with `g` which is a
  `q`-limit diagram.
* (2) An arbitrary extension `f' : K^◁ ⟶ Alg_O(C)` of `f` compatible with `g` is a `q`-limit
  diagram if and only if for every object `X` of `O` over `⟨1⟩`, the evaluated cone
  `f' ≫ evC X : K^◁ ⟶ C` is a `p`-limit diagram.

The three conditions of an ∞-operad are written out as in Definition 2.1.1.10. Condition (2) is
asked for every choice of coCartesian lifts of the maps `ρⁱ`. Inert edges are written out as in
Definition 2.1.2.3, and fibrations of ∞-operads as in Definition 2.1.2.10. -/
def algebraRelativeLimits : Prop :=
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
  let Fun {P X S : SSet.{u}} (a : P ⟶ S) (p : X ⟶ S) : SSet.{u} :=
    overMappingSpace (Over.mk a) (Over.mk p)
  let map {P X S : SSet.{u}} {a : P ⟶ S} {p : X ⟶ S} (F : (Fun a p) _⦋0⦌) : P ⟶ X :=
    (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk p) F).left
  let Alg {P X : SSet.{u}} (s : P ⟶ FinitePointed.nerve.{u}) (q : X ⟶ FinitePointed.nerve.{u}) :
      (Fun s q).Subcomplex :=
    fullSubcategory (Fun s q) fun F ↦ isOperadMap s q (map (HomotopyCategory.objEquiv F))
  let one : FinitePointed.nerve.{u} _⦋0⦌ := ComposableArrows.mk₀ (FinitePointed.obj 1)
  ∀ (O C D : SSet.{u}) [O.Quasicategory] [C.Quasicategory] [D.Quasicategory]
    (r : O ⟶ FinitePointed.nerve.{u}) (sC : C ⟶ FinitePointed.nerve.{u})
    (sD : D ⟶ FinitePointed.nerve.{u}) (p : C ⟶ D),
    isInfinityOperad O r → isInfinityOperad C sC → isInfinityOperad D sD →
    isOperadFibration sC sD p →
      let evC (X : O _⦋0⦌) : (Alg r sC : SSet.{u}) ⟶ C :=
        (Alg r sC).ι ≫ pullback.fst _ _ ≫ evalAtVertex X C
      let evD (X : O _⦋0⦌) : (Alg r sD : SSet.{u}) ⟶ D :=
        (Alg r sD).ι ≫ pullback.fst _ _ ≫ evalAtVertex X D
      ∃ q : (Alg r sC : SSet.{u}) ⟶ (Alg r sD : SSet.{u}),
        q ≫ (Alg r sD).ι ≫ pullback.fst _ _ =
          (Alg r sC).ι ≫ pullback.fst _ _ ≫ (ihom O).map p ∧
        ∀ (K : SSet.{u}) (f : K ⟶ (Alg r sC : SSet.{u}))
          (g : simplicialLeftCone K ⟶ (Alg r sD : SSet.{u})),
          simplicialLeftConeDiagram.app K ≫ g = f ≫ q →
          (∀ X : O _⦋0⦌, r.app (op ⦋0⦌) X = one →
            ∃ h : simplicialLeftCone K ⟶ C,
              simplicialLeftConeDiagram.app K ≫ h = f ≫ evC X ∧
              h ≫ p = g ≫ evD X ∧
              IsRelativeLimitDiagram p h) →
          (∃ f' : simplicialLeftCone K ⟶ (Alg r sC : SSet.{u}),
            simplicialLeftConeDiagram.app K ≫ f' = f ∧
            f' ≫ q = g ∧
            IsRelativeLimitDiagram q f') ∧
          ∀ f' : simplicialLeftCone K ⟶ (Alg r sC : SSet.{u}),
            simplicialLeftConeDiagram.app K ≫ f' = f →
            f' ≫ q = g →
            (IsRelativeLimitDiagram q f' ↔
              ∀ X : O _⦋0⦌, r.app (op ⦋0⦌) X = one → IsRelativeLimitDiagram p (f' ≫ evC X))

end HASpec
