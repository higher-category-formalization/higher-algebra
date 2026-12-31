module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.SimplicialGeometricComponents
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter3.MarkedMappingCoreCriterion
public import HigherToposTheory.Chapter4.NerveHomotopyTheorems
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
public import Mathlib.CategoryTheory.Widesubcategory
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd)
open HigherToposTheory (IsCocartesianEdge MarkedSSet MarkedSSetOver nerveEdge nerveProdComparison
  simplicialGeometricWeakEquivalences)
open HigherToposTheory.MarkedSSet (sharpMapOverPrecomp)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Corollary 2.3.1.7, p. 245, with Hub erratum #4442.

The correction uses the point over ⟨1⟩ as in 2.2.5.13(d). Both projections identify the
corresponding products with E₀♮, and tensoring the point inclusion on either side with
the identity of E₀♮ gives a weak equivalence of ∞-preoperads.

The printed point over ⟨0⟩ fails on both sides. Its products admit maps to the ∞-operad
with just one vertex over ⟨0⟩. Neither E₀♮ nor its tensor square admits such a map.
Both printed arrows fail the weak equivalence test.

Use the marked product over smash (2.2.5.5) and test precomposition on the sharp
mapping spaces into every naturally marked ∞-operad (2.1.4.6). -/
def pointedOperadTensorUnit : Prop :=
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
  let isPreoperad : ObjectProperty (MarkedSSetOver FinitePointed.nerve.{u}) := fun X ↦
    ∀ e ∈ X.left.marked, ∃ (M N : FinitePointed.{u}) (f : M ⟶ N),
      e ≫ X.hom.hom = nerveEdge f ∧ inert f
  let natural (X : SSet.{u}) (p : X ⟶ FinitePointed.nerve.{u}) :=
    MarkedSSetOver.mk (MarkedSSet.ofEdges X {e | inertEdge p e}) p
  let weak {A B : MarkedSSetOver FinitePointed.nerve.{u}} (f : A ⟶ B) : Prop :=
    ∀ (O : SSet.{u}) [O.Quasicategory] (p : O ⟶ FinitePointed.nerve.{u}), isInfinityOperad O p →
      simplicialGeometricWeakEquivalences (sharpMapOverPrecomp f (natural O p))
  let point (n : ℕ) : MarkedSSetOver FinitePointed.nerve.{u} :=
    MarkedSSetOver.mk (MarkedSSet.flat.obj Δ[0])
      (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj n)))
  let W : MorphismProperty FinitePointed.{u} := fun M N f ↦
    ∀ (i : ULift.{u} (Fin N.arity)) (x y : Option (ULift.{u} (Fin M.arity))),
      f.toFun x = some i → f.toFun y = some i → x = y
  let pair {m n : ℕ} (i : ULift.{u} (Fin m)) (j : ULift.{u} (Fin n)) :
      ULift.{u} (Fin (m * n)) := ⟨finProdFinEquiv (i.down, j.down)⟩
  ∃ _ : W.IsMultiplicative,
    let E₀ : SSet.{u} := nerve (WideSubcategory W)
    let incl : E₀ ⟶ FinitePointed.nerve.{u} := nerveMap (wideSubcategoryInclusion W)
    isInfinityOperad E₀ incl ∧
    ∀ (F : (FinitePointed.{u} × FinitePointed.{u}) ⥤ FinitePointed.{u})
      (h : ∀ M N, F.obj (M, N) = FinitePointed.obj (M.arity * N.arity)),
      (∀ {M M' N N' : FinitePointed.{u}} (f : M ⟶ M') (g : N ⟶ N')
        (i : ULift.{u} (Fin M.arity)) (j : ULift.{u} (Fin N.arity)),
        let k := eqToHom (h M N).symm ≫ F.map (CategoryTheory.Prod.mkHom f g) ≫ eqToHom (h M' N')
        k.toFun (some (pair i j)) =
          ((f.toFun (some i)).bind fun a ↦ (g.toFun (some j)).map (pair a))) →
      let smash := nerveProdComparison _ _ ≫ nerveMap F
      let tensor (A B : MarkedSSetOver FinitePointed.nerve.{u}) :=
        MarkedSSetOver.mk (A.left ⊗ B.left) ((A.hom.hom ⊗ₘ B.hom.hom) ≫ smash)
      let E := natural E₀ incl
      let L (n : ℕ) := tensor (point n) E
      let R (n : ℕ) := tensor E (point n)
      let T := tensor E E
      let legs (n : ℕ) (test : ∀ {A B : MarkedSSetOver FinitePointed.nerve.{u}}, (A ⟶ B) → Prop) :=
        isPreoperad (point n) ∧ isPreoperad (L n) ∧ isPreoperad (R n) ∧
        ∃ (i : point n ⟶ E) (l : L n ⟶ T) (r : R n ⟶ T),
          i.left.hom = SSet.const (ComposableArrows.mk₀ ⟨FinitePointed.obj n⟩) ∧
          l.left = i.left ⊗ₘ 𝟙 E.left ∧ r.left = 𝟙 E.left ⊗ₘ i.left ∧ test l ∧ test r
      isPreoperad E ∧ isPreoperad T ∧
      (∃ (l : L 1 ≅ E) (r : R 1 ≅ E),
        l.hom.left.hom = snd _ _ ∧ r.hom.left.hom = fst _ _) ∧
      legs 1 weak ∧
      isInfinityOperad (Δ[0] : SSet.{u}) (point 0).hom.hom ∧
      Nonempty (L 0 ⟶ point 0) ∧ Nonempty (R 0 ⟶ point 0) ∧
      IsEmpty (E ⟶ point 0) ∧ IsEmpty (T ⟶ point 0) ∧
      legs 0 (fun {_ _} f ↦ ¬ weak f)

end HASpec
