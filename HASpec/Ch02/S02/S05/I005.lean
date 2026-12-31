module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter1.SimplicialGeometricComponents
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter3.MarkedMappingCoreCriterion
public import HigherToposTheory.Chapter4.NerveHomotopyTheorems
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift)
open HigherToposTheory (IsCocartesianEdge MarkedSSet MarkedSSetOver fullSubcategory nerveEdge
  nerveProdComparison overMappingSpace overMappingSpaceVertexEquiv simplicialGeometricWeakEquivalences)
open HigherToposTheory.MarkedSSet (sharpMapOverPrecomp)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Notation 2.2.5.5 and the following paragraph, p. 221.
The marked product of two ∞-preoperads, over the lexicographic smash map of 2.2.5.1, is
an ∞-preoperad. An edge of the product is marked exactly when both projections are marked.

A bifunctor exhibits a tensor product exactly when its induced map from the marked product
to the naturally marked target is a weak equivalence. Equivalently, tensor products are
fibrant replacements of the marked product, allowing an isomorphism of the target over
the base. We use the mapping space test and characterization of fibrant objects of 2.1.4.6.
A replacement here is a weak equivalence to a fibrant object. -/
def preoperadSmashAndTensorProduct : Prop :=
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
  let Fun {P X S : SSet.{u}} (a : P ⟶ S) (p : X ⟶ S) : SSet.{u} :=
    overMappingSpace (Over.mk a) (Over.mk p)
  let map {P X S : SSet.{u}} {a : P ⟶ S} {p : X ⟶ S} (F : (Fun a p) _⦋0⦌) : P ⟶ X :=
    (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk p) F).left
  let Alg {P X : SSet.{u}} (s : P ⟶ FinitePointed.nerve.{u}) (q : X ⟶ FinitePointed.nerve.{u}) :
      (Fun s q).Subcomplex :=
    fullSubcategory (Fun s q) fun F ↦ isOperadMap s q (map (HomotopyCategory.objEquiv F))
  let isPreoperad : ObjectProperty (MarkedSSetOver FinitePointed.nerve.{u}) := fun X ↦
    ∀ e ∈ X.left.marked, ∃ (M N : FinitePointed.{u}) (f : M ⟶ N),
      e ≫ X.hom.hom = nerveEdge f ∧ inert f
  let natural (X : SSet.{u}) (p : X ⟶ FinitePointed.nerve.{u}) :=
    MarkedSSetOver.mk (MarkedSSet.ofEdges X {e | inertEdge p e}) p
  let weak {A B : MarkedSSetOver FinitePointed.nerve.{u}} (f : A ⟶ B) : Prop :=
    ∀ (O : SSet.{u}) [O.Quasicategory] (p : O ⟶ FinitePointed.nerve.{u}), isInfinityOperad O p →
      simplicialGeometricWeakEquivalences (sharpMapOverPrecomp f (natural O p))
  let fibrant (A : MarkedSSetOver FinitePointed.nerve.{u}) : Prop :=
    ∃ (O : SSet.{u}) (_ : O.Quasicategory) (p : O ⟶ FinitePointed.nerve.{u}),
      isInfinityOperad O p ∧ Nonempty (A ≅ natural O p)
  let pair {m n : ℕ} (i : ULift.{u} (Fin m)) (j : ULift.{u} (Fin n)) :
      ULift.{u} (Fin (m * n)) := ⟨finProdFinEquiv (i.down, j.down)⟩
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
    (∀ A B, isPreoperad A → isPreoperad B → isPreoperad (tensor A B)) ∧
    ∀ (P Q : SSet.{u}) [P.Quasicategory] [Q.Quasicategory]
      (p : P ⟶ FinitePointed.nerve.{u}) (q : Q ⟶ FinitePointed.nerve.{u}),
      isInfinityOperad P p → isInfinityOperad Q q →
      let source := tensor (natural P p) (natural Q q)
      let base := (p ⊗ₘ q) ≫ smash
      let bifunctor {X : SSet.{u}} (s : X ⟶ FinitePointed.nerve.{u}) (g : P ⊗ Q ⟶ X) : Prop :=
        g ≫ s = base ∧ ∀ (α : (Δ[1] : SSet.{u}) ⟶ P) (β : (Δ[1] : SSet.{u}) ⟶ Q),
          inertEdge p α → inertEdge q β → inertEdge s (lift α β ≫ g)
      let BiFunc {X : SSet.{u}} (s : X ⟶ FinitePointed.nerve.{u}) : (Fun base s).Subcomplex :=
        fullSubcategory (Fun base s) fun g ↦ bifunctor s (map (HomotopyCategory.objEquiv g))
      let precomp {T X : SSet.{u}} (t : T ⟶ FinitePointed.nerve.{u}) (f : P ⊗ Q ⟶ T)
          (s : X ⟶ FinitePointed.nerve.{u})
          (θ : (Alg t s : SSet.{u}) ⟶ (BiFunc s : SSet.{u})) : Prop :=
        θ ≫ (BiFunc s).ι ≫ pullback.fst _ _ =
          (Alg t s).ι ≫ pullback.fst _ _ ≫ (pre f).app X
      let exhibitsTensorProduct {T : SSet.{u}} (t : T ⟶ FinitePointed.nerve.{u})
          (f : P ⊗ Q ⟶ T) : Prop :=
        ∀ (X : SSet.{u}) [X.Quasicategory] (s : X ⟶ FinitePointed.nerve.{u}),
          isInfinityOperad X s → ∃ θ, precomp t f s θ ∧ categoricalEquivalences θ
      isPreoperad source ∧
      (∀ (R : SSet.{u}) [R.Quasicategory] (r : R ⟶ FinitePointed.nerve.{u}),
        isInfinityOperad R r → ∀ f : P ⊗ Q ⟶ R, bifunctor r f →
        ∃ φ : source ⟶ natural R r, φ.left.hom = f ∧ (exhibitsTensorProduct r f ↔ weak φ)) ∧
      ∀ (Z : MarkedSSetOver FinitePointed.nerve.{u}), isPreoperad Z → ∀ φ : source ⟶ Z,
        weak φ ∧ fibrant Z ↔
          ∃ (R : SSet.{u}) (_ : R.Quasicategory) (r : R ⟶ FinitePointed.nerve.{u})
            (e : Z ≅ natural R r), isInfinityOperad R r ∧
            bifunctor r (φ ≫ e.hom).left.hom ∧ exhibitsTensorProduct r (φ ≫ e.hom).left.hom

end HASpec
