module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.MonoidalModelCategories
public import HigherToposTheory.Chapter1.SimplicialGeometricComponents
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter3.MarkedMappingCoreCriterion
public import HigherToposTheory.Chapter4.NerveHomotopyTheorems
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

open CategoryTheory HigherAlgebra HomotopicalAlgebra Limits MonoidalCategory Opposite SSet
open HigherToposTheory (IsCocartesianEdge IsMonoidalModelCategory MarkedSSet MarkedSSetOver
  nerveEdge nerveProdComparison simplicialGeometricWeakEquivalences)
open HigherToposTheory.MarkedSSet (sharpMapOverPrecomp)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Proposition 2.2.5.7, p. 221. The marked product over smash makes
the ∞-operadic model category of ∞-preoperads a monoidal model category.

Use the cofibrations and weak equivalences of 2.1.4.6. The forgetful functor to marked
simplicial sets is strong monoidal. Its structural isomorphisms identify the unit with
a point over ⟨1⟩ and the tensor with the cartesian product over lexicographic
smash as in 2.2.5.5. An edge is marked precisely when both its projections are marked.
The morphism equation specifies this comparison
on maps as well. HTT A.3.1.2 requires the left Quillen bifunctor, a cofibrant unit and
right adjoints to tensoring on both sides. -/
def preoperadMonoidalModelCategory : Prop :=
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
  let POp := isPreoperad.FullSubcategory
  let marked (Z : POp) : Prop :=
    ∃ _ : Z.obj.left.obj.Quasicategory, isInfinityOperad Z.obj.left.obj Z.obj.hom.hom ∧
      Z.obj.left.marked = {e | inertEdge Z.obj.hom.hom e}
  let U : POp ⥤ MarkedSSet.{u} := isPreoperad.ι ⋙ Over.forget _
  let pair {m n : ℕ} (i : ULift.{u} (Fin m)) (j : ULift.{u} (Fin n)) :
      ULift.{u} (Fin (m * n)) := ⟨finProdFinEquiv (i.down, j.down)⟩
  ∀ (F : (FinitePointed.{u} × FinitePointed.{u}) ⥤ FinitePointed.{u})
    (h : ∀ M N, F.obj (M, N) = FinitePointed.obj (M.arity * N.arity)),
    (∀ {M M' N N' : FinitePointed.{u}} (f : M ⟶ M') (g : N ⟶ N')
      (i : ULift.{u} (Fin M.arity)) (j : ULift.{u} (Fin N.arity)),
      let k := eqToHom (h M N).symm ≫ F.map (CategoryTheory.Prod.mkHom f g) ≫ eqToHom (h M' N')
      k.toFun (some (pair i j)) =
        ((f.toFun (some i)).bind fun a ↦ (g.toFun (some j)).map (pair a))) →
    ∀ M : ModelCategory POp, letI := M
      (∀ ⦃A B : POp⦄ (f : A ⟶ B), Cofibration f ↔ Mono f.hom.left.hom) →
      (∀ ⦃A B : POp⦄ (f : A ⟶ B), WeakEquivalence f ↔
        ∀ Z : POp, marked Z →
          simplicialGeometricWeakEquivalences (sharpMapOverPrecomp f.hom Z.obj)) →
      ∃ T : MonoidalCategory POp, letI := T
        IsMonoidalModelCategory POp ∧ ∃ c : U.CoreMonoidal,
          c.εIso.hom.hom ≫ (𝟙_ POp).obj.hom.hom =
            SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1)) ∧
          (∀ A B : POp, (c.μIso A B).hom.hom ≫ (A ⊗ B).obj.hom.hom =
            (A.obj.hom.hom ⊗ₘ B.obj.hom.hom) ≫ nerveProdComparison _ _ ≫ nerveMap F) ∧
          ∀ ⦃A A' B B' : POp⦄ (i : A ⟶ A') (j : B ⟶ B'),
            (i.hom.left ⊗ₘ j.hom.left) ≫ (c.μIso A' B').hom =
              (c.μIso A B).hom ≫ (i ⊗ₘ j).hom.left

end HASpec
