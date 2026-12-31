module

public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.SimplicialFactorizations
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

@[expose] public section

open CategoryTheory MonoidalCategory Limits MonoidalClosed Opposite SSet HigherToposTheory
open CartesianMonoidalCategory (lift fst snd)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HASpec

/-- Higher Algebra, Lemma 2.4.4.4, p. 305. The base L is the left cone on a finite
discrete simplicial set S. For both cocartesian fibrations the comparison from the
cone fiber to the product of the other fibers is an equivalence. Its components are
transport along the cone legs, witnessed by coherent families of cocartesian edges.
This includes the empty product.

Restriction from the full subcategory of functors over L preserving cocartesian edges
to all functors over S is a trivial Kan fibration. The equation on R specifies
restriction as a simplicial map, including higher simplices. -/
def cocartesianConeRestriction : Prop :=
  ∀ (I : Type u) [Finite I],
    let S : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj I
    let L := simplicialLeftCone S
    let j : S ⟶ L := simplicialLeftConeDiagram.app S
    let v : L _⦋0⦌ := simplicialLeftConeVertex S
    let leg (s : S _⦋0⦌) := j.app (op ⦋0⦌) s
    let pt (x : L _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ L := SSet.const x
    let fiber {X : SSet.{u}} (p : X ⟶ L) (x : L _⦋0⦌) := pullback p (pt x)
    let productCondition {X : SSet.{u}} (p : X ⟶ L) : Prop :=
      IsCocartesianFibration p ∧
        ∃ T : ∀ s, fiber p v ⟶ fiber p (leg s),
          (∀ s, ∃ (e : (Δ[1] : SSet.{u}) ⟶ L) (a : (Δ[1] : SSet.{u}) ⊗ fiber p v ⟶ X),
            e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = v ∧
            e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = leg s ∧
            a ≫ p = fst _ _ ≫ e ∧
            lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ a =
              pullback.fst p (pt v) ∧
            lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ a =
              T s ≫ pullback.fst p (pt (leg s)) ∧
            ∀ x : (fiber p v) _⦋0⦌,
              IsCocartesianEdge p (lift (𝟙 _) (SSet.const x) ≫ a)) ∧
          categoricalEquivalences (Pi.lift T)
    let Fun {A X Y : SSet.{u}} (p : X ⟶ A) (q : Y ⟶ A) :=
      overMappingSpace (Over.mk p) (Over.mk q)
    let map {A X Y : SSet.{u}} {p : X ⟶ A} {q : Y ⟶ A} (f : (Fun p q) _⦋0⦌) : X ⟶ Y :=
      (overMappingSpaceVertexEquiv (Over.mk p) (Over.mk q) f).left
    ∀ (X Y : SSet.{u}) (p : X ⟶ L) (q : Y ⟶ L),
      productCondition p → productCondition q →
      let F₀ := fullSubcategory (Fun p q) fun f ↦
        ∀ e, IsCocartesianEdge p e → IsCocartesianEdge q (e ≫ map (HomotopyCategory.objEquiv f))
      ∃ R : (F₀ : SSet.{u}) ⟶ Fun (pullback.snd p j) (pullback.snd q j),
        R ≫ pullback.fst _ _ ≫ (ihom (pullback p j)).map (pullback.fst q j) =
          F₀.ι ≫ pullback.fst _ _ ≫ (pre (pullback.fst p j)).app Y ∧
        trivialKanFibrations R

end HASpec
