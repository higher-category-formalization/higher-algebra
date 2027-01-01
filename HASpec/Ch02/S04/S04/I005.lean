module

public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.SimplicialFactorizations
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

@[expose] public section

open CategoryTheory MonoidalCategory Limits MonoidalClosed Opposite SSet HigherToposTheory
open CartesianMonoidalCategory (lift fst snd)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpacePostcompose)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HASpec

/-- Higher Algebra, Lemma 2.4.4.5, p. 306, in a corrected form. The printed lemma is false.

**The corrected lemma.** Let `S` be a finite discrete set and `n > 0`. Let `p : X ⟶ B` and
`q : Y ⟶ B` be inner fibrations over `B = Δ[n] ⋆ S`. Over the last cone `L = {n} ⋆ S` both are
cocartesian fibrations with the product condition of Lemma 2.4.4.4. Suppose also that `q` satisfies
`mappingCondition`, which the source does not state. Then restriction from `B` to the boundary join
`A = ∂Δ[n] ⋆ S` is a trivial Kan fibration on the simplicial sets `Fun₀`.

**The added hypothesis.** Let `y` lie over a vertex `i < n` of `Δ[n]` and `z` over the last vertex.
Let `e s : z ⟶ t s`, for `s` in `S`, be edges over `n ⟶ s` that are cocartesian over `L`. Then
composition with the `e s` is an equivalence from the mapping space from `y` to `z` to the product
of the mapping spaces from `y` to the `t s`. For empty `S` it says that the mapping space from `y`
to `z` is contractible. Since `B` is the nerve of a partial order, a mapping space of `Y` lies over
one arrow of `B`. So no arrow has to be fixed. The printed hypotheses imply the same condition for
`y` over the last vertex, but not for `i < n`.

**Why the printed lemma fails.** Take `n = 1` and let `S` have one element. Then `B` is `Δ[2]` and
`A` is the horn with the edges `0 ⟶ 2` and `1 ⟶ 2`. Let `p` be the identity of `B` and `q` the
inclusion of `A`. Both are inner fibrations, and over `L` both are the identity. So all printed
hypotheses hold. A vertex of `Fun₀` over `B` would be a section of `q`, and there is none. Over `A`
the identity is a vertex. So the restriction map has empty source and nonempty target, and it is not
a trivial Kan fibration. The added hypothesis fails here for `y = 0` and `z = 1`. There is no edge
from `0` to `1` in `A`, but there is one from `0` to `2`.

**Conventions.** `Fun₀` is the full simplicial subset of the maps over the base that preserve
cocartesian edges after restriction to the last cone. Membership of a simplex is checked at its
vertices. The map `w` places the last cone in `A`. The map `θ` is the actual restriction along the
inclusion of `A` in `B`. The instance `Y.Quasicategory` is no restriction, since `Y` is an inner
fibration over the nerve of a partial order. -/
def cocartesianBoundaryRestriction : Prop :=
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
    let Fun₀ {A X Y : SSet.{u}} (p : X ⟶ A) (q : Y ⟶ A) (w : L ⟶ A) :=
      fullSubcategory (Fun p q) fun f ↦
        ∃ r : pullback p w ⟶ pullback q w,
          r ≫ pullback.fst q w = pullback.fst p w ≫ map (HomotopyCategory.objEquiv f) ∧
          r ≫ pullback.snd q w = pullback.snd p w ∧
          ∀ e, IsCocartesianEdge (pullback.snd p w) e →
            IsCocartesianEdge (pullback.snd q w) (e ≫ r)
    let mappingCondition {n : ℕ} {Y : SSet.{u}} [Y.Quasicategory]
        (q : Y ⟶ simplicialJoin (Δ[n] : SSet.{u}) S)
        (l : L ⟶ simplicialJoin (Δ[n] : SSet.{u}) S) : Prop :=
      ∀ (i : Fin (n + 1)) (y z : Y _⦋0⦌) (t : S _⦋0⦌ → Y _⦋0⦌) (e : ∀ s, Edge z (t s)),
        i < Fin.last n →
        q.app (op ⦋0⦌) y =
          (simplicialJoinInl (Δ[n] : SSet.{u}) S).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) →
        q.app (op ⦋0⦌) z = l.app (op ⦋0⦌) v →
        (∀ s, ∃ a : (Δ[1] : SSet.{u}) ⟶ pullback q l,
          a ≫ pullback.fst q l = SSet.yonedaEquiv.symm (e s).edge ∧
          (a ≫ pullback.snd q l).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = v ∧
          (a ≫ pullback.snd q l).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = leg s ∧
          IsCocartesianEdge (pullback.snd q l) a) →
        ∃ φ : LeanFormalizations.Quasicategories.rightMappingSpace y z ⟶
            ∏ᶜ fun s ↦ LeanFormalizations.Quasicategories.rightMappingSpace y (t s),
          (∀ s, φ ≫ Pi.π _ s = rightMappingSpacePostcompose y (e s)) ∧
          HasSimplicialHomotopyInverse φ
    ∀ (n : ℕ), 0 < n →
      let B := simplicialJoin (Δ[n] : SSet.{u}) S
      let A := simplicialJoin (∂Δ[n] : SSet.{u}) S
      let last : (Δ[0] : SSet.{u}) ⟶ Δ[n] :=
        SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n))
      let l : L ⟶ B := simplicialJoinBifunctor.map (last ×ₘ 𝟙 S)
      let b : A ⟶ B := simplicialJoinBifunctor.map ((boundary n).ι ×ₘ 𝟙 S)
      ∀ (X Y : SSet.{u}) [Y.Quasicategory] (p : X ⟶ B) (q : Y ⟶ B),
        innerFibrations p → innerFibrations q →
        productCondition (pullback.snd p l) → productCondition (pullback.snd q l) →
        mappingCondition q l →
        ∃ w : L ⟶ A, w ≫ b = l ∧
          ∃ θ : (Fun₀ p q l : SSet.{u}) ⟶
              (Fun₀ (pullback.snd p b) (pullback.snd q b) w : SSet.{u}),
            θ ≫ (Fun₀ (pullback.snd p b) (pullback.snd q b) w).ι ≫ pullback.fst _ _ ≫
              (ihom (pullback p b)).map (pullback.fst q b) =
              (Fun₀ p q l).ι ≫ pullback.fst _ _ ≫ (pre (pullback.fst p b)).app Y ∧
            trivialKanFibrations θ

end HASpec
