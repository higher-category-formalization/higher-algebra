module

public import HigherAlgebra.Operad.InfinityOperad
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
public import HigherToposTheory.Chapter4.PushoutPasting
public import HigherToposTheory.Chapter5.FactorizationSystems
public import HigherToposTheory.Chapter5.PresentableFibrationClassifiers
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.OriginalHemisphereUniverseLiftCore
import HigherAlgebra.Operad.FiberProducts
import HigherAlgebra.Operad.Examples
import HigherAlgebra.Quasicategory.RelativelyInitial
import HigherToposTheory.Chapter5.CocartesianClassifyingFunctors
import HigherToposTheory.Chapter7.PostnikovDiagonalTower

/-!
# Generalized ∞-operads

Let `q : X ⟶ N(Fin∗)` be a map from a quasicategory to the nerve of the category of finite pointed
sets. A commutative square of inert morphisms

```
M  --f-->  N
|          |
g          h
v          v
M' --k-->  N'
```

is an inert pushout square if each ordinary element of `M` is kept by `f` or by `g`, and an element
that is kept by both is kept by `f ≫ h`. On ordinary elements inert morphisms are partial
bijections, and the condition says that the ordinary elements of `M` are glued from those of `M'`
and `N` along those of `N'`.

The predicate `IsGeneralizedOperad q` is the conjunction of three conditions.

* `HasInertLifts q`: inert morphisms have coCartesian lifts with given source.
* `HasPullbackFibers q`: over an inert pushout square, the fibers of `q` form a pullback square of
  ∞-categories.
* `HasRelativeLimitSquares q q`: a square in `X` over an inert pushout square, all of whose edges
  are coCartesian, is a limit diagram relative to `q`.

We show that the identity of `N(Fin∗)` is a generalized ∞-operad (`isGeneralizedOperad_id`), and
that the structure map of a generalized ∞-operad is a categorical fibration
(`IsGeneralizedOperad.isCategoricalFibration`).
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open HigherToposTheory (ClassifiesCocartesianFibration IsCocartesianEdge IsPullbackSquare
  catInfinity horn22LeftConeIsoSquare nerveEdge)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open HigherToposTheory.RelativeHomotopyBoundary (uliftSquareIso)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open HigherToposTheory.StronglySaturatedClasses (squareBottomEdge squareLeftEdge
  squareRightEdge squareTopEdge)
open scoped Simplicial

universe u

namespace HigherAlgebra

/-! ### Squares of finite pointed sets -/

/-- A commutative square of inert morphisms of finite pointed sets such that each ordinary element
of `M` is kept by `f` or by `g`, and an element that is kept by both is kept by `f ≫ h`. -/
def FinitePointed.IsInertPushoutSquare {M N M' N' : FinitePointed.{u}} (f : M ⟶ N) (g : M ⟶ M')
    (h : N ⟶ N') (k : M' ⟶ N') : Prop :=
  f ≫ h = g ≫ k ∧ IsInert f ∧ IsInert g ∧ IsInert h ∧ IsInert k ∧
    ∀ x : ULift.{u} (Fin M.arity),
      (f.toFun (some x) ≠ none ∨ g.toFun (some x) ≠ none) ∧
      (f.toFun (some x) ≠ none → g.toFun (some x) ≠ none → (f ≫ h).toFun (some x) ≠ none)

namespace Quasicategory

/-- The map `p : E ⟶ Δ[1] ⊗ Δ[1]` is a coCartesian fibration that is classified by a pullback square
in the ∞-category of small ∞-categories. -/
def IsClassifiedByPullbackSquare {E : SSet.{u}} (p : E ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1]) : Prop :=
  ∃ χ : (SSet.uliftFunctor.{u + 1, u}).obj ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶ catInfinity.{u},
    ClassifiesCocartesianFibration p χ ∧ IsPullbackSquare (uliftSquareIso.{u, u + 1}.hom ≫ χ)

/-- An isomorphism to the square is classified by a pullback square. -/
private theorem isClassifiedByPullbackSquare_of_isIso {E : SSet.{u}}
    (p : E ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1]) [IsIso p] : IsClassifiedByPullbackSquare p := by
  let C : HigherToposTheory.SmallQuasicategory.{u} := ⟨Δ[0], inferInstance⟩
  have hC := (HigherToposTheory.classifiesCocartesianFibration_point_iff (Δ[0] : SSet.{u}) C).2
    ⟨𝟙 _, .of_categoricalEquivalences _ (MorphismProperty.id_mem _ _)⟩
  let b : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
  have P : IsPullback (p ≫ b) p (stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u})) b := by
    rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from _) (𝟙 _)]
    exact IsPullback.of_vert_isIso ⟨by rw [Category.comp_id]⟩
  have h := hC.of_isPullback P
  rw [SSet.comp_const] at h
  refine ⟨_, h, ?_⟩
  rw [IsPullbackSquare, SSet.comp_const, SSet.comp_const]
  exact HigherToposTheory.isLimitDiagram_const_of_isWeaklyContractible
    HigherToposTheory.isWeaklyContractible_horn22 _

end Quasicategory

namespace Operad

open FinitePointed (IsInert IsInertPushoutSquare)

/-- The square `σ` in `N(Fin∗)` has the given edges. -/
def IsSquareOf {M N M' N' : FinitePointed.{u}} (f : M ⟶ N) (g : M ⟶ M') (h : N ⟶ N')
    (k : M' ⟶ N') (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ FinitePointed.nerve.{u}) : Prop :=
  squareTopEdge σ = nerveEdge f ∧ squareLeftEdge σ = nerveEdge g ∧
    squareRightEdge σ = nerveEdge h ∧ squareBottomEdge σ = nerveEdge k

variable {X : SSet.{u}} (q : X ⟶ FinitePointed.nerve.{u})

/-- Over every inert pushout square the fibers of `q` form a pullback square of ∞-categories. -/
def HasPullbackFibers : Prop :=
  ∀ (M N M' N' : FinitePointed.{u}) (f : M ⟶ N) (g : M ⟶ M') (h : N ⟶ N') (k : M' ⟶ N'),
    IsInertPushoutSquare f g h k →
    ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ FinitePointed.nerve.{u}, IsSquareOf f g h k σ →
      Quasicategory.IsClassifiedByPullbackSquare (pullback.snd q σ)

/-- A square in `X` over an inert pushout square is a limit diagram relative to `p` if its four
edges are coCartesian for `q`. In the definition of a generalized ∞-operad, `p` is `q`. -/
def HasRelativeLimitSquares {S : SSet.{u}} (p : X ⟶ S) (q : X ⟶ FinitePointed.nerve.{u}) : Prop :=
  ∀ (M N M' N' : FinitePointed.{u}) (f : M ⟶ N) (g : M ⟶ M') (h : N ⟶ N') (k : M' ⟶ N'),
    IsInertPushoutSquare f g h k →
    ∀ (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ FinitePointed.nerve.{u})
      (σ' : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X), IsSquareOf f g h k σ → σ' ≫ q = σ →
      IsCocartesianEdge q (squareTopEdge σ') → IsCocartesianEdge q (squareLeftEdge σ') →
      IsCocartesianEdge q (squareRightEdge σ') → IsCocartesianEdge q (squareBottomEdge σ') →
      IsRelativeLimitDiagram p (horn22LeftConeIsoSquare.hom ≫ σ')

/-- A map `q : X ⟶ N(Fin∗)` from a quasicategory is a **generalized ∞-operad** if inert morphisms
have coCartesian lifts, inert pushout squares give pullback squares of fibers, and coCartesian
squares over inert pushout squares are limit diagrams relative to `q`. -/
def IsGeneralizedOperad : Prop :=
  HasInertLifts q ∧ HasPullbackFibers q ∧ HasRelativeLimitSquares q q

/-- The identity of `N(Fin∗)` is a generalized ∞-operad. -/
theorem isGeneralizedOperad_id : IsGeneralizedOperad (𝟙 FinitePointed.nerve.{u}) :=
  ⟨isInfinityOperad_id.1,
    fun _ _ _ _ _ _ _ _ _ _ _ ↦ Quasicategory.isClassifiedByPullbackSquare_of_isIso _,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ Quasicategory.isRelativeLimitDiagram_id _⟩

variable {q}

section

variable [X.Quasicategory]

/-- The structure map of a generalized ∞-operad is a categorical fibration. -/
theorem IsGeneralizedOperad.isCategoricalFibration (h : IsGeneralizedOperad q) :
    IsCategoricalFibration q :=
  (HigherToposTheory.SimplicialMap.isCategoricalFibration_iff_categoricalFibrations q).2
    h.1.categoricalFibrations

end

end Operad

end HigherAlgebra
