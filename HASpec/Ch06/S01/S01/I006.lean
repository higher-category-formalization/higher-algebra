module

public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter4.FiniteColimits
public import HigherToposTheory.Chapter5.PresheafSequentialColimits
public import HigherToposTheory.Chapter5.RightExact
public import LeanFormalizations.Quasicategories.FunctionSpaceVertices

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open scoped Simplicial

universe u

/-- Higher Algebra, Definition 6.1.1.6 (p. 1016). An ∞-category `C` is differentiable if
(a) `C` has finite limits;
(b) every diagram in `C` of shape `sequence`, the nerve of the natural numbers, has a colimit;
(c) the colimit functor from `Fun(sequence, C)` to `C` is left exact.
This is the predicate `Differentiable`. The natural numbers are lifted to the universe `u`.

A colimit functor `L` is given by a functor `s` that chooses a colimit diagram for every sequence.
The value of `L` is the value of that diagram at the cone point. Left exact means that `L` carries
limit cones over finite simplicial sets to limit cones.

The clauses are:
(1) Under (b) there is a colimit functor, and any two are homotopic. So (c) does not depend on the
choice, and it is not satisfied for the trivial reason that there is no colimit functor.
(2) Under (a) and (b), condition (c) agrees with left exactness in the sense of Higher Topos Theory
5.3.2.
(3) `C` is differentiable if and only if (a), (b) and the informal version of (c) hold: sequential
colimits commute with finite limits. Here `G` is a cone, with finite base `K`, of colimit diagrams
of sequences. If at every natural number it is a limit cone, then it is a limit cone at the
colimits. -/
@[expose] public def HASpec.differentiableCategory : Prop :=
  let FiniteLimits (A : SSet.{u}) : Prop :=
    ∀ (K : SSet.{u}) [K.Finite] (p : K ⟶ A), ∃ q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ A,
      simplicialJoinInr _ _ ≫ q = p ∧ IsLimitDiagram q
  let sequence : SSet.{u} := nerve (ULift.{u} ℕ)
  let IsColimitFunctor {C : SSet.{u}} (L : (ihom sequence).obj C ⟶ C) : Prop :=
    ∃ s : (ihom sequence).obj C ⟶ (ihom (simplicialJoin sequence (Δ[0] : SSet.{u}))).obj C,
      s ≫ (pre (simplicialJoinInl _ _)).app C = 𝟙 _ ∧
      s ≫ (pre (simplicialJoinInr _ _)).app C ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) C = L ∧
      ∀ x, IsColimitDiagram ((functionSpaceVertexEquiv _ C).symm (s.app (op ⦋0⦌) x))
  let LeftExact {A B : SSet.{u}} (F : A ⟶ B) : Prop :=
    ∀ (K : SSet.{u}) [K.Finite] (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ A),
      IsLimitDiagram q → IsLimitDiagram (q ≫ F)
  let SequentialColimits (C : SSet.{u}) : Prop :=
    ∀ p : sequence ⟶ C, ∃ q : simplicialJoin sequence (Δ[0] : SSet.{u}) ⟶ C,
      simplicialJoinInl _ _ ≫ q = p ∧ IsColimitDiagram q
  let Differentiable (C : SSet.{u}) : Prop :=
    FiniteLimits C ∧ SequentialColimits C ∧ ∀ L, IsColimitFunctor (C := C) L → LeftExact L
  let Commute (C : SSet.{u}) : Prop :=
    ∀ (K : SSet.{u}) [K.Finite]
      (G : simplicialJoin sequence (Δ[0] : SSet.{u}) ⟶
        (ihom (simplicialJoin (Δ[0] : SSet.{u}) K)).obj C),
      (∀ k, IsColimitDiagram (G ≫ evalAtVertex k C)) →
      (∀ m : sequence _⦋0⦌, IsLimitDiagram ((functionSpaceVertexEquiv _ C).symm
        ((simplicialJoinInl _ _ ≫ G).app (op ⦋0⦌) m))) →
      IsLimitDiagram ((functionSpaceVertexEquiv _ C).symm
        ((simplicialJoinInr _ _ ≫ G).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
  ∀ (C : SSet.{u}) [C.Quasicategory],
    (SequentialColimits C → (∃ L, IsColimitFunctor (C := C) L) ∧
      ∀ L L', IsColimitFunctor (C := C) L → IsColimitFunctor L' → AreHomotopic L L') ∧
    (FiniteLimits C → ∀ L, IsColimitFunctor (C := C) L → (LeftExact L ↔ IsLeftExact L)) ∧
    (Differentiable C ↔ FiniteLimits C ∧ SequentialColimits C ∧ Commute C)
