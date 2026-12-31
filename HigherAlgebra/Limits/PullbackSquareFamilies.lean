module

public import HigherToposTheory.Chapter5.LocalObjectLimits
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter6.FunctorFamilies
public import HigherToposTheory.Chapter6.SquareShapeCharts
import HigherAlgebra.Limits.PullbackCancellation
import HigherAlgebra.Quasicategories.SimplexVertices
import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherToposTheory.Chapter6.AlgebraicMorphismCategories
import HigherToposTheory.Chapter6.EssentialImageClosure
import HigherToposTheory.Chapter6.SelfProductSquares
import HigherToposTheory.Chapter7.ProductLeftExactInverse

/-!
# Families of pullback squares

Let `C` be a quasicategory with pullbacks. A family of cospans in `C`, indexed by a simplicial set
`K`, extends to a family of pullback squares, and the corners of two such extensions are homotopic
maps `K ⟶ C`. A family of squares is written here as a map `(K ⊗ Δ[1]) ⊗ Δ[1] ⟶ C`. Its cospans are
its restrictions to the end `1` in the two directions.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite
  HigherToposTheory
open HigherToposTheory.IntervalCorrespondence (intervalEdge)
open LeanFormalizations.Quasicategories (arrowEndpoint)
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Limits

variable {C K : SSet.{u}} [C.Quasicategory]

private theorem exists_isPullbackSquare {D : SSet.{u}} [D.Quasicategory]
    (hD : IsCartesianFibration (arrowEndpoint D 1)) (f g : (Δ[1] : SSet.{u}) ⟶ D)
    (hfg : f.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) =
      g.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1)) :
    ∃ s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ D, IsPullbackSquare s ∧
      lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ s = f ∧
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ s = g := by
  obtain ⟨e, he⟩ : ∃ e : SSet.Edge _ (g.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1)),
      SSet.yonedaEquiv.symm e.edge = f := hfg ▸ Quasicategories.exists_edge_eq f
  obtain ⟨e', he'⟩ := Quasicategories.exists_edge_eq g
  obtain ⟨x, xa, xb, s, hs, hs'⟩ := exists_isPullbackSquare_isSquareWithSides hD e' e
  exact ⟨s, hs, hs'.right.symm.trans he, hs'.bottom.symm.trans he'⟩

/-- A family of cospans has a family of pullback squares. -/
theorem exists_family_isPullbackSquare (hC : IsCartesianFibration (arrowEndpoint C 1))
    (α β : K ⊗ (Δ[1] : SSet.{u}) ⟶ C) (h : SSet.ι₁ ≫ α = SSet.ι₁ ≫ β) :
    ∃ S : (K ⊗ (Δ[1] : SSet.{u})) ⊗ Δ[1] ⟶ C, SSet.ι₁ ≫ S = α ∧
      SSet.ι₁ ▷ (Δ[1] : SSet.{u}) ≫ S = β ∧
      ∀ k, IsPullbackSquare (intervalEdge k ▷ (Δ[1] : SSet.{u}) ≫ S) := by
  have := functorSimplicialSet_quasicategory K C
  obtain ⟨s, hs, h₁, h₂⟩ := exists_isPullbackSquare
    (SliceClassification.isCartesianFibration_arrowEndpoint_functor hC K) (curry α) (curry β) (by
      apply (SSet.functionSpaceVertexEquiv K C).symm.injective
      rw [curry_vertex, curry_vertex]
      exact h)
  refine ⟨(α_ _ _ _).hom ≫ uncurry s, ?_, ?_, fun k ↦ ?_⟩
  · rw [← uncurry_curry α, ← h₁, uncurry_natural_left, ← Category.assoc]
    rfl
  · rw [← uncurry_curry β, ← h₂, uncurry_natural_left, ← Category.assoc]
    rfl
  · have := SliceClassification.isPullbackSquare_evaluation hC hs k
    rw [comp_evalAtVertex] at this
    convert this using 1
    rw [← Category.assoc]
    rfl

omit [C.Quasicategory] in
private theorem symm_functorSimplicialSetVertexEquiv {L : SSet.{u}} {F : K ⊗ L ⟶ C} {k : L _⦋0⦌}
    {f : K ⟶ C} (h : f = lift (𝟙 _) (SSet.const k) ≫ F) :
    (functorSimplicialSetVertexEquiv K C).symm f = (curry F).app (op ⦋0⦌) k := by
  subst h
  exact (Equiv.symm_apply_eq _).2 (functorSimplicialSetVertexEquiv_curry_app F k).symm

/-- The corners of two families of pullback squares over the same family of cospans are
homotopic. -/
theorem areHomotopic_of_family_isPullbackSquare {S S' : (K ⊗ (Δ[1] : SSet.{u})) ⊗ Δ[1] ⟶ C}
    (h₁ : SSet.ι₁ ≫ S = SSet.ι₁ ≫ S')
    (h₂ : SSet.ι₁ ▷ (Δ[1] : SSet.{u}) ≫ S = SSet.ι₁ ▷ (Δ[1] : SSet.{u}) ≫ S')
    (h : ∀ k, IsPullbackSquare (intervalEdge k ▷ (Δ[1] : SSet.{u}) ≫ S))
    (h' : ∀ k, IsPullbackSquare (intervalEdge k ▷ (Δ[1] : SSet.{u}) ≫ S')) :
    AreHomotopic (SSet.ι₀ ≫ SSet.ι₀ ≫ S) (SSet.ι₀ ≫ SSet.ι₀ ≫ S') := by
  have := functorSimplicialSet_quasicategory K C
  have pb {S : (K ⊗ (Δ[1] : SSet.{u})) ⊗ Δ[1] ⟶ C}
      (h : ∀ k, IsPullbackSquare (intervalEdge k ▷ (Δ[1] : SSet.{u}) ≫ S)) :
      IsPullbackSquare (curry ((α_ _ _ _).inv ≫ S)) := by
    refine SliceClassification.isPullbackSquare_functor_of_pointwise fun k ↦ ?_
    rw [comp_evalAtVertex, uncurry_curry, ← Category.assoc]
    exact h k
  let s := curry ((α_ _ _ _).inv ≫ S)
  let s' := curry ((α_ _ _ _).inv ≫ S')
  obtain ⟨xa, xb, ac, bc, hs⟩ := exists_isSquareWithSides s
  obtain ⟨_, xa', xb', hs'⟩ := exists_isSquareWithSides_of_cospan (σ := s') (ac := ac) (bc := bc)
    (hs.bottom.trans (by
      rw [← curry_natural_left, ← curry_natural_left]
      refine congrArg curry ?_
      rw [← Category.assoc, ← Category.assoc]
      exact h₂))
    (hs.right.trans (by
      rw [← curry_natural_left, ← curry_natural_left]
      refine congrArg curry ?_
      rw [← Category.assoc, ← Category.assoc]
      exact h₁))
  have := (pb h).areHomotopic_left (pb h') hs hs'
  rw [hs.left, hs'.left, ← curry_natural_left, ← curry_natural_left] at this
  obtain ⟨e⟩ := this.iso_app_zero (SSet.stdSimplex.obj₀Equiv.symm 0)
  refine ⟨eqToIso (congrArg mk ?_) ≪≫ e ≪≫ eqToIso (congrArg mk ?_)⟩
  · refine symm_functorSimplicialSetVertexEquiv ?_
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc]
    rfl
  · refine (symm_functorSimplicialSetVertexEquiv ?_).symm
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc]
    rfl

end HigherAlgebra.Limits
