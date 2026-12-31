module

public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter1.KanModelStructure
public import LeanFormalizations.Quasicategories.LeftRightFibrations
import HigherToposTheory.Chapter1.GeometricKanComparison

/-!
# Equivalences after inverting a set of edges

Let `W` be a set of edges of a simplicial set `K`. A left fibration over `K` is local for `W` if it
is the base change of a left fibration `A ⟶ D` along a functor `L : K ⟶ D` to a quasicategory that
sends the edges in `W` to equivalences. A map `S ⟶ T` of simplicial sets over `K` is an equivalence
after inverting `W` if its base change along every left fibration that is local for `W` is a weak
homotopy equivalence.
-/

public section

open CategoryTheory Limits HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherAlgebra.Localization

variable {K : SSet.{u}} {W : Set ((Δ[1] : SSet.{u}) ⟶ K)}

/-- A map `j : S ⟶ T` over `K` is an equivalence after inverting `W` if the map
`S ×_D A ⟶ T ×_D A` is a weak homotopy equivalence for every functor `L : K ⟶ D` to a quasicategory
that sends the edges in `W` to equivalences and every left fibration `A ⟶ D`. -/
@[expose] def IsEquivalenceAfterInverting (W : Set ((Δ[1] : SSet.{u}) ⟶ K)) {S T : Over K}
    (j : S ⟶ T) : Prop :=
  ∀ ⦃D : SSet.{u}⦄ [D.Quasicategory] (L : K ⟶ D), (∀ w ∈ W, IsEquivalenceEdge (w ≫ L)) →
    ∀ ⦃A : SSet.{u}⦄ (p : A ⟶ D), leftFibrations p →
      simplicialGeometricWeakEquivalences ((Over.map L ⋙ Over.pullback p).map j).left

private local instance : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

namespace IsEquivalenceAfterInverting

variable {S T U : Over K} {i : S ⟶ T} {j : T ⟶ U}

/-- Isomorphisms are equivalences after inverting `W`. -/
theorem of_isIso (i : S ⟶ T) [IsIso i] : IsEquivalenceAfterInverting W i := by
  intro D _ L hL A p hp
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  exact MorphismProperty.of_isIso _ _

/-- Equivalences after inverting `W` are closed under composition. -/
theorem comp (hi : IsEquivalenceAfterInverting W i) (hj : IsEquivalenceAfterInverting W j) :
    IsEquivalenceAfterInverting W (i ≫ j) := by
  intro D _ L hL A p hp
  rw [Functor.map_comp, Over.comp_left]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ (hi L hL p hp) (hj L hL p hp)

/-- If `i` and `i ≫ j` are equivalences after inverting `W`, then so is `j`. -/
theorem of_precomp (hi : IsEquivalenceAfterInverting W i)
    (hij : IsEquivalenceAfterInverting W (i ≫ j)) : IsEquivalenceAfterInverting W j := by
  intro D _ L hL A p hp
  have h := hij L hL p hp
  rw [Functor.map_comp, Over.comp_left] at h
  exact simplicialGeometricWeakEquivalences.of_precomp _ _ (hi L hL p hp) h

/-- If `j` and `i ≫ j` are equivalences after inverting `W`, then so is `i`. -/
theorem of_postcomp (hj : IsEquivalenceAfterInverting W j)
    (hij : IsEquivalenceAfterInverting W (i ≫ j)) : IsEquivalenceAfterInverting W i := by
  intro D _ L hL A p hp
  have h := hij L hL p hp
  rw [Functor.map_comp, Over.comp_left] at h
  exact simplicialGeometricWeakEquivalences.of_postcomp _ _ (hj L hL p hp) h

end IsEquivalenceAfterInverting

/-- The defining condition for any choice of the two base changes. -/
theorem IsEquivalenceAfterInverting.of_isPullback {S T : Over K} {j : S ⟶ T}
    (hj : IsEquivalenceAfterInverting W j) {D A : SSet.{u}} [D.Quasicategory] {L : K ⟶ D}
    (hL : ∀ w ∈ W, IsEquivalenceEdge (w ≫ L)) {p : A ⟶ D} (hp : leftFibrations p)
    {X Y : SSet.{u}} {x : X ⟶ S.left} {x' : X ⟶ A} {y : Y ⟶ T.left} {y' : Y ⟶ A}
    (hX : IsPullback x x' (S.hom ≫ L) p) (hY : IsPullback y y' (T.hom ≫ L) p) {k : X ⟶ Y}
    (hk : k ≫ y = x ≫ j.left) (hk' : k ≫ y' = x') : simplicialGeometricWeakEquivalences k := by
  refine (simplicialGeometricWeakEquivalences.arrow_mk_iso_iff
    (Arrow.isoMk hX.isoPullback hY.isoPullback ?_)).2 (hj L hL p hp)
  apply pullback.hom_ext
  · simp [hk]
  · simp [hk']

/-- The condition can be tested on one choice of the two base changes for every functor and every
left fibration. -/
theorem isEquivalenceAfterInverting_of_isPullback {S T : Over K} {j : S ⟶ T}
    (h : ∀ ⦃D : SSet.{u}⦄ [D.Quasicategory] (L : K ⟶ D), (∀ w ∈ W, IsEquivalenceEdge (w ≫ L)) →
      ∀ ⦃A : SSet.{u}⦄ (p : A ⟶ D), leftFibrations p →
        ∃ (X Y : SSet.{u}) (x : X ⟶ S.left) (x' : X ⟶ A) (y : Y ⟶ T.left) (y' : Y ⟶ A) (k : X ⟶ Y),
          IsPullback x x' (S.hom ≫ L) p ∧ IsPullback y y' (T.hom ≫ L) p ∧
          k ≫ y = x ≫ j.left ∧ k ≫ y' = x' ∧ simplicialGeometricWeakEquivalences k) :
    IsEquivalenceAfterInverting W j := by
  intro D _ L hL A p hp
  obtain ⟨X, Y, x, x', y, y', k, hX, hY, hk, hk', h⟩ := h L hL p hp
  refine (simplicialGeometricWeakEquivalences.arrow_mk_iso_iff
    (Arrow.isoMk hX.isoPullback hY.isoPullback ?_)).1 h
  apply pullback.hom_ext
  · simp [hk]
  · simp [hk']

end HigherAlgebra.Localization
