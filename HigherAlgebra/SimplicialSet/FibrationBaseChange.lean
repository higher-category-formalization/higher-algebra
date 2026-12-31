module

public import HigherToposTheory.Chapter1.KanModelStructure
public import LeanFormalizations.Quasicategories.LeftRightFibrations
public import LeanFormalizations.Quasicategories.PointOvercategoryYoneda
public import LeanFormalizations.Quasicategories.PointUndercategoryYoneda
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter4.SmoothMaps
import LeanFormalizations.Quasicategories.FinalVertexRightAnodyne
import LeanFormalizations.Quasicategories.InitialVertexLeftAnodyne

/-!
# Weak equivalences from base change along left and right fibrations

The base change of a right anodyne map along a left fibration is right anodyne, and the base change
of a left anodyne map along a right fibration is left anodyne. This file states the consequence that
both base changes are weak homotopy equivalences, for an arbitrary pullback square.

The identity of a vertex `x` of a quasicategory `D` is an initial vertex of the undercategory of `x`
and a final vertex of the overcategory of `x`. So the fiber of a right fibration at `x` is weakly
equivalent to its base change to the undercategory, and the fiber of a left fibration at `x` is
weakly equivalent to its base change to the overcategory.
-/

public section

open CategoryTheory Limits HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherAlgebra.SimplicialSet

variable {T A R D : SSet.{u}} {a : T ⟶ A} {r : T ⟶ R} {p : A ⟶ D} {q : R ⟶ D}

private theorem left_map_pullback_iff (sq : IsPullback a r p q) {W : MorphismProperty SSet.{u}}
    [W.RespectsIso] : W ((Over.pullback p).map
      (Over.homMk q (Category.comp_id q) : Over.mk q ⟶ Over.mk (𝟙 D))).left ↔ W a := by
  refine W.arrow_mk_iso_iff (Arrow.isoMk sq.flip.isoPullback.symm (asIso (pullback.snd (𝟙 D) p)) ?_)
  exact sq.flip.isoPullback_inv_snd.trans (pullback.lift_snd _ _ _).symm

/-- The base change of a right anodyne map along a left fibration is a weak homotopy equivalence. -/
theorem simplicialGeometricWeakEquivalences_of_isPullback_rightAnodyne (sq : IsPullback a r p q)
    (hp : leftFibrations p) (hq : rightAnodyneExtensions q) :
    simplicialGeometricWeakEquivalences a := by
  refine (left_map_pullback_iff sq).1 ?_
  exact simplicialGeometricWeakEquivalences_of_isRightAnodyne
    (isSmooth_of_isLeftFibration ((isLeftFibration_iff_leftFibrations p).2 hp) _
      ((isRightAnodyne_iff_rightAnodyneExtensions _).2 hq))

/-- The base change of a left anodyne map along a right fibration is a weak homotopy equivalence. -/
theorem simplicialGeometricWeakEquivalences_of_isPullback_leftAnodyne (sq : IsPullback a r p q)
    (hp : rightFibrations p) (hq : leftAnodyneExtensions q) :
    simplicialGeometricWeakEquivalences a := by
  refine (left_map_pullback_iff sq).1 ?_
  have h := (isProper_iff_preserves_isLeftAnodyne p).1
    (isProper_of_isRightFibration ((isRightFibration_iff_rightFibrations p).2 hp))
      (Over.homMk q (Category.comp_id q) : Over.mk q ⟶ Over.mk (𝟙 D))
      ((isLeftAnodyne_iff_leftAnodyneExtensions _).2 hq)
  exact simplicialGeometricWeakEquivalences_of_anodyneExtensions
    (leftAnodyneExtensions_le_anodyneExtensions _
      ((isLeftAnodyne_iff_leftAnodyneExtensions _).1 h))

/-! ### Fibers -/

/-- The fiber of a right fibration `q : R ⟶ D` at `x` is weakly equivalent to the fiber product of
`q` with the projection of the undercategory of `x`. -/
theorem simplicialGeometricWeakEquivalences_fiber_undercategory [D.Quasicategory] {F : SSet.{u}}
    (hq : rightFibrations q) (x : D _⦋0⦌) {f : F ⟶ R} {c : F ⟶ Δ[0]}
    (sq : IsPullback f c q (SSet.const x))
    {k : F ⟶ pullback q (joinExtensionsProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ D))}
    (hk : k ≫ pullback.fst _ _ = f)
    (hk' : k ≫ pullback.snd _ _ = c ≫ SSet.const (pointUndercategoryIdentity x)) :
    simplicialGeometricWeakEquivalences k := by
  let p := joinExtensionsProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ D)
  have hu := pointUndercategoryIdentity_comp_projection x
  have sq' : IsPullback k c (pullback.snd q p) (SSet.const (pointUndercategoryIdentity x)) := by
    refine IsPullback.of_right ?_ hk' (IsPullback.of_hasPullback q p)
    rw [hk, hu]
    exact sq
  exact simplicialGeometricWeakEquivalences_of_isPullback_leftAnodyne sq'
    (rightFibrations.of_isPullback (IsPullback.of_hasPullback q p) hq)
    (isInitial_pointUndercategoryIdentity x).leftAnodyneExtensions_point

/-- The fiber of a left fibration `p : A ⟶ D` at `y` is weakly equivalent to the fiber product of
`p` with the projection of the overcategory of `y`. -/
theorem simplicialGeometricWeakEquivalences_fiber_overcategory [D.Quasicategory] {F : SSet.{u}}
    (hp : leftFibrations p) (y : D _⦋0⦌) {f : F ⟶ A} {c : F ⟶ Δ[0]}
    (sq : IsPullback c f (SSet.const y) p)
    {k : F ⟶ pullback (leftJoinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D)) p}
    (hk : k ≫ pullback.fst _ _ = c ≫ SSet.const (pointOvercategoryIdentity y))
    (hk' : k ≫ pullback.snd _ _ = f) :
    simplicialGeometricWeakEquivalences k := by
  let q := leftJoinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D)
  have sq' : IsPullback k c (pullback.fst q p) (SSet.const (pointOvercategoryIdentity y)) := by
    refine IsPullback.of_right ?_ hk (IsPullback.of_hasPullback q p).flip
    rw [hk', pointOvercategoryIdentity_comp_projection]
    exact sq.flip
  exact simplicialGeometricWeakEquivalences_of_isPullback_rightAnodyne sq'
    (leftFibrations.of_isPullback (IsPullback.of_hasPullback q p).flip hp)
    (isFinal_pointOvercategoryIdentity y).rightAnodyneExtensions_point

end HigherAlgebra.SimplicialSet
