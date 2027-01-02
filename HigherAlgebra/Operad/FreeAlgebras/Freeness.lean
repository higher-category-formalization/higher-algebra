module

public import HigherAlgebra.Operad.FreeAlgebras.ActiveFreeCones
public import HigherAlgebra.Operad.FreeAlgebras.FreeRestriction
import HigherAlgebra.Operad.ActiveSlices
import HigherAlgebra.Operad.WeakColimitsOver

/-!
# Freeness from operadic colimits

Let `i : A ⟶ B` be a map of ∞-operads and let `h` be a map from the collage of `i` to a fibration of
∞-operads. If `h` sends the cones on the active slices over the one-point set to operadic colimits,
then `h` is free at every object of `B`. The active slice is cofinal in the whole slice, and a weak
operadic colimit is a colimit over each active extension.
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory HigherToposTheory.PointwiseKanExtension
open HigherAlgebra.FinitePointed HigherAlgebra.Quasicategory HigherAlgebra.RelativeSlices
open HigherAlgebra.Monoidal.RelativeTensorFunctor
open HigherAlgebra.Operad.FreeAlgebras HigherAlgebra.Operad.StrictConcatenation
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherAlgebra.Operad

local notation "⋆[" f ", " g "]" => simplicialJoinBifunctor.map (f ×ₘ g)

variable {A B C O : SSet.{u}} {pA : A ⟶ FinitePointed.nerve.{u}}
  {p : B ⟶ FinitePointed.nerve.{u}} {i : A ⟶ B}
  {g : (actSub pA : SSet.{u}) ⟶ (actSub p : SSet.{u})}

/-- If the cones on the active slices over the one-point set are sent to operadic colimits, then the
map is free at every object of `B` for active maps with target over the one-point set. -/
theorem isFreeAt_of_isOperadicColimitAt [A.Quasicategory] [B.Quasicategory] [C.Quasicategory]
    [O.Quasicategory] {r : O ⟶ FinitePointed.nerve.{u}} {q : C ⟶ O} [InnerFibration q] {j : B ⟶ O}
    (hpA : IsInfinityOperad pA) (hp : IsInfinityOperad p) (hs : IsInfinityOperad (q ≫ r))
    (hq : ConcatenatesOperadicColimits r q) (hi : IsOperadMap pA p i) (hj : j ≫ r = p)
    (hg : g ≫ (actSub p).ι = (actSub pA).ι ≫ i) {h : collage i (𝟙 B) ⟶ C}
    (hh : h ≫ q = collageToBase i (𝟙 B) ≫ j)
    (hA : ∀ e, IsInertEdge pA e → IsInertEdge (q ≫ r) (e ≫ collageInl i (𝟙 B) ≫ h))
    (hB : ∀ e, IsInertEdge p e → IsInertEdge (q ≫ r) (e ≫ collageInr i (𝟙 B) ≫ h))
    (hfree : ∀ b : (Δ[0] : SSet.{u}) ⟶ (actSub p : SSet.{u}),
      b ≫ (actSub p).ι ≫ p = SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1)) →
        IsOperadicColimitAt r q hg h b)
    (b : (Δ[0] : SSet.{u}) ⟶ B) : IsFreeAt q j i h (IsUnaryActiveJoin p) b := by
  have hhr : h ≫ q ≫ r = collageToBase i (𝟙 B) ≫ p := by
    rw [reassoc_of% hh, hj]
  obtain ⟨b, rfl⟩ : ∃ b' : (Δ[0] : SSet.{u}) ⟶ (actSub p : SSet.{u}), b' ≫ (actSub p).ι = b :=
    exists_lift_actSub b fun e ↦ by
      rw [stdSimplex.isTerminalObj₀.hom_ext e (SSet.const (stdSimplex.obj₀Equiv.symm 0)),
        SSet.const_comp]
      exact isActiveEdge_const _
  rintro e he ⟨ha, hN⟩
  obtain ⟨c, hc, hw⟩ := exists_isWeakOperadicColimit hpA hp hs hq hi hg hhr hA hB hfree b
  have := mono_linkPostcomp (actSub p).ι (actSub pA).ι hg (rfl : b ≫ (actSub p).ι = _)
  refine isColimitOverCone_of_isRightAnodyne (isRightAnodyne_linkPostcomp_actSub hpA.1 hi hg b) ?_
  rw [← Category.assoc, ← activeFreeCone, ← hc]
  refine isColimitOverCone_of_isWeakOperadicColimit hw _ ?_ ?_
  · rw [Category.assoc, Category.assoc, hj, reassoc_of% coneEdge_comp, simplicialJoinInr_naturality,
      Category.id_comp]
    rwa [Category.assoc, reassoc_of% coneEdge_comp, Category.id_comp] at ha
  · rw [Category.assoc, Category.assoc, hj, reassoc_of% simplicialJoinInr_naturality,
      Category.id_comp]
    rwa [Category.assoc, reassoc_of% simplicialJoinInr_naturality, Category.id_comp] at hN

end HigherAlgebra.Operad
