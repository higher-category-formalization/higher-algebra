module

public import HigherAlgebra.Limits.ColimitFunctors
public import HigherToposTheory.Chapter5.Filtered
public import HigherToposTheory.Chapter6.SlicePresentability
import HigherToposTheory.Chapter5.ColimitFunctorLimitDiagrams
import HigherToposTheory.Chapter5.KappaContinuity
import HigherToposTheory.Chapter6.TopologicalLocalizations.TransfiniteDiagrams
import HigherToposTheory.Chapter6.TruncatedTransformationAccessibility

/-!
# Filtered colimits and finite limits in a presentable quasicategory

For some regular cardinal `κ`, small `κ`-filtered colimits commute with finite limits.
The same `κ` works for all finite cone shapes. In particular, we can take colimits along
the ordinals below `τ.ord` for any regular `τ ≥ κ`.
-/

public section

open CategoryTheory SSet HigherToposTheory

universe u

namespace HigherAlgebra.Limits

variable {C : SSet.{u + 1}} [C.Quasicategory]

/-- In a presentable quasicategory, small `κ`-filtered colimits commute with finite limits
for some small regular cardinal `κ`. -/
theorem exists_kappaFilteredColimitsCommuteWithFiniteLimits
    (hC : IsPresentableQuasicategory.{u, u + 1} C) :
    ∃ κ : Cardinal.{u}, κ.IsRegular ∧
      ∀ (I : SSet.{u + 1}) [FunctorToTypes.Small.{u} I], IsKappaFiltered I κ →
        ColimitsCommuteWithFiniteLimits I C := by
  obtain ⟨κ, hκ, hClosed⟩ := hC.exists_kappa_limitConeObjects_closed
  refine ⟨κ, hκ, ?_⟩
  intro I _ hI K _ G hG hb
  have hc : IsColimitDiagram G :=
    (isColimitDiagram_functorSimplicialSet_iff (K := I) (S := simplicialLeftCone K) G
      fun _ ↦ hC.2 _).2 hG
  have h : IsLimitDiagram ((functionSpaceVertexEquiv _ C).symm (colimitConeApex G)) :=
    hClosed K hI G hc hb
  exact (congrArg (fun z ↦ IsLimitDiagram ((functionSpaceVertexEquiv _ C).symm z))
    (colimitConeApex_eq_app_coneApex G)).mp h

/-- At every sufficiently large regular cardinal `τ`, the ordinals below `τ.ord` form a
small `τ`-filtered shape whose colimits commute with finite limits in `C`. -/
theorem exists_ordinalColimitsCommuteWithFiniteLimits
    (hC : IsPresentableQuasicategory.{u, u + 1} C) :
    ∃ κ : Cardinal.{u}, κ.IsRegular ∧
      ∀ τ : Cardinal.{u}, τ.IsRegular → κ ≤ τ →
        FunctorToTypes.Small.{u} (nerve (Set.Iio τ.ord)) ∧
        IsKappaFiltered (nerve (Set.Iio τ.ord)) τ ∧
        ColimitsCommuteWithFiniteLimits (nerve (Set.Iio τ.ord)) C := by
  obtain ⟨κ, hκ, h⟩ := exists_kappaFilteredColimitsCommuteWithFiniteLimits hC
  refine ⟨κ, hκ, fun τ hτ hle ↦ ?_⟩
  have hs := small_nerve_Iio τ.ord
  have hf := isKappaFiltered_nerve_Iio hτ
  exact ⟨hs, hf, h _ (hf.of_le hκ hle)⟩

end HigherAlgebra.Limits
