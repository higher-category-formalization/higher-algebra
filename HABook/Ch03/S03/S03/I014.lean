module

public import HASpec.Ch03.S03.S03.I014
import HigherAlgebra.Fibrations.FlatCategoricalFibrations
import HigherAlgebra.Module.NullArrowRestriction
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration

open CategoryTheory HigherAlgebra.Operad HigherAlgebra.Module Limits SSet
open HigherAlgebra.MarkedOver.CorrespondenceLeftQuillen
open HigherAlgebra.Module.OperadicModuleTildeAlgebras
open HigherToposTheory.SimplicialMap (isCategoricalFibration_iff_categoricalFibrations)
open scoped Simplicial

universe u

namespace HABook

/-- Higher Algebra 3.3.3.14. Restriction of operadic module objects from semi-inert arrows to null
arrows is a categorical fibration. -/
public theorem operadicModuleRestrictionCategoricalFibration :
    HASpec.operadicModuleRestrictionCategoricalFibration.{u} := by
  intro O C _ _ r q s squareOver hasInertLifts hasPullbackFibers hasRelativeLimitSquares semiInert
    ArrO K K₀ a₀ a₁ b₀ b₁ O₁ flatSource pushforward fiberPreservesInert hr hcoh hs hq MMod πM evM
    hevM hM AAlg πA evA hevA hA ModTilde pAlg θ hθ hθev
  have hr' : IsInfinityOperad r := hr
  have ha : categoricalFibrations (e₀ r) :=
    (isCategoricalFibration_iff_categoricalFibrations _).1 hcoh.2.2.1
  have hflat : IsFlat (e₀ r) := fun σ ↦
    (HigherAlgebra.FlatFibration.isFlatOverTriangle_iff_pullbackMap (e₀ r) σ).2 (hcoh.2.2.2 σ)
  rw [isCategoricalFibration_iff_categoricalFibrations]
  exact categoricalFibrations_nullArrowRestriction (hevM := hevM) (hevA := hevA) hr' ha hflat
    ((isCategoricalFibration_iff_categoricalFibrations q).1 hq.2) hM hA pAlg θ hθ hθev

end HABook
