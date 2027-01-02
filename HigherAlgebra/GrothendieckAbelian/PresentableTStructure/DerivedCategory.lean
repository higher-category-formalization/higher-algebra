module

public import HigherAlgebra.GrothendieckAbelian.PresentableTStructure.TStructure
public import HigherAlgebra.Stable.RightCompletion
public import HigherToposTheory.Chapter4.KappaSmallColimitStableSubcategory
public import HigherToposTheory.Chapter5.Filtered
public import HigherToposTheory.Chapter6.SlicePresentability
import HigherAlgebra.GrothendieckAbelian.DerivedCategoryStable
import HigherAlgebra.GrothendieckAbelian.PresentableTStructure.ColimitClosure
import HigherAlgebra.GrothendieckAbelian.PresentableTStructure.ConnectivePart
import HigherAlgebra.GrothendieckAbelian.PresentableTStructure.Presentability
import HigherAlgebra.GrothendieckAbelian.PresentableTStructure.RightCompleteness

/-!
# The derived ∞-category of a Grothendieck abelian category

Let `A` be a Grothendieck abelian category. This file collects the properties of the derived
∞-category `D(A)` and of its homological t-structure. The ∞-category `D(A)` is presentable and
stable. The connective part of the t-structure is presentable, the t-structure is right complete,
and its coconnective part is closed under small filtered colimits.
-/

public section

open CategoryTheory CategoryTheory.Limits HigherToposTheory
open HigherAlgebra.DGCategory HigherAlgebra.Stable
open scoped ZeroObject

universe w v u

namespace HigherAlgebra.GrothendieckAbelian

variable {A : Type u} [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{w} A]
  {Q : ObjectProperty (ChainComplex A ℤ)}

/-- The differential graded nerve `D(A)` of the fibrant complexes of the injective model structure
is a presentable stable ∞-category. The complexes without homology in negative degrees and the
complexes without homology in positive degrees form a t-structure on it. The connective part is
presentable, the t-structure is right complete, and the coconnective part is closed under small
filtered colimits. -/
theorem presentable_stable_tStructure_of_fibrant
    (hQ : ∀ X : ChainComplex A ℤ, Q X ↔
      (MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A (.down ℤ)).rlp
        (0 : X ⟶ 0))
    (M : (fullChainComplexDGCategory Q).NerveModel) :
    M.toSSet.Quasicategory ∧ IsPresentableQuasicategory.{w, max u v} M.toSSet ∧
      IsStable M.toSSet ∧
      IsTStructure (homologyVanishing M (· < 0)) (homologyVanishing M (· > 0)) ∧
      IsPresentableQuasicategory.{w, max u v}
        (fullSubcategory M.toSSet (homologyVanishing M (· < 0)) : SSet.{max u v}) ∧
      IsRightComplete (homologyVanishing M (· < 0)) ∧
      ∀ (K : SSet.{max u v}) [FunctorToTypes.Small.{w} K], HigherToposTheory.IsFiltered K →
        StableUnderColimitsOfShape (homologyVanishing M (· > 0)) K := by
  obtain rfl : Q = fun X : ChainComplex A ℤ ↦ (MorphismProperty.monomorphisms _ ⊓
      HomologicalComplex.quasiIso A (.down ℤ)).rlp (0 : X ⟶ 0) := funext fun X ↦ propext (hQ X)
  obtain ⟨h, hM⟩ := quasicategory_and_isStable_of_fibrant M
  exact ⟨h, isPresentableQuasicategory_of_fibrant hQ M, hM,
    isTStructure_homologyVanishing.{w} hQ M hM, isPresentableQuasicategory_connective hQ M hM,
    isRightComplete_homologyVanishing.{w} hQ M hM, fun _ _ hK ↦
      stableUnderColimitsOfShape_homologyVanishing_of_isFiltered hQ M _ hK⟩

end HigherAlgebra.GrothendieckAbelian
