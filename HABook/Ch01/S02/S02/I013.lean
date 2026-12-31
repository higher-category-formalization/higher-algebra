module

public import HASpec.Ch01.S02.S02.I013
import HigherAlgebra.Limits.ColimitPreservation
import HigherAlgebra.Stable.ConnectiveColimits
import HigherAlgebra.Stable.HeartColimits
import HigherAlgebra.Stable.TruncationColimits
import HigherToposTheory.Chapter5.AccessibleCompactRestriction
import HigherToposTheory.Chapter5.AccessiblePresheafLocalization
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.FiniteCoproductObjects
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherAlgebra.Limits HigherAlgebra.Pointed HigherAlgebra.Stable
open scoped Simplicial

universe u v w

namespace HABook

section Localization

variable {C N : SSet.{u}} [C.Quasicategory] [N.Quasicategory]
  {P Q P₀ Q₀ : ObjectProperty C.HomotopyCategory}
  {e : (fullSubcategory C (P ⊓ Q) : SSet.{u}) ⟶ N} {j : N ⟶ (fullSubcategory C (P ⊓ Q) : SSet.{u})}
  {i : (fullSubcategory C (P ⊓ Q) : SSet.{u}) ⟶ (fullSubcategory C P₀ : SSet.{u})}

omit [C.Quasicategory] [N.Quasicategory] in
/-- Double truncations, written with the classes `P₀ = P` and `Q₀ = Q`. -/
private theorem isDoubleTruncation_of_eq (hP : P₀ = P) (hQ : Q₀ = Q)
    {π : C ⟶ (fullSubcategory C (P ⊓ Q) : SSet.{u})}
    (hπ : ∃ (τle : C ⟶ (fullSubcategory C Q₀ : SSet.{u}))
      (τge : C ⟶ (fullSubcategory C P₀ : SSet.{u})),
        IsQuasicategoryLeftAdjoint τle (fullSubcategory C Q₀).ι ∧
          IsQuasicategoryLeftAdjoint (fullSubcategory C P₀).ι τge ∧
            π ≫ (fullSubcategory C (P ⊓ Q)).ι =
              (τge ≫ (fullSubcategory C P₀).ι) ≫ τle ≫ (fullSubcategory C Q₀).ι) :
    IsDoubleTruncation P Q π := by
  subst hP hQ
  exact hπ

/-- A quasicategory equivalent to the heart is a full subcategory of `C≥0`. -/
private theorem isFullyFaithful_comp (hj : SSet.categoricalEquivalences j)
    (hi : i ≫ (fullSubcategory C P₀).ι = (fullSubcategory C (P ⊓ Q)).ι) :
    SimplicialMap.IsFullyFaithful (j ≫ i) :=
  SimplicialMap.IsFullyFaithful.comp_of_quasicategories
    (AccessibleLocalization.isFullyFaithful_of_categoricalEquivalences hj)
    (SimplicialMap.IsFullyFaithful.of_comp (hi ▸ isFullyFaithful_fullSubcategory_ι _)
      (isFullyFaithful_fullSubcategory_ι P₀))

/-- The functor `π₀` on `C≥0` is a left adjoint, written with the class `P₀ = P`. -/
private theorem isQuasicategoryLeftAdjoint_comp (hP : P₀ = P)
    (h₁ : AreHomotopic (e ≫ j) (𝟙 _)) (h₂ : AreHomotopic (j ≫ e) (𝟙 _))
    (hi : i ≫ (fullSubcategory C P₀).ι = (fullSubcategory C (P ⊓ Q)).ι)
    {π : C ⟶ (fullSubcategory C (P ⊓ Q) : SSet.{u})} (hπ : IsDoubleTruncation P Q π) :
    IsQuasicategoryLeftAdjoint ((fullSubcategory C P₀).ι ≫ π ≫ e) (j ≫ i) := by
  subst hP
  rw [← Category.assoc]
  exact HigherToposTheory.isQuasicategoryLeftAdjoint_comp _ _ _ _
    (IsDoubleTruncation.isQuasicategoryLeftAdjoint hπ hi)
      (isQuasicategoryLeftAdjoint_of_areHomotopic_id h₁ h₂)

end Localization

/-- Higher Algebra, Remark 1.2.2.13. The heart of a t-structure is a localization of `C≥0`, so it
has sequential colimits if `C` has them. If the t-structure is compatible with sequential colimits,
then the functors `πₙ` preserve them, and they are exact in the heart. -/
theorem sequentialColimitsExact : HASpec.sequentialColimitsExact.{v, w} := by
  intro C _ P Q hC h hK
  replace hC : IsStable C := hC
  replace h : IsTStructure P Q := h
  replace hK : HasColimitsOfShape sequenceShape C := hK
  have hP : shift P 0 = P := shift_zero hC h.1
  have hQ : shift Q 0 = Q := shift_zero hC h.2.1
  refine ⟨⟨h.hasColimitsOfShape_fullSubcategory_shift_left hC hK 0,
    h.preservesColimitsOfShape_shift_left_ι hC 0⟩, fun A _ _ e j he h₁ h₂ ↦ ?_⟩
  have hj : SSet.categoricalEquivalences j :=
    (SSet.categoricalEquivalences_iff_exists_inverse j).2 ⟨e,
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h₂,
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h₁⟩
  have hA : HasColimitsOfShape sequenceShape (nerve A) :=
    .of_categoricalEquivalences hj (h.hasColimitsOfShape_heart hC hK)
  refine ⟨fun i hi ↦ ⟨isFullyFaithful_comp hj hi, fun π hπ ↦
    isQuasicategoryLeftAdjoint_comp hP h₁ h₂ hi (isDoubleTruncation_of_eq hP hQ hπ)⟩, hA,
    (hasColimitsOfShape_sequenceShape_nerve_iff A).1 hA, fun hcomp ↦ ?_⟩
  have hQ' : StableUnderColimitsOfShape Q sequenceShape := stableUnderColimitsOfShape_iff.2 hcomp
  refine ⟨(PreservesColimitsOfShape.of_categoricalEquivalences hj).comp
    (h.preservesColimitsOfShape_heart_ι hC hK hQ'), fun n π hπ ↦ ?_, ?_⟩
  · refine PreservesColimitsOfShape.comp (IsHomotopyObjectFunctor.preservesColimitsOfShape hC h hK
      hQ' (n := n) (π := π) ?_) (.of_categoricalEquivalences he)
    obtain ⟨s, t, π₀, hs, ht, hπ₀, hπ⟩ := hπ
    exact ⟨s, t, π₀, isSuspensionSection_iff.2 hs, isLoopSection_iff.2 ht,
      isDoubleTruncation_of_eq hP hQ hπ₀, hπ⟩
  · intro _
    have := h.hasExactColimitsOfShape_nat hC hK hQ' hj
    refine ⟨inferInstance, fun F G f hf a b ha hb ↦ ?_⟩
    have := NatTrans.mono_of_mono_app f
    exact CategoryTheory.Limits.colim.map_mono' f ha hb _ fun k ↦ ha.fac _ k

end HABook
