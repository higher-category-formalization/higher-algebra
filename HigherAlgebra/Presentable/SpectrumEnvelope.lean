module

public import HigherAlgebra.Presentable.StableEnvelope
public import HigherAlgebra.Spectra.Evaluation.Defs
import HigherAlgebra.Excision.Exactness
import HigherAlgebra.Excision.FiniteLimitPreservation
import HigherAlgebra.Quasicategory.FullSubcategory
import HigherAlgebra.Quasicategory.RestrictedEquivalences
import HigherAlgebra.Spectra.ExcisiveUniversal
import HigherAlgebra.Spectra.PointwiseExactness
import HigherAlgebra.Spectra.Presentable
import HigherAlgebra.Spectra.Stability
import HigherAlgebra.Stable.FiniteLimits
import HigherToposTheory.Chapter4.FullSubcategoryIsofibration
import HigherToposTheory.Chapter5.PresentableSmallLimits
import HigherToposTheory.Chapter7.CellLikePullback.RTopSquareCriterion

/-!
# Spectrum objects give a stable envelope

Let `C` be a presentable ∞-category. We show that the functor `Ω^∞` from the spectrum objects of `C`
to `C` is a stable envelope of `C`.

The spectrum objects form a presentable stable ∞-category, and `Ω^∞` is a categorical fibration with
a left adjoint. Let `E` be a presentable stable ∞-category. Composition with `Ω^∞` is an equivalence
between the reduced excisive functors from `E` to the spectrum objects and those from `E` to `C`.
Every functor with a left adjoint preserves finite limits, and so it is reduced and excisive because
`E` is stable. A reduced excisive functor to the spectrum objects is exact, and it has a left
adjoint if and only if its composite with `Ω^∞` has one. So the equivalence restricts to the
functors with left adjoints.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open HigherAlgebra.Excision HigherAlgebra.FiniteSpaces HigherAlgebra.Spectra HigherAlgebra.Stable
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open LeanFormalizations.Quasicategories (IsStableQuasicategory)
open scoped Simplicial

universe u

namespace HigherAlgebra.Presentable

variable {C D : SSet.{u + 1}}

/-- A functor between quasicategories stays a right adjoint if it is replaced by an equivalent
functor. -/
instance isClosedUnderIsomorphisms_rightAdjointFunctors [C.Quasicategory] [D.Quasicategory] :
    ObjectProperty.IsClosedUnderIsomorphisms (C := ((ihom D).obj C).HomotopyCategory) fun F ↦
      ∃ L : C ⟶ D, IsQuasicategoryLeftAdjoint L
        ((functionSpaceVertexEquiv D C).symm (HomotopyCategory.objEquiv F)) where
  of_iso {F G} i := by
    rintro ⟨L, hL⟩
    have h : AreHomotopic ((functionSpaceVertexEquiv D C).symm (HomotopyCategory.objEquiv F))
        ((functionSpaceVertexEquiv D C).symm (HomotopyCategory.objEquiv G)) := by
      rw [areHomotopic_iff_nonempty_iso, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact ⟨i⟩
    exact ⟨L, (h.isQuasicategoryLeftAdjoint_iff_right L).1 hL⟩

/-- The spectrum objects form a full subcategory of the functor category. -/
private theorem spectrumObjects_eq (C : SSet.{u + 1}) :
    spectrumObjects C = fullSubcategory _ fun F ↦
      IsSpectrumObject ((functionSpaceVertexEquiv _ C).symm (HomotopyCategory.objEquiv F)) := by
  apply le_antisymm
  · have h := (range_le_spectrumObjects_iff (spectrumObjects C).ι).1 (by simp)
    simpa using range_le_fullSubcategory_of_vertices (fun F ↦
      IsSpectrumObject ((functionSpaceVertexEquiv _ C).symm (HomotopyCategory.objEquiv F)))
        (spectrumObjects C).ι h
  · have h := (range_le_spectrumObjects_iff (fullSubcategory _ fun F ↦ IsSpectrumObject
      ((functionSpaceVertexEquiv _ C).symm (HomotopyCategory.objEquiv F))).ι).2
        fun x ↦ Quasicategory.prop_fullSubcategory x
    simpa using h

/-- The functor `Ω^∞` is a categorical fibration. -/
theorem isCategoricalFibration_omegaInfinity [C.Quasicategory]
    (z : {x : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌ // IsZeroSphere x}) :
    IsCategoricalFibration (omegaInfinity C z) := by
  rw [SimplicialMap.isCategoricalFibration_iff_categoricalFibrations]
  refine categoricalFibrations.comp_mem _ _ ?_
    ((categoricalFibrations_iff_quasicategoryIsofibrations _).2
      (CellLikePullback.quasicategoryIsofibrations_evalAtVertex z.1))
  have : ObjectProperty.IsClosedUnderIsomorphisms
      (C := ((ihom (pointedFiniteSpaces.{u} : SSet.{u + 1})).obj C).HomotopyCategory) fun F ↦
        IsSpectrumObject ((functionSpaceVertexEquiv _ C).symm (HomotopyCategory.objEquiv F)) :=
    { of_iso := fun {F G} i hF ↦ hF.of_areHomotopic (by
        rw [areHomotopic_iff_nonempty_iso, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact ⟨i⟩) }
  rw [spectrumObjects_eq]
  exact categoricalFibrations_fullSubcategory_ι _

/-- Functors with a left adjoint out of a stable ∞-category are reduced and excisive. -/
private theorem rightAdjointFunctors_le [C.Quasicategory] [D.Quasicategory] (hD : IsStable D) :
    (rightAdjointFunctors D C) ≤ reducedExcisiveFunctors D C := by
  have h := (range_le_reducedExcisiveFunctors_iff (rightAdjointFunctors D C).ι).2 fun x ↦
    (reduced_excisive_iff_preservesFiniteLimits hD).2
      (preservesFiniteLimits_of_isQuasicategoryLeftAdjoint
        (Quasicategory.prop_fullSubcategory x).choose_spec)
  simpa using h

/-- **Stable envelopes of presentable ∞-categories exist.** For a presentable ∞-category `C`, the
functor `Ω^∞` from the spectrum objects of `C` to `C` is a stable envelope of `C`. -/
theorem isStableEnvelope_omegaInfinity [C.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, u + 1} C)
    (z : {x : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌ // IsZeroSphere x}) :
    IsStableEnvelope C (omegaInfinity C z) := by
  have := quasicategory_spectrumObjects C
  have hs := isStable_spectrumObjects_of_isPresentable hC
  refine ⟨isCategoricalFibration_omegaInfinity z, isStable_iff_isStableQuasicategory.1 hs,
    isPresentableQuasicategory_spectrumObjects hC, exists_leftAdjoint_ι_evalAtVertex hC z.1,
    fun E _ hE hEs ↦ ?_⟩
  have hE' := isStable_iff_isStableQuasicategory.2 hEs
  have := quasicategory_reducedExcisiveFunctors E C
  have := quasicategory_reducedExcisiveFunctors E (spectrumObjects C : SSet.{u + 1})
  obtain ⟨θ, hθ, hθe⟩ := exists_categoricalEquivalence_reducedExcisive_spectrumObjects hE'.1
    (isStable_iff_admitsPullbacks_and_admitsPushouts.1 hE').2.2.1
    (IsPresentableQuasicategory.exists_final.{u, 0} hC)
    (fun p ↦ exists_limitDiagram_of_finite hC p) z.2
  refine Quasicategory.exists_categoricalEquivalences_of_le hθ
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1 hθe)
    (rightAdjointFunctors_le hE') (rightAdjointFunctors_le hE') fun x ↦ ?_
  have hx := (range_le_reducedExcisiveFunctors_iff (reducedExcisiveFunctors E _).ι).1 (by simp) x
  have hx' := (reduced_excisive_iff_isExact hE' hs).1 hx
  refine (exists_leftAdjoint_iff_comp_omegaInfinity hC hE hEs z _ hx').trans (iff_of_eq
    (congrArg (fun F ↦ ∃ L : C ⟶ E, IsQuasicategoryLeftAdjoint L F) ?_))
  apply (functionSpaceVertexEquiv E C).injective
  rw [← functionSpaceVertexEquiv_post, Equiv.apply_symm_apply]
  exact (Equiv.apply_symm_apply _ _).symm

end HigherAlgebra.Presentable
