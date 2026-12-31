module

public import HASpec.Ch01.S04.S02.I023
import HigherAlgebra.Excision.ChangeOfSource
import HigherAlgebra.Excision.Exactness
import HigherAlgebra.Spectra.Evaluation.ZeroSpherePushout
import HigherAlgebra.Spectra.ExactLift
import HigherAlgebra.Spectra.ExcisiveUniversal
import HigherAlgebra.Spectra.Stability
import HigherAlgebra.Stable.FiniteLimits
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter6.LeftExactInfinityCategories
import HigherToposTheory.Chapter7.ProductFiniteLimits
import LeanFormalizations.Quasicategories.JoyalEquivalenceCriterion

open CategoryTheory MonoidalClosed Opposite SSet HigherToposTheory
open HigherAlgebra.Excision HigherAlgebra.Spectra HigherAlgebra.Stable
open LeanFormalizations.Quasicategories
  (IsFinal categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse)
open scoped Simplicial

universe u

private theorem leftExactFullSubcategory_eq_reducedExcisiveFunctors
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] (hC : IsStable C) :
    (fullSubcategory ((ihom C).obj D) fun x =>
      IsLeftExact ((functionSpaceVertexEquiv C D).symm (HomotopyCategory.objEquiv x))) =
      reducedExcisiveFunctors C D := by
  ext n σ
  let F (x : ((ihom C).obj D).HomotopyCategory) :=
    (functionSpaceVertexEquiv C D).symm (HomotopyCategory.objEquiv x)
  change σ ∈ (fullSubcategory _ fun x => IsLeftExact (F x)).obj n ↔
    σ ∈ (fullSubcategory _ fun x => IsExcisive (F x)).obj n ∧
    σ ∈ (fullSubcategory _ fun x => IsReduced (F x)).obj n
  simp only [mem_fullSubcategory_obj, ← forall_and]
  exact forall_congr' fun _ =>
    ((reduced_excisive_iff_preservesFiniteLimits hC).trans
      (preservesFiniteLimits_iff_isLeftExact hC)).symm.trans and_comm

/-- Higher Algebra, Corollary 1.4.2.23. For a stable source and a target admitting
finite limits, evaluation at the pointed zero-sphere induces an equivalence
on the full subcategories of left-exact functors. -/
public theorem HABook.leftExactSpectrumObjects : HASpec.leftExactSpectrumObjects.{u} := by
  intro C D _ _ hC hLim s0 hs0
  obtain ⟨σ, hi, ha, hb, hpo, hr⟩ := hs0
  let Sp : SSet.{u + 1} := spectrumObjects D
  let : Sp.Quasicategory := quasicategory_spectrumObjects D
  have hStable := IsStable.of_isStableQuasicategory hC
  have hc : AdmitsPushouts C := fun p => hStable.admitsFiniteColimits _ p
  have ht : ∃ t, IsFinal D t :=
    exists_isFinal_of_admitsFiniteColimits_op
      ((LeftExactInfinityCategories.admitsFiniteLimits_iff_exists_isLimitDiagram D).mpr hLim)
  have hp : AdmitsPullbacks D := fun p => hLim _ p
  have hz := isZeroSphere_of_isPushoutSquare σ hi ha hb hpo hr
  dsimp only
  rw [leftExactFullSubcategory_eq_reducedExcisiveFunctors (D := Sp) hStable,
    leftExactFullSubcategory_eq_reducedExcisiveFunctors (D := D) hStable]
  obtain ⟨θ, hθ, hEquiv⟩ :=
    exists_categoricalEquivalence_reducedExcisive_spectrumObjects hStable.1 hc ht hp hz
  refine ⟨θ, hθ, ?_⟩
  -- The interchange comparison gives the mapping-space condition.
  let : (reducedExcisiveFunctors C Sp : SSet.{u + 1}).Quasicategory :=
    quasicategory_reducedExcisiveFunctors C Sp
  let : (reducedExcisiveFunctors C D : SSet.{u + 1}).Quasicategory :=
    quasicategory_reducedExcisiveFunctors C D
  rw [SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences,
    categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse] at hEquiv ⊢
  refine ⟨⟨fun y => ?_⟩, hEquiv.2⟩
  -- Lift a reduced excisive functor and compare its evaluation with the given vertex.
  let E := reducedExcisiveFunctors C D
  let y₀ : (E : SSet.{u + 1}) _⦋0⦌ := HomotopyCategory.objEquiv y
  let f := (functionSpaceVertexEquiv C D).symm y₀.val
  have hf : IsReduced f ∧ IsExcisive f :=
    ⟨(mem_fullSubcategory_obj_zero _ _).1 y₀.property.2,
      (mem_fullSubcategory_obj_zero _ _).1 y₀.property.1⟩
  obtain ⟨F, hF, hEval⟩ := exists_exact_lift_omegaInfinity hStable ht hp ⟨s0, hz⟩ f hf
  have hF' := (reduced_excisive_iff_isExact hStable (isStable_spectrumObjects ht hp)).2 hF
  let x : (reducedExcisiveFunctors C Sp : SSet.{u + 1}) _⦋0⦌ :=
    ⟨functionSpaceVertexEquiv C Sp F,
      (mem_fullSubcategory_obj_zero _ _).2 (by
        change IsExcisive ((functionSpaceVertexEquiv C Sp).symm (functionSpaceVertexEquiv C Sp F))
        rw [Equiv.symm_apply_apply]
        exact hF'.2),
      (mem_fullSubcategory_obj_zero _ _).2 (by
        change IsReduced ((functionSpaceVertexEquiv C Sp).symm (functionSpaceVertexEquiv C Sp F))
        rw [Equiv.symm_apply_apply]
        exact hF'.1)⟩
  refine ⟨HomotopyCategory.mk x, ?_⟩
  have hι : SimplicialMap.IsFullyFaithful E.ι := by
    change SimplicialMap.IsFullyFaithful (reducedExcisiveFunctors C D).ι
    rw [← leftExactFullSubcategory_eq_reducedExcisiveFunctors (D := D) hStable]
    exact isFullyFaithful_fullSubcategory_ι _
  let fullyFaithful := hι.ordinary.some
  obtain ⟨e⟩ := (areHomotopic_iff_nonempty_iso _ _).1 hEval
  have hx :
      (θ.app (op ⦋0⦌) x).val = functionSpaceVertexEquiv C D (F ≫ omegaInfinity D ⟨s0, hz⟩) := by
    have hAt := congrArg
      (fun g : (reducedExcisiveFunctors C Sp : SSet.{u + 1}) ⟶ (ihom C).obj D =>
        g.app (op ⦋0⦌) x) hθ
    change (θ.app (op ⦋0⦌) x).val =
      ((ihom C).map (omegaInfinity D ⟨s0, hz⟩)).app (op ⦋0⦌)
        (functionSpaceVertexEquiv C Sp F) at hAt
    exact hAt.trans (functionSpaceVertexEquiv_post F _)
  have hy : functionSpaceVertexEquiv C D f = y₀.val :=
    (functionSpaceVertexEquiv C D).apply_symm_apply y₀.val
  exact ⟨fullyFaithful.preimageIso
    (eqToIso (congrArg HomotopyCategory.mk hx) ≪≫ e ≪≫
      eqToIso ((congrArg HomotopyCategory.mk hy).trans
        (congrArg (mapHomotopyCategory E.ι).obj
          (HomotopyCategory.objEquiv.symm_apply_apply y))))⟩
