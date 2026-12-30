module

public import HASpec.Ch01.S04.S02.I026
import HigherAlgebra.Localization.PresheafRestriction
import HigherAlgebra.Pointed.PresheafProperties
import HigherAlgebra.Pointed.Presheaves

open CategoryTheory MonoidalClosed Opposite SSet HigherToposTheory
open HigherAlgebra.Pointed HigherAlgebra.Localization
open LeanFormalizations.Quasicategories (IsZero IsPointed IsInitial IsFinal)
open scoped Simplicial

universe u v

/-- Higher Algebra, Lemma 1.4.2.26 (pp. 147–148). Pointed presheaves on a small
pointed quasicategory form the accessible localization at any map from an
initial presheaf to a final presheaf, receive a fully faithful limit-preserving
zero-preserving Yoneda embedding with the universal property for colimit-preserving
functors, are pointed and closed under small limits and weakly contractible
colimits, and are compactly generated. -/
public theorem HABook.pointedPresheaves : HASpec.pointedPresheaves.{u, v} := by
  intro C _ hC A B P R E FromInitialToFinal ClosedColimits
  have hR : ∀ F : P _⦋0⦌, R (HomotopyCategory.mk F) ↔
      ∀ x : C _⦋0⦌, IsZero C x → IsFinal spaces.{u}
        ((evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u}).app (op ⦋0⦌) F) := by
    intro F
    obtain ⟨G, rfl⟩ := (functionSpaceVertexEquiv B spaces.{u}).surjective F
    refine forall_congr' fun x => imp_congr_right fun _ => ?_
    change IsFinal spaces.{u}
      (((functionSpaceVertexEquiv B spaces.{u}).symm
        (functionSpaceVertexEquiv B spaces.{u} G)).app (op ⦋0⦌)
          (printedYonedaEvaluationVertex x)) ↔ _
    rw [Equiv.symm_apply_apply, evalAtVertex_app_functionSpaceVertexEquiv]
  obtain ⟨f₀, hi₀, ht₀⟩ := exists_initialToFinal_presheaves C
  have hloc : ∀ f, FromInitialToFinal f → E = localObjectsSubcategory {f} :=
    fun f hf => pointedPresheaves_eq_localObjectsSubcategory hC R hR hf.1 hf.2
  obtain ⟨j, hj_eq, hj_ff, hj_zero⟩ := exists_pointedYoneda R hR
  have ⟨x₀, hx₀⟩ := hC
  refine ⟨⟨⟨f₀, hi₀, ht₀⟩, hloc⟩,
    isAccessibleLocalization_pointedPresheaves hC R hR,
    j, ⟨hj_eq, hj_ff, hj_zero⟩, ?_,
    ⟨j.app (op ⦋0⦌) (ULift.up x₀), hj_zero x₀ hx₀⟩, ?_,
    preservesSmallLimitDiagrams_pointedYoneda R j hj_eq,
    isCompactlyGeneratedQuasicategory_pointedPresheaves hC R hR⟩
  · intro D _ hD
    exact exists_pointedRestriction hC hD hi₀ ht₀ (hloc f₀ ⟨hi₀, ht₀⟩) j hj_eq
      (fun x hx => (hj_zero x hx).1)
  · intro K _
    exact ⟨closedUnderSmallLimits_pointedPresheaves R hR,
      closedUnderWeaklyContractibleColimits_pointedPresheaves R hR,
      closedUnderFilteredColimits_pointedPresheaves R hR⟩
