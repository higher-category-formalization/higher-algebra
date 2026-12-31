module

public import HigherAlgebra.Excision.Defs
public import HigherAlgebra.Stable.StableQuasicategory
public import HigherToposTheory.Chapter4.FiniteColimits
public import HigherToposTheory.Chapter5.RightExact
import HigherAlgebra.Stable.FiniteLimits
import HigherAlgebra.Pointed.FiberPullbacks
import HigherAlgebra.Pointed.CofiberSequences
import HigherToposTheory.Chapter5.RightExactColimits
import HigherToposTheory.Chapter6.FiniteLimitColimitRelations

/-!
# Right exact functors into a stable target

For HA 1.4.2.19 and 1.4.2.21 the source need not be pointed. In particular,
the test on finite spaces concerns the image of the empty space. We identify
the two full subcategories inside the same functor category, so the equality
can be used before restricting evaluation or precomposition.
-/

public section

open CategoryTheory MonoidalCategory Opposite SSet HigherToposTheory
open HigherAlgebra.Pointed HigherAlgebra.Stable
open LeanFormalizations.Quasicategories (IsInitial IsFinal)
open scoped Simplicial

universe u

namespace HigherAlgebra.Excision

variable {C D : SSet.{u}} [D.Quasicategory] {F : C ⟶ D}

/-- In a stable target, excision is precisely preservation of pushouts.
This tests existing pushouts and requires no colimit hypothesis on the source. -/
theorem isExcisive_iff_preservesPushouts (hD : IsStable D) :
    IsExcisive F ↔ PreservesPushouts F := by
  unfold IsExcisive PreservesPushouts
  rw [← (horn20RightConeIsoSquare.symm.homCongr (Iso.refl C)).forall_congr_right]
  apply forall_congr'
  intro σ
  rw [← hD.isPushoutSquare_iff_isPullbackSquare]
  simp only [IsPushoutSquare, Iso.homCongr_apply, Iso.symm_inv, Iso.refl_hom,
    Category.comp_id, Category.assoc]

variable [C.Quasicategory]

/-- A right exact functor into a stable target is the same as an excisive
functor sending every initial object to a final object. -/
theorem isRightExact_iff_isExcisive_and_initial_to_final
    (fin : AdmitsFiniteColimits C) (hD : IsStable D) :
    IsRightExact F ↔ IsExcisive F ∧ ∀ i, IsInitial C i → IsFinal D (F.app (op ⦋0⦌) i) := by
  have h : IsRightExact F ↔ PreservesFiniteColimits F := by
    rw [isRightExact_iff_preservesFiniteColimits
      ((FiniteLimitColimit.isKappaClosed_aleph0_iff_admitsFiniteColimits C).mpr fin)]
    exact ⟨fun hf _ hK _ hq => hf hK hq, fun hf _ hK q hq => @hf _ hK q hq⟩
  rw [h, preservesFiniteColimits_iff_preservesInitialObjects_and_preservesPushouts fin,
    isExcisive_iff_preservesPushouts hD, and_comm]
  apply and_congr_right
  intro _
  obtain ⟨z, hz⟩ := hD.1
  exact ⟨fun hi i h => (isZero_of_isInitial hD.1 (hi i h)).2,
    fun hf i h => (isZero_of_isFinal hz (hf i h)).1⟩

/-- The subcategory `Exc₀(C,D)` of HA 1.4.2.19 equals the full subcategory
of right exact functors. This is the identification used in HA 1.4.2.21. -/
theorem excisiveFunctors_inf_initialToFinal_eq_rightExact
    (fin : AdmitsFiniteColimits C) (hD : IsStable D) :
    (excisiveFunctors C D ⊓ fullSubcategory ((ihom C).obj D) fun x =>
      let F := (functionSpaceVertexEquiv C D).symm (HomotopyCategory.objEquiv x)
      ∀ i, IsInitial C i → IsFinal D (F.app (op ⦋0⦌) i)) =
    fullSubcategory ((ihom C).obj D) fun x =>
      IsRightExact ((functionSpaceVertexEquiv C D).symm (HomotopyCategory.objEquiv x)) := by
  ext d x
  change (_ ∈ (excisiveFunctors C D).obj d ∧ _ ∈ (fullSubcategory _ _).obj d) ↔ _
  simp only [excisiveFunctors, mem_fullSubcategory_obj,
    isRightExact_iff_isExcisive_and_initial_to_final fin hD, forall_and]

end HigherAlgebra.Excision
