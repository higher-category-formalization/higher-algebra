module

public import HigherAlgebra.Limits.ColimitsOfShape
public import HigherAlgebra.Stable.TStructure
public import HigherToposTheory.Chapter4.KappaSmallColimitStableSubcategory
import HigherAlgebra.Limits.ColimitPreservation
import HigherAlgebra.Stable.ShiftFunctors
import HigherAlgebra.Stable.TruncationFunctors
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.SiftedPresheafGeneration
import HigherToposTheory.Chapter6.StronglySaturatedReflections

/-!
# t-structures and colimits of one shape

Let `C` be a stable quasicategory and let `K` be a simplicial set. A t-structure on `C` with the
classes `P` of connective and `Q` of coconnective objects is compatible with colimits of shape `K`
if `Q` is closed under these colimits. The class `P` is always closed under them. If `K` is the
nerve of the natural numbers, then this is compatibility with sequential colimits.

If `Q` is closed under colimits of shape `K`, then so are its shifts
(`stableUnderColimitsOfShape_shift`). The reason is that suspension and loops are inverse
equivalences, so both preserve colimits.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherAlgebra.Limits HigherAlgebra.Pointed
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C : SSet.{u}} [C.Quasicategory] {K : SSet.{u}}

private theorem IsStable.exists_sections (hC : IsStable C) :
    ∃ σ τ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C,
      IsSuspensionSection σ ∧ IsLoopSection τ := by
  obtain ⟨σ, hσ⟩ := exists_isSuspensionSection hC.1 hC.hasCofiber
  obtain ⟨τ, hτ⟩ := exists_isLoopSection hC.1 hC.hasFiber
  exact ⟨σ, τ, hσ, hτ⟩

omit [C.Quasicategory] in
private theorem isSuspension_of_isSuspensionSquare {x y : C _⦋0⦌}
    {q : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) _⦋0⦌} (h : IsSuspensionSquare x y q) :
    IsSuspension x y := by
  obtain ⟨σ, rfl⟩ := (SSet.functionSpaceVertexEquiv _ C).surjective q
  obtain ⟨h₁, h₂, h₃, h₄⟩ := isSuspensionSquare_iff.1 h
  rw [Equiv.symm_apply_apply] at h₁
  simp only [evalAtVertex_app_functionSpaceVertexEquiv] at h₂ h₃ h₄
  exact ⟨σ, h₁, h₂, h₃, h₄⟩

/-- If a class of objects of a stable quasicategory is closed under isomorphism and under colimits
of shape `K`, then its shifts are closed under colimits of shape `K`. -/
theorem stableUnderColimitsOfShape_shift (hC : IsStable C) {Q : ObjectProperty C.HomotopyCategory}
    (hQ : Q.IsClosedUnderIsomorphisms) (h : StableUnderColimitsOfShape Q K) (n : ℤ) :
    StableUnderColimitsOfShape (shift Q n) K := by
  obtain ⟨σ, τ, hσ, hτ⟩ := hC.exists_sections
  have h₁ := hC.areHomotopic_suspension_comp_loopFunctor hσ hτ
  have h₂ := hC.areHomotopic_loopFunctor_comp_suspension hσ hτ
  have hS : PreservesColimitsOfShape K (suspension σ) :=
    .of_isQuasicategoryLeftAdjoint (isQuasicategoryLeftAdjoint_of_areHomotopic_id h₁ h₂)
  have hL : PreservesColimitsOfShape K (loopFunctor τ) :=
    .of_isQuasicategoryLeftAdjoint (isQuasicategoryLeftAdjoint_of_areHomotopic_id h₂ h₁)
  -- The shift by one more or one less is tested on the loop objects or on the suspensions.
  have hs (n : ℤ) (x : C _⦋0⦌) :
      shift Q (n + 1) (mk ((suspension σ).app _ x)) ↔ shift Q n (mk x) := by
    rw [← shift_shift hC hQ]
    exact (isSuspension_of_isSuspensionSquare (hσ.isSuspensionSquare x)).shift_one_iff hC
      (isClosedUnderIsomorphisms_shift hC hQ n)
  have hl (n : ℤ) (x : C _⦋0⦌) :
      shift Q (n + 1) (mk x) ↔ shift Q n (mk ((loopFunctor τ).app _ x)) := by
    rw [← shift_shift hC hQ]
    exact (isSuspension_of_isSuspensionSquare
      (hC.isSuspensionSquare_iff_isLoopSquare.2 (hτ.isLoopSquare x))).shift_one_iff hC
        (isClosedUnderIsomorphisms_shift hC hQ n)
  have key₁ (n : ℤ) (H : StableUnderColimitsOfShape (shift Q n) K) :
      StableUnderColimitsOfShape (shift Q (n + 1)) K := by
    rw [stableUnderColimitsOfShape_iff] at H ⊢
    intro c hc hk
    rw [hl, ← colimitConeApex_comp_app]
    exact H _ (hL c hc) fun k ↦ (hl n _).1 (hk k)
  have key₂ (n : ℤ) (H : StableUnderColimitsOfShape (shift Q (n + 1)) K) :
      StableUnderColimitsOfShape (shift Q n) K := by
    rw [stableUnderColimitsOfShape_iff] at H ⊢
    intro c hc hk
    rw [← hs, ← colimitConeApex_comp_app]
    exact H _ (hS c hc) fun k ↦ (hs n _).2 (hk k)
  induction n using Int.induction_on with
  | zero => rwa [shift_zero hC hQ]
  | succ i ih => exact key₁ _ ih
  | pred i ih => exact key₂ _ (by rwa [sub_add_cancel])

/-- For a t-structure on a stable quasicategory with colimits of shape `K`, the full subcategory of
the objects in degrees `≤ n` has colimits of shape `K`. -/
theorem IsTStructure.hasColimitsOfShape_fullSubcategory_shift (hC : IsStable C)
    {P Q : ObjectProperty C.HomotopyCategory} (h : IsTStructure P Q)
    (hK : HasColimitsOfShape K C) (n : ℤ) :
    HasColimitsOfShape K (fullSubcategory C (shift Q n) : SSet.{u}) :=
  hK.of_isReflectiveSubcategory ((h.isTruncationPair_add_one hC n).isReflectiveSubcategory hC)

end HigherAlgebra.Stable
