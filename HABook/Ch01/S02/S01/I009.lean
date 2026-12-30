module

public import HASpec.Ch01.S02.S01.I009
import HigherAlgebra.Stable.ShiftedMappingSpaces
import HigherAlgebra.Stable.TruncatedObjects

/-! # Proof of Higher Algebra, Warning 1.2.1.9 -/

public section

open CategoryTheory HigherAlgebra.Stable HigherToposTheory

universe u

/-- Higher Algebra, Warning 1.2.1.9. The truncated objects of a stable quasicategory are its zero
objects. For a t-structure, the `k`-truncated objects of `C≥0` are the objects of `C≥0` in `C≤k`,
and `τ≤k` restricts to a left adjoint of the inclusion of these objects in `C≥0`. -/
theorem HABook.truncatedObjects : HASpec.truncatedObjects.{u} := by
  intro C _ (hC : IsStable C)
  obtain ⟨p⟩ := hC.hasFiniteProducts_and_nonempty_preadditive.2
  refine ⟨hC.isTruncatedObject_iff_isZero, ⟨p, ?_⟩, fun x y k hk => ?_, ?_⟩
  · rintro s ⟨hs : IsSuspensionFamily s, -⟩
    obtain ⟨Φ, h₁, h₂, h₃, h₄⟩ := hs.exists_homotopyGroupEquiv hC
    exact ⟨fun n y o h => Φ n y o ((isNullMap_iff hC).2 h), fun y o h => h₁ y o _,
      fun n y o h => h₂ n y o _, fun n y z o o' h h' => h₃ n y z o o' _ _,
      fun hx n o h => h₄ hx n o _⟩
  · constructor
    · rintro h s ⟨hs : IsSuspensionFamily s, rfl⟩ n hn
      exact (hs.isHomotopyTruncated_iff hC hk).1 h _ (by lia)
    · intro h
      obtain ⟨s, hs, rfl⟩ := hC.exists_isSuspensionFamily y 0
      refine (hs.isHomotopyTruncated_iff hC hk).2 fun n hn => ?_
      have := h s ⟨hs, rfl⟩ (-n) (by lia)
      rwa [neg_neg] at this
  · intro P Q (h : IsTStructure P Q) below above
    have hP : above 0 = fullSubcategory C P := congrArg (fullSubcategory C) (shift_zero hC h.1)
    rw [hP]
    refine ⟨fun x k hk => ?_, fun k hk => ⟨fun x => ?_, fun τ hτ => ?_⟩⟩
    · refine (mem_fullSubcategory_obj_zero _ x).trans
        ((h.shift_right_iff_isHomotopyTruncated hC hk).trans ?_)
      exact forall_congr' fun y => imp_congr_left (mem_fullSubcategory_obj_zero P y).symm
    · exact (h.isTruncatedObject_iff hC hk x).trans (mem_fullSubcategory_obj_zero _ _).symm
    · exact h.exists_isQuasicategoryLeftAdjoint_truncatedObjects hC hk hτ
