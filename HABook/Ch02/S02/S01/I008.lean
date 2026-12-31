module

public import HASpec.Ch02.S02.S01.I008
import HigherAlgebra.Operad.TruncationCompatibility

public section

open CategoryTheory HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory Opposite SSet
open scoped Simplicial

universe u

namespace HABook

/-- Higher Algebra, Proposition 2.2.1.8. -/
theorem truncationsCompatible : HASpec.truncationsCompatible.{u} := by
  intro O X _ _ r p hr ⟨hp, hq⟩ A B ⟨hAB, hE, hA⟩ i
  have := ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have hs : IsFiberwiseStable r p A := fun N T' T U g f hT hf ↦
    (hA N T' T U g f hT hf).imp fun _ h ↦ ⟨isTensorFunctor_iff.2 h.1, h.2⟩
  have hP : (fiberwiseProperty r A).IsClosedUnderIsomorphisms :=
    hs.isClosedUnderIsomorphisms_fiberwiseProperty fun T hT ↦ (hAB T hT).2.1
  have hD := isRepleteClass_fiberClass (p := p ≫ r) (fiberwiseProperty r A)
  have h := hs.isStableUnderOperations hp
  -- The property that defines the connective part.
  have hc : _ = directSums (p ≫ r) (fiberClass (fiberwiseProperty r A)) := funext fun x ↦ propext
    (directSums_fiberwiseProperty_iff (A := A) hq.1 (x := HomotopyCategory.objEquiv x)).symm
  have hp' := h.isCocartesianFibration hp hr.1 hD
  have hq' := hD.isInfinityOperad hq
  have hι (e : (Δ[1] : SSet.{u}) ⟶ (HigherToposTheory.fullSubcategory X
      (directSums (p ≫ r) (fiberClass (fiberwiseProperty r A))) : SSet.{u}))
      (he : HigherToposTheory.IsCocartesianEdge ((HigherToposTheory.fullSubcategory X _).ι ≫ p) e) :
      HigherToposTheory.IsCocartesianEdge p (e ≫ (HigherToposTheory.fullSubcategory X _).ι) := by
    have := (h.isCocartesianEdge_iff hp hr.1 hD (e := Edge.mk' (SSet.yonedaEquiv e))).1
      ((congrArg _ (Equiv.symm_apply_apply _ e)).mpr he)
    exact (congrArg _ ((congrArg _ (SSet.yonedaEquiv_comp _ _).symm).trans
      (Equiv.symm_apply_apply _ _))).mp this
  have hPA (T) (hT : r.app (op ⦋0⦌) T = ComposableArrows.mk₀ (FinitePointed.obj 1))
      (c : (HigherToposTheory.PresentableFibrations.strictFiber p T) _⦋0⦌) :
      directSums (p ≫ r) (fiberClass (fiberwiseProperty r A)) (HomotopyCategory.mk
        ((Limits.pullback.fst p (SSet.const T)).app (op ⦋0⦌) c)) ↔ A T (HomotopyCategory.mk c) :=
    (hD.directSums_iff_of_one ((congrArg (r.app (op ⦋0⦌)) (strictFiber_over c)).trans hT)).trans
      (fiberClass_fiberwiseProperty_iff hT c)
  have hE' := fun N T' T U g f hT hf ↦
    (hE N T' T U g f hT hf).imp fun _ ↦ And.imp_left isTensorFunctor_iff.2
  have hτ := fun n T hT ↦ exists_comp_baseChangeMap_ι_eq_truncation (hAB T hT).1 (hAB T hT).2
    (hPA T hT) n
  have hL := fun n τ hτ ↦ isCompatibleFamily_of_truncation (B := B) (τ := τ) hr hp hq hp' hq' hι hPA
    hAB hE' hs n hτ
  generalize directSums (p ≫ r) (fiberClass (fiberwiseProperty r A)) = P at *
  subst hc
  refine ⟨⟨inferInstance, hp', hq'⟩, fun n ↦ ⟨hτ n, fun τ h' ↦ ⟨fun T hT ↦ ?_, ?_⟩⟩⟩
  · obtain ⟨t, ht, ht'⟩ := h' T hT
    exact isLocalizationEndofunctor_of_truncation (hAB T hT).1 (hAB T hT).2 ht ht'
  · exact fun N T' T U g f hT hf ↦ (hL n τ h' N T' T U g f hT hf).imp fun _ ↦
      And.imp_left isTensorFunctor_iff.1

end HABook
