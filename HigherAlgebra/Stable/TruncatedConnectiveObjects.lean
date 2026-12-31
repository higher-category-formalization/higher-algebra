module

public import HigherAlgebra.Limits.ColimitsOfShape
public import HigherAlgebra.Stable.TruncationPair
import HigherAlgebra.Limits.TruncatedRealizations
import HigherAlgebra.Quasicategories.TruncatedKanComplexes
import HigherAlgebra.Stable.FiniteLimits
import HigherAlgebra.Stable.HeartFunctors
import HigherAlgebra.Stable.TruncatedMappingSpaces
import HigherAlgebra.Stable.TruncationExchange
import HigherAlgebra.Stable.TruncationFunctors
import HigherAlgebra.Stable.TruncationSequence
import HigherToposTheory.Chapter5.ArrowsInvertedByObjects
import HigherToposTheory.Chapter5.CombinatorialModelPresentability
import HigherToposTheory.Chapter7.LocalizedColimitCones

/-!
# Connective truncated objects

Let `P` and `Q` be the two halves `C≥0` and `C≤0` of a t-structure on a stable quasicategory `C`.
For each integer `k` we study the objects of `C≥0` that lie in `C≤k`.

They form a quasicategory with truncated mapping spaces, and it has finite colimits: truncate the
colimit in `C`. So it has geometric realizations, and functors between two such quasicategories
which preserve finite colimits preserve geometric realizations.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherAlgebra.Limits
open HigherToposTheory.CombinatorialModelPresentability (edgeOfSimplicialMap)
open LeanFormalizations.Quasicategories (cylinderMappingFiber)
open SSet (Edge)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C : SSet.{u}} [C.Quasicategory]

/-- Let `(A, B)` and `(A', B')` be truncation pairs such that one of the classes `B` and `B'`
contains the other. Then each object `x` of `A` has a localization `x ⟶ t` for the class `B'` such
that `t` lies in `A`. -/
theorem IsTruncationPair.exists_isLocalizationMorphism_of_left (hC : IsStable C)
    {A B A' B' : ObjectProperty C.HomotopyCategory} (h : IsTruncationPair A B)
    (h' : IsTruncationPair A' B') (hB : B ≤ B' ∨ B' ≤ B) {x : C _⦋0⦌} (hx : A (mk x)) :
    ∃ (t : C _⦋0⦌) (e : Edge x t), A (mk t) ∧ B' (mk t) ∧
      IsLocalizationMorphism B' (SSet.yonedaEquiv.symm e.edge) := by
  obtain ⟨a, t, f, g, hfg, ha, ht⟩ := h'.exists_hasFiberSequence x
  refine ⟨t, g, h.left_of_bijective_comp hC hB (q := homMk g) ht (fun w hw ↦ ?_) hx, ht,
    h'.isLocalizationMorphism hC hfg ha ht⟩
  induction w using SSet.HomotopyCategory.rec with | mk w => ?_
  exact h'.bijective_homMk_comp hC hfg ha ht hw

/-- The mapping spaces from objects of `C≥0` to objects of `C≤n` are `n`-truncated. -/
theorem IsTStructure.isHomotopyTruncated (hC : IsStable C)
    {P Q : ObjectProperty C.HomotopyCategory} (h : IsTStructure P Q) {x y : C _⦋0⦌}
    (hx : P (mk x)) {n : ℕ} (hy : shift Q n (mk y)) :
    IsHomotopyTruncated n (cylinderMappingFiber x y) := by
  obtain ⟨s, hs, rfl⟩ := hC.exists_isSuspensionFamily x 0
  exact hs.isHomotopyTruncated hC (k := n) fun m hm ↦
    (h.isTruncationPair hC m).subsingleton_hom ⟨s, hs, hx, rfl⟩
      (h.shift_right_mono hC (by lia) _ hy)

/-- A localization for a class is a localization for each smaller class that contains its target. -/
private theorem isLocalizationMorphism_of_le {R R' : ObjectProperty C.HomotopyCategory}
    (h : R ≤ R') {x t : C _⦋0⦌} {e : Edge x t}
    (he : IsLocalizationMorphism R' (SSet.yonedaEquiv.symm e.edge)) (ht : R (mk t)) :
    IsLocalizationMorphism R (SSet.yonedaEquiv.symm e.edge) := by
  have ht' : edgeTarget (SSet.yonedaEquiv.symm e.edge) = t :=
    (edgeOfSimplicialMap _).tgt_eq.symm.trans
      ((congrArg (C.δ 0) (Equiv.apply_symm_apply _ _)).trans e.tgt_eq)
  exact (isLocalizationMorphism_iff_mem_arrowsInvertedBy R _).2 ⟨by rwa [ht'], fun z hz ↦
    ((isLocalizationMorphism_iff_mem_arrowsInvertedBy R' _).1 he).2 z (h _ hz)⟩

/-- Let `(A, B)` and `(A', B')` be truncation pairs such that one of the classes `B` and `B'`
contains the other. The full subcategory of the objects that lie in `A` and in `B'` has finite
colimits. -/
theorem IsTruncationPair.admitsFiniteColimits_fullSubcategory_inf (hC : IsStable C)
    {A B A' B' : ObjectProperty C.HomotopyCategory} (h : IsTruncationPair A B)
    (h' : IsTruncationPair A' B') (hB : B ≤ B' ∨ B' ≤ B) :
    AdmitsFiniteColimits (fullSubcategory C (A ⊓ B') : SSet.{u}) := by
  intro K _ p
  obtain ⟨c, hc, hc'⟩ := hC.admitsFiniteColimits K (p ≫ (fullSubcategory C (A ⊓ B')).ι)
  have hm (k : K _⦋0⦌) : (A ⊓ B') (mk ((simplicialJoinInl K Δ[0] ≫ c).app _ k)) := by
    rw [hc]
    exact (mem_fullSubcategory_obj_zero _ _).1 (p.app _ k).2
  have hr := h.range_le_of_isColimitDiagram hC hc'
    (range_le_fullSubcategory_of_vertices _ _ fun k ↦ (hm k).1)
  obtain ⟨t, e, ht, ht', he⟩ := h.exists_isLocalizationMorphism_of_left hC h' hB
    (x := colimitConeApex c) ((mem_fullSubcategory_obj_zero _ _).1
      (hr _ ⟨simplicialRightConeVertex K, (SSet.yonedaEquiv_comp _ _).symm⟩))
  obtain ⟨r, hr₁, hr₂, -⟩ := exists_isColimitDiagram_fullSubcategory_of_isLocalizationMorphism hc'
    hm e (isLocalizationMorphism_of_le inf_le_right he ⟨ht, ht'⟩)
  refine ⟨r, ?_, hr₂⟩
  rw [← cancel_mono (fullSubcategory C (A ⊓ B')).ι, ← hc]
  exact (Category.assoc _ _ _).trans hr₁

namespace IsTStructure

variable {P Q : ObjectProperty C.HomotopyCategory}

/-- The quasicategory of the objects of `C≥0` that lie in `C≤k` has finite colimits. -/
theorem admitsFiniteColimits_fullSubcategory_inf_shift (hC : IsStable C) (h : IsTStructure P Q)
    (k : ℤ) : AdmitsFiniteColimits (fullSubcategory C (P ⊓ shift Q k) : SSet.{u}) := by
  have h' := h.isTruncationPair hC (k + 1)
  rw [add_sub_cancel_right] at h'
  exact (h.isTruncationPair_left hC).admitsFiniteColimits_fullSubcategory_inf hC h'
    ((le_total (-1) k).imp (h.shift_right_mono hC ·) (h.shift_right_mono hC ·))

private theorem isHomotopyTruncated_fullSubcategory (hC : IsStable C) (h : IsTStructure P Q)
    {k : ℤ} {n : ℕ} (hk : k ≤ n) (x y : (fullSubcategory C (P ⊓ shift Q k) : SSet.{u}) _⦋0⦌) :
    IsHomotopyTruncated n (cylinderMappingFiber x y) :=
  (HigherAlgebra.Quasicategories.isHomotopyTruncated_fullSubcategory_iff x y n).2
    (h.isHomotopyTruncated hC ((mem_fullSubcategory_obj_zero _ _).1 x.2).1
      (h.shift_right_mono hC hk _ ((mem_fullSubcategory_obj_zero _ _).1 y.2).2))

/-- The quasicategory of the objects of `C≥0` that lie in `C≤k` has geometric realizations. -/
theorem hasColimitsOfShape_simplicialObjectShape_inf_shift (hC : IsStable C)
    (h : IsTStructure P Q) (k : ℤ) :
    HasColimitsOfShape simplicialObjectShape (fullSubcategory C (P ⊓ shift Q k) : SSet.{u}) :=
  have := fullSubcategory_quasicategory (P ⊓ shift Q k)
  hasColimitsOfShape_simplicialObjectShape_of_isHomotopyTruncated
    (h.isHomotopyTruncated_fullSubcategory hC k.self_le_toNat)
    (h.admitsFiniteColimits_fullSubcategory_inf_shift hC k)

/-- Let `C` and `D` have t-structures. A functor from the objects of `C≥0` in `C≤k` to the objects
of `D≥0` in `D≤l` preserves geometric realizations if it preserves finite colimits. -/
theorem preservesColimitsOfShape_simplicialObjectShape_inf_shift (hC : IsStable C)
    (h : IsTStructure P Q) {D : SSet.{u}} [D.Quasicategory] (hD : IsStable D)
    {P' Q' : ObjectProperty D.HomotopyCategory} (h' : IsTStructure P' Q') {k l : ℤ}
    {F : (fullSubcategory C (P ⊓ shift Q k) : SSet.{u}) ⟶
      (fullSubcategory D (P' ⊓ shift Q' l) : SSet.{u})} (hF : PreservesFiniteColimits F) :
    PreservesColimitsOfShape simplicialObjectShape F := by
  have := fullSubcategory_quasicategory (P ⊓ shift Q k)
  have := fullSubcategory_quasicategory (P' ⊓ shift Q' l)
  exact preservesColimitsOfShape_simplicialObjectShape_of_isHomotopyTruncated
    (h.isHomotopyTruncated_fullSubcategory hC (by omega))
    (h'.isHomotopyTruncated_fullSubcategory hD (by omega))
    (h.admitsFiniteColimits_fullSubcategory_inf_shift hC k) hF (n := max k.toNat l.toNat)

end IsTStructure

end HigherAlgebra.Stable
