module

public import HigherAlgebra.GrothendieckAbelian.PresentableTStructure.TStructure
public import HigherToposTheory.Chapter6.SlicePresentability
import HigherAlgebra.GrothendieckAbelian.PresentableTStructure.ColimitClosure
import HigherAlgebra.GrothendieckAbelian.PresentableTStructure.Presentability
import HigherAlgebra.GrothendieckAbelian.PresentableTStructure.RightCompleteness
import HigherAlgebra.Limits.ColimitPreservation
import HigherAlgebra.Limits.UniverseLift
import HigherAlgebra.Pointed.SuspensionAdditive
import HigherAlgebra.Presentable.Kernels
import HigherAlgebra.Presentable.UniverseLift
import HigherAlgebra.Stable.FullSubcategory
import HigherAlgebra.Stable.HeartFunctors
import HigherAlgebra.Stable.TruncationFunctors
import HigherAlgebra.Stable.TruncationPairReflection
import HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams
import HigherToposTheory.Chapter5.UniverseLiftAdjunction

/-!
# Presentability of the connective part

Let `A` be a Grothendieck abelian category. The full subcategory of `D(A)` on the objects without
homology in negative degrees is presentable.

It is the kernel of the reflection of `D(A)` onto the full subcategory of the objects without
homology in nonnegative degrees. That subcategory is closed under small filtered colimits, so the
general results on reflective localizations and kernels apply.
-/

public section

open CategoryTheory CategoryTheory.Limits HigherToposTheory
open HigherAlgebra.DGCategory HigherAlgebra.Stable HigherAlgebra.Presentable
open HigherAlgebra.Limits HigherAlgebra.Pointed HigherAlgebra.UniverseLift
open LeanFormalizations.Quasicategories (IsZero quasicategory_ulift_iff)
open SSet.HomotopyCategory (mk)
open scoped Simplicial ZeroObject

universe w v u

namespace HigherAlgebra.GrothendieckAbelian

variable {A : Type u} [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{w} A]
  {Q : ObjectProperty (ChainComplex A ℤ)}

/-- The connective part of the homological t-structure on `D(A)` is presentable. -/
theorem isPresentableQuasicategory_connective
    (hQ : ∀ X : ChainComplex A ℤ, Q X ↔
      (MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A (.down ℤ)).rlp
        (0 : X ⟶ 0))
    (M : (fullChainComplexDGCategory Q).NerveModel) (hM : IsStable M.toSSet) :
    IsPresentableQuasicategory.{w, max u v}
      (fullSubcategory M.toSSet (homologyVanishing M (· < 0)) : SSet.{max u v}) := by
  have := M.quasicategory
  let P := homologyVanishing M (· < 0)
  let B := homologyVanishing M (· > -1)
  have hT := isTStructure_homologyVanishing.{w} hQ M hM
  have hB : shift (homologyVanishing M (· > 0)) (-1) = B := by
    ext X
    induction X using SSet.HomotopyCategory.rec with | mk x => ?_
    exact (shift_homologyVanishing_iff hQ M hM (-1) x).trans homologyVanishing_mk_iff.symm
  have pair : IsTruncationPair P B := hB ▸ hT.isTruncationPair_left hM
  obtain ⟨L, hL⟩ := pair.isReflectiveSubcategory hM
  let F := (fullSubcategory M.toSSet B : SSet.{max u v})
  let U := SSet.uliftFunctor.{w, max u v}
  let C := U.obj M.toSSet
  let R : ObjectProperty C.HomotopyCategory :=
    fun X ↦ B (mk (SSet.HomotopyCategory.objEquiv X).down)
  have : F.Quasicategory := fullSubcategory_quasicategory _
  have : C.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  have : (U.obj F).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  have : (fullSubcategory C R : SSet.{max u v w}).Quasicategory := fullSubcategory_quasicategory _
  have hU : IsQuasicategoryLeftAdjoint (U.map L) (U.map (fullSubcategory M.toSSet B).ι) :=
    hL.uliftFunctor_map
  -- The lift of `D(A)` is presentable in the next universe, and its colimits are known.
  let i : (SSet.uliftFunctor.{w + 1, max u v}).obj M.toSSet ≅
      (SSet.uliftFunctor.{w + 1, max u v w}).obj C :=
    NatIso.ofComponents (fun _ ↦ (Equiv.ulift.trans
      (Equiv.ulift.symm.trans Equiv.ulift.symm)).toIso) fun _ ↦ rfl
  have : ((SSet.uliftFunctor.{w + 1, max u v}).obj M.toSSet).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  have : ((SSet.uliftFunctor.{w + 1, max u v w}).obj C).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  have hC : IsPresentableQuasicategory.{w} ((SSet.uliftFunctor.{w + 1, max u v w}).obj C) :=
    (isPresentableQuasicategory_iff_of_categoricalEquivalences
      (MorphismProperty.of_isIso SSet.categoricalEquivalences i.hom)).1
        (isPresentableQuasicategory_ulift_of_fibrant.{w, v, u, w + 1} hQ M)
  have hc : PresheafAmbient.AdmitsSmallColimits.{w} C :=
    admitsSmallColimits_of_uliftFunctor.{w, w + 1} hC.2
  obtain ⟨e, he⟩ := nonempty_uliftFullSubcategoryIso.{w, max u v} B R fun _ ↦ Iff.rfl
  have hιR : PreservesSmallKappaFilteredColimits.{max u v w, w, w}
      (U.map (fullSubcategory M.toSSet B).ι) Cardinal.aleph0.{w} := fun {K} _ hK q hq ↦ by
    have hK' : HigherToposTheory.IsFiltered K := by
      change IsKappaFiltered _ Cardinal.aleph0
      rw [← Cardinal.lift_aleph0.{max u v, w}, isKappaFiltered_lift_iff]
      exact hK
    have hKC : HasColimitsOfShape K C := fun d ↦ hc d
    have hs := stableUnderColimitsOfShape_ulift_of_isFiltered hQ (R := R) (fun _ ↦ Iff.rfl) hK'
    rw [← he]
    exact (congrArg IsColimitDiagram (Category.assoc q e.hom _)).mp (hs.isColimitDiagram_comp_ι hKC
      (PreservesColimitsOfShape.of_categoricalEquivalences
        (MorphismProperty.of_isIso SSet.categoricalEquivalences e.hom) q hq))
  obtain ⟨z, hz⟩ := hM.1
  have hzB : B (mk z) := (pair.right_iff hM).2 fun a _ ↦
    ⟨fun _ _ ↦ (isZero_homotopyCategory hz).eq_of_tgt _ _⟩
  have hzF : IsZero F ⟨z, (mem_fullSubcategory_obj_zero _ _).2 hzB⟩ :=
    isZero_of_isZero_fullSubcategory_ι hz
  have key := isPresentableQuasicategory_kernel_of_isQuasicategoryLeftAdjoint.{w, max u v} hC hU
    ((isFullyFaithful_ulift_iff.{max u v, w} _).2 (isFullyFaithful_fullSubcategory_ι B))
      Cardinal.isRegular_aleph0 hιR (z := ULift.up ⟨z, (mem_fullSubcategory_obj_zero _ _).2 hzB⟩)
        ⟨isInitial_ulift_iff.2 hzF.1, isFinal_ulift_iff.2 hzF.2⟩
  obtain ⟨e', -⟩ := nonempty_uliftFullSubcategoryIso.{w, max u v} P
    ((stronglyFinal (U.obj F)).inverseImage (SSet.mapHomotopyCategory (U.map L))) fun x ↦
      (inverseImage_stronglyFinal_mk_iff (U.map L) _).trans
        (isFinal_ulift_iff.trans (pair.left_iff_isFinal_reflection hM hL x).symm)
  have : (fullSubcategory M.toSSet P : SSet.{max u v}).Quasicategory :=
    fullSubcategory_quasicategory _
  have : (U.obj (fullSubcategory M.toSSet P : SSet.{max u v})).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  have : (fullSubcategory C ((stronglyFinal (U.obj F)).inverseImage
    (SSet.mapHomotopyCategory (U.map L))) : SSet.{max u v w}).Quasicategory :=
      fullSubcategory_quasicategory _
  exact isPresentableQuasicategory_of_uliftFunctor.{w, w}
    ((isPresentableQuasicategory_iff_of_categoricalEquivalences
      (MorphismProperty.of_isIso SSet.categoricalEquivalences e'.hom)).2 key)

end HigherAlgebra.GrothendieckAbelian
