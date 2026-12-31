module

public import HigherAlgebra.Stable.HomotopyObjectFunctors
public import HigherAlgebra.Stable.RightCompletion
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.Quasicategories.OppositeHoms
import HigherAlgebra.Stable.HomotopyObjectDetection
import HigherAlgebra.Stable.HomotopyObjectsOfFiberSequences
import HigherAlgebra.Stable.HomotopyObjectsOfShifts
import HigherAlgebra.Stable.SeparatedTStructure
import HigherAlgebra.Stable.TStructureOpposite
import HigherAlgebra.Stable.TruncationFunctors
import HigherAlgebra.Stable.TruncationSequence
import HigherToposTheory.Chapter6.RelativeHomotopyReflection

/-!
# Homotopy objects and truncations

Let `C` be a stable quasicategory with a t-structure whose heart is equivalent to the nerve of an
abelian category. Suppose that the t-structure is left complete and right complete. Then an object
that lies in degrees `≥ n` for all `n`, or in degrees `≤ n` for all `n`, is zero. So the homotopy
objects detect isomorphisms.

We use this to recognize truncations. Let `f : x ⟶ y` be a map from an object in degrees `≥ m`. Then
`f` is the truncation of `y` to degrees `≥ m` exactly when `f` is an isomorphism on `π n` for all
`n ≥ m`. The truncation of `y` is universal among the maps from objects in degrees `≥ m`, so `f`
factors through it, and the homotopy objects show that the first factor is an isomorphism.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherToposTheory
open HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open HigherToposTheory.PointwiseKanExtension (oppositeObjectProperty oppositeObjectProperty_mk)
open LeanFormalizations.Quasicategories (opEdgeMap)
open SSet (mapHomotopyCategory Edge)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u v w

namespace HigherAlgebra.Stable

section General

variable {C : SSet.{u}}

/-- The opposite of the map given by an edge is the map given by the opposite edge. -/
private theorem opEdgeMap_edge {x y : C _⦋0⦌} (f : Edge x y) :
    opEdgeMap (SSet.yonedaEquiv.symm f.edge) =
      SSet.yonedaEquiv.symm (opEdge f).edge := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  exact (LeanFormalizations.Quasicategories.yonedaEquiv_map_op _).trans
    (congrArg SSet.opObjEquiv.symm (Equiv.apply_symm_apply _ _))

variable [C.Quasicategory] {P Q : ObjectProperty C.HomotopyCategory}

/-- If the t-structure is left complete, then an object in degrees `≥ n` for all `n` is zero. -/
theorem IsLeftComplete.isZero_of_forall_shift (hQ : IsLeftComplete Q) (hC : IsStable C)
    (h : IsTStructure P Q) {x : C _⦋0⦌} (hx : ∀ n, shift P n (mk x)) :
    LeanFormalizations.Quasicategories.IsZero C x := by
  obtain ⟨θ, ⟨η, hη⟩, hθ⟩ := hQ
  exact h.isZero_of_forall_shift hC hθ η (v := HigherAlgebra.Nerve.intVertex)
    (fun k ↦ ⟨_, HigherAlgebra.Nerve.intVertex_level k⟩) hη hx

/-- If the t-structure is right complete, then an object in degrees `≤ n` for all `n` is zero. -/
theorem IsRightComplete.isZero_of_forall_shift (hP : IsRightComplete P) (hC : IsStable C)
    (h : IsTStructure P Q) {x : C _⦋0⦌} (hx : ∀ n, shift Q n (mk x)) :
    LeanFormalizations.Quasicategories.IsZero C x := by
  have : C.op.Quasicategory := quasicategory_op
  refine (isZero_op_iff x).1 (((isRightComplete_iff_isLeftComplete_op hC h.1).1
    hP).isZero_of_forall_shift (isStable_op_iff.2 hC) (h.op hC) fun n ↦ ?_)
  rw [shift_oppositeObjectProperty hC h.2.1, oppositeObjectProperty_mk]
  exact hx _

end General

variable {C : SSet.{max w v}} [C.Quasicategory] {P Q : ObjectProperty C.HomotopyCategory}
  {σ : C ⟶ (ihom ((Δ[1] : SSet.{max w v}) ⊗ Δ[1])).obj C} {A : Type w} [Category.{v} A]
  {π₀ : C ⟶ (fullSubcategory C (P ⊓ Q) : SSet.{max w v})}
  {e : (fullSubcategory C (P ⊓ Q) : SSet.{max w v}) ⟶ nerve A} [HasShift C.HomotopyCategory ℤ]

/-- If the t-structure is left complete and right complete, then a map in the homotopy category is
an isomorphism when it is an isomorphism on all homotopy objects. -/
theorem IsDoubleTruncation.isIso_of_isIso_homotopyObjectFunctor_map (hC : IsStable C)
    (h : IsTStructure P Q) (hQ : IsLeftComplete Q) (hP : IsRightComplete P)
    (hπ : IsDoubleTruncation P Q π₀) (he : SSet.categoricalEquivalences e)
    (hσ : IsSuspensionSection σ)
    (ι : CategoryTheory.shiftFunctor C.HomotopyCategory (1 : ℤ) ≅
      mapHomotopyCategory (suspension σ)) {X Y : C.HomotopyCategory} (f : X ⟶ Y)
    (hf : ∀ n, IsIso ((homotopyObjectFunctor π₀ e n).map f)) : IsIso f := by
  have : (mapHomotopyCategory e).IsEquivalence :=
    SSet.isEquivalence_hoFunctor_map_of_categoricalEquivalences he
  choose π hn i using hπ.exists_isHomotopyObjectFunctor_iso (e := e) hC hσ ι
  refine (h.isIso_iff_isIso_homotopyObjects hC (fun _ ↦ hQ.isZero_of_forall_shift hC h)
    (fun _ ↦ hP.isZero_of_forall_shift hC h) hn f).2 fun n ↦ ?_
  have : IsIso ((mapHomotopyCategory e ⋙ nerveHomotopyCategoryFunctor A).map
    ((mapHomotopyCategory (π n)).map f)) := (NatIso.isIso_map_iff (i n).some f).1 (hf n)
  exact isIso_of_reflects_iso _ (mapHomotopyCategory e ⋙ nerveHomotopyCategoryFunctor A)

variable [Abelian A] [Preadditive C.HomotopyCategory] [HasZeroObject C.HomotopyCategory]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor C.HomotopyCategory n).Additive]
  [Pretriangulated C.HomotopyCategory] [(heartFunctor π₀ e).IsHomological]
  {ι : CategoryTheory.shiftFunctor C.HomotopyCategory (1 : ℤ) ≅ mapHomotopyCategory (suspension σ)}

/-- The truncation of an object to degrees `≥ m` is an isomorphism on `π n` for `n ≥ m`. The
truncation is a localization in the opposite quasicategory. -/
theorem IsDoubleTruncation.isIso_homotopyObjectFunctor_map_of_isLocalizationMorphism_op
    (hC : IsStable C) (h : IsTStructure P Q)
    (hπ : IsDoubleTruncation P Q π₀)
    (hσ : IsSuspensionSection σ) (H : IsSuspensionTriangulation σ ι) {m : ℤ} {x y : C _⦋0⦌}
    {f : Edge x y} (hf : IsLocalizationMorphism
      (oppositeObjectProperty (shift P m))
      (opEdgeMap (SSet.yonedaEquiv.symm f.edge)))
    {n : ℤ} (hn : m ≤ n) : IsIso ((homotopyObjectFunctor π₀ e n).map (homMk f)) := by
  have : C.op.Quasicategory := quasicategory_op
  have hp := h.isTruncationPair hC m
  obtain ⟨b, g, hfg⟩ := hC.exists_hasFiberSequence_right f
  rw [opEdgeMap_edge] at hf
  have hb : shift Q (m - 1) (mk b) := (oppositeObjectProperty_mk _ _).1
    ((hp.opposite hC).left_of_isLocalizationMorphism (isStable_op_iff.2 hC) (hfg.op hC) hf)
  exact HasFiberSequence.isIso_homotopyObjectFunctor_map_left hC hσ H hfg
    (IsDoubleTruncation.isZero_heartFunctor_of_gt hC h hπ hσ ι (by omega) hb)
    (IsDoubleTruncation.isZero_heartFunctor_of_gt hC h hπ hσ ι (by omega) hb)

/-- **Criterion for truncations.** Let the t-structure be left complete and right complete. An arrow
from an object in degrees `≥ m` that is an isomorphism on `π n` for all `n ≥ m` is the truncation of
its target to degrees `≥ m`. -/
theorem IsDoubleTruncation.isLocalizationMorphism_op_of_isIso (hC : IsStable C)
    (h : IsTStructure P Q) (hQ : IsLeftComplete Q) (hP : IsRightComplete P)
    (hπ : IsDoubleTruncation P Q π₀) (he : SSet.categoricalEquivalences e)
    (hσ : IsSuspensionSection σ) (H : IsSuspensionTriangulation σ ι) {m : ℤ} {x y : C _⦋0⦌}
    {f : Edge x y} (hx : shift P m (mk x))
    (hf : ∀ n, m ≤ n → IsIso ((homotopyObjectFunctor π₀ e n).map (homMk f))) :
    IsLocalizationMorphism (oppositeObjectProperty (shift P m))
      (opEdgeMap (SSet.yonedaEquiv.symm f.edge)) := by
  have : C.op.Quasicategory := quasicategory_op
  have hp := h.isTruncationPair hC m
  obtain ⟨a, b, i, g, hfg, ha, hb⟩ := hp.exists_hasFiberSequence y
  have hi := (hp.opposite hC).isLocalizationMorphism (isStable_op_iff.2 hC) (hfg.op hC)
    ((oppositeObjectProperty_mk _ _).2 hb) ((oppositeObjectProperty_mk _ _).2 ha)
  obtain ⟨k, hk : k ≫ homMk i = homMk f⟩ := (hp.bijective_comp_homMk hC hfg ha hb hx).2 (homMk f)
  have : IsIso k := by
    refine IsDoubleTruncation.isIso_of_isIso_homotopyObjectFunctor_map hC h hQ hP hπ he hσ ι k
      fun n ↦ ?_
    obtain hn | hn := lt_or_ge n m
    · exact ⟨0, (hπ.isZero_heartFunctor hC h hσ ι hn hx).eq_of_src _ _,
        (hπ.isZero_heartFunctor hC h hσ ι hn ha).eq_of_src _ _⟩
    · have := IsDoubleTruncation.isIso_homotopyObjectFunctor_map_of_isLocalizationMorphism_op hC h
        hπ hσ H ((opEdgeMap_edge i).symm ▸ hi) hn (e := e)
      have := hf n hn
      rw [← hk, Functor.map_comp] at this
      exact IsIso.of_isIso_comp_right _ ((homotopyObjectFunctor π₀ e n).map (homMk i))
  rw [opEdgeMap_edge]
  refine RelativeHomotopyBoundary.isLocalizationMorphism_of_bijective_precompose _ _ hi _
    ((oppositeObjectProperty_mk _ _).2 hx) fun z hz ↦ ?_
  obtain ⟨z, rfl⟩ := SSet.opObjEquiv.symm.surjective z
  refine (bijective_opEdge_comp_iff f).2 ?_
  have h₁ := (hp.bijective_comp_homMk hC hfg ha hb ((oppositeObjectProperty_mk _ _).1 hz)).comp
    ((asIso k).homToEquiv (Z := mk z)).bijective
  refine (congrArg Function.Bijective (funext fun φ ↦ ?_)).mp h₁
  exact (Category.assoc _ _ _).trans (congrArg (φ ≫ ·) hk)

end HigherAlgebra.Stable
