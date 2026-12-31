module

public import HigherAlgebra.FilteredObjects.SkeletalStages
public import HigherAlgebra.Stable.StableQuasicategory
import HigherAlgebra.FilteredObjects.SkeletalLimitStep
import HigherAlgebra.Nerve.Cones
import HigherAlgebra.Quasicategory.SequentialRestriction
import HigherToposTheory.Chapter1.ReedyStage.Filtration

/-!
# Skeletal functors and filtered objects

Let `C` be a stable quasicategory. A skeletal functor on the pairs `(n, [m])` with `-1 ≤ m ≤ n` is
determined by its values on the pairs `(n, [-1])`, which form a filtered object of `C`. More
precisely, restriction to these pairs is a trivial Kan fibration from the skeletal functors to all
functors from `ℕ` to `C` (`trivialKanFibrations_restrict_row`).

The category of the pairs is the union of the stages, the stage `0` consists of the pairs
`(n, [-1])`, and every functor on it is skeletal. So the theorem follows from the statements for the
steps between the stages.
-/

public section

open CategoryTheory Limits MonoidalClosed Opposite HigherToposTheory SSet
open HigherAlgebra.Nerve HigherAlgebra.Quasicategory HigherAlgebra.SimplexCategory
open HigherAlgebra.Stable
open HigherToposTheory.FiniteLimitColimit (restrictFunctors_ι_assoc)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.FilteredObjects

/-! ### The union of the stages -/

private theorem stage_mono {k l : ℕ} (h : k ≤ l) : stage k ≤ stage l := fun _ ha ↦
  ⟨ha.1, fun h₀ ↦ (ha.2 h₀).trans_le h⟩

private abbrev stages : ℕ ⥤ SSet.{u} where
  obj k := smallNerve.{u} (stage k).FullSubcategory
  map h := pairsInclusion (stage_mono (leOfHom h))
  map_id _ := rfl
  map_comp _ _ := rfl

private abbrev stagesCocone : Cocone stages.{u} where
  pt := smallNerve.{u} skeletalPairs.FullSubcategory
  ι := { app k := pairsInclusion (stage_le_skeletalPairs k), naturality _ _ _ := rfl }

private noncomputable def isColimitStagesCocone : IsColimit stagesCocone.{u} := by
  refine isColimitOfMono (fun k ↦ ?_) fun ⟨⟨m⟩⟩ x ↦ ?_
  · have := (isFullInclusion_ιOfLE.{u} (stage_le_skeletalPairs k)).faithful
    exact ReedyStage.mono_nerveMap_of_obj_injective _
      (isFullInclusion_ιOfLE (stage_le_skeletalPairs k)).injective
  · change ComposableArrows (AsSmall.{u} skeletalPairs.FullSubcategory) m at x
    let a i := ULift.down (x.obj i)
    refine ⟨(a (Fin.last m)).obj.1 + 1, show ComposableArrows (AsSmall.{u} _) m from
      { obj i := ⟨⟨(a i).obj, (a i).property, fun _ ↦ Nat.lt_succ_of_le
          (leOfHom (ULift.down (x.map (homOfLE (Fin.le_last i)))).hom.1)⟩⟩
        map f := ⟨ObjectProperty.homMk (ULift.down (x.map f)).hom⟩
        map_id i := ULift.ext (pairs_hom_ext
          (congrArg (fun f ↦ (ULift.down f).hom.2) (x.map_id i)))
        map_comp f g := ULift.ext (pairs_hom_ext
          (congrArg (fun f ↦ (ULift.down f).hom.2) (x.map_comp f g))) }, rfl⟩

variable {C : SSet.{u}} [C.Quasicategory]

private theorem isSkeletal_iff_forall_stage
    (F : smallNerve.{u} skeletalPairs.FullSubcategory ⟶ C) :
    IsSkeletal F ↔ ∀ k, IsSkeletal (pairsInclusion (stage_le_skeletalPairs k) ≫ F) := by
  refine ⟨fun h _ ↦ h.restrict _, fun h ↦ ⟨fun n a hn hn' h₀ ↦ ?_, fun n _ ↦
    (h (n + 1)).isPointwiseLeftKan n (hasSlice_stage_succ n)⟩⟩
  exact (isIso_smallHom_smallNerveMap_comp_iff _ F (succArrow _ _)).1 ((h (n + 2)).isIso_succ n a
    ⟨hn, fun _ ↦ Nat.lt_add_of_pos_right two_pos⟩ ⟨hn', fun _ ↦ (n + 1).lt_succ_self⟩ h₀)

private theorem trivialKanFibrations_restrictSkeletal_stage (hC : IsStable C) (k : ℕ) :
    trivialKanFibrations (restrictSkeletal C (stage_mono k.le_succ)) := by
  have h := trivialKanFibrations.comp_mem _ _
    (trivialKanFibrations_restrictSkeletal_stage_succ hC k)
    (trivialKanFibrations_restrictSkeletal_halfStage k)
  rw [restrictFunctors_comp _ _ _ _ fun _ h ↦ h.restrict (stage_mono k.le_succ)] at h
  exact h

private theorem trivialKanFibrations_restrictSkeletal_zero (hC : IsStable C) :
    trivialKanFibrations (restrictSkeletal C (stage_le_skeletalPairs 0)) :=
  trivialKanFibrations_restrictFunctors_of_isColimit isColimitStagesCocone
    (R' := fun _ ↦ IsSkeletal) isSkeletal_iff_forall_stage (fun _ _ h ↦ h.restrict _)
    (trivialKanFibrations_restrictSkeletal_stage hC)

/-! ### The stage zero -/

/-- The functor that sends `n` to `(n, [-1])`. -/
@[expose] def row : ℕ ⥤ skeletalPairs.FullSubcategory :=
  skeletalPairs.lift
    (Functor.prod' (𝟭 ℕ) ((Functor.const ℕ).obj (op (WithInitial.star : AugmentedSimplexCategory))))
    fun n ↦ by change (-1 : ℤ) ≤ n; lia

private def rowZero : ℕ ⥤ (stage 0).FullSubcategory :=
  (stage 0).lift (row ⋙ skeletalPairs.ι) fun n ↦
    ⟨(row.obj n).property, fun h ↦ absurd (show (0 : ℤ) ≤ -1 from h) (by lia)⟩

private theorem eq_star (x : (stage 0).FullSubcategory) : x.obj.2 = op WithInitial.star :=
  congrArg op (eq_star_of_degree_neg fun h ↦ absurd (x.property.2 h) (Nat.not_lt_zero _))

private theorem isIso_rowZero : IsIso (smallNerveMap.{u} rowZero) := by
  have : rowZero.Full := ⟨fun f ↦ ⟨f.hom.1, pairs_hom_ext (Quiver.Hom.unop_inj
    (Limits.IsInitial.hom_ext WithInitial.starInitial _ _))⟩⟩
  have : rowZero.Faithful := ⟨fun _ ↦ Subsingleton.elim _ _⟩
  have hinj : Function.Injective rowZero.obj := fun a b h ↦ congrArg (fun x ↦ x.obj.1) h
  have hsurj (d : (stage 0).FullSubcategory) : ∃ n, rowZero.obj n = d := by
    obtain ⟨⟨n, a⟩, h⟩ := d
    obtain rfl : a = _ := eq_star ⟨(n, a), h⟩
    exact ⟨n, rfl⟩
  have h := isFullInclusion_smallFunctor.{u} (P := ⊤) hinj fun d ↦
    ⟨fun _ ↦ hsurj d, fun _ ↦ trivial⟩
  have := h.full
  have := h.faithful
  exact isIso_nerveMap _ ⟨h.injective, fun d ↦ (h.property_iff d).1 trivial⟩

private theorem isSkeletal_stage_zero (F : smallNerve.{u} (stage 0).FullSubcategory ⟶ C) :
    IsSkeletal F :=
  ⟨fun _ _ h _ h₀ ↦ absurd (h.2 h₀) (Nat.not_lt_zero _), fun n h ↦
    absurd ((h (WithInitial.of ⦋n⦌) (le_refl (n : ℤ))).2 (Int.natCast_nonneg n))
      (Nat.not_lt_zero _)⟩

/-- Let `C` be a stable quasicategory. Restriction to the pairs `(n, [-1])` is a trivial Kan
fibration from the skeletal functors to the functors from `ℕ` to `C`. -/
theorem trivialKanFibrations_restrict_row (hC : IsStable C) :
    trivialKanFibrations ((skeletalFunctors skeletalPairs C).ι ≫
      (pre (smallNerveMap.{u} row)).app C) := by
  have := isIso_functorSubcategory_ι (C := C) isSkeletal_stage_zero
  have := isIso_rowZero.{u}
  have : IsIso ((pre (smallNerveMap.{u} rowZero)).app C) :=
    ⟨(pre (inv (smallNerveMap.{u} rowZero))).app C, by
      rw [← NatTrans.comp_app, ← pre_map, IsIso.inv_hom_id, pre_id, NatTrans.id_app], by
      rw [← NatTrans.comp_app, ← pre_map, IsIso.hom_inv_id, pre_id, NatTrans.id_app]⟩
  have h := trivialKanFibrations.comp_mem _ _ (trivialKanFibrations_restrictSkeletal_zero hC)
    (trivialKanFibrations.of_isIso
      ((skeletalFunctors (stage 0) C).ι ≫ (pre (smallNerveMap.{u} rowZero)).app C))
  rw [restrictFunctors_ι_assoc, ← NatTrans.comp_app, ← pre_map] at h
  exact h

end HigherAlgebra.FilteredObjects
