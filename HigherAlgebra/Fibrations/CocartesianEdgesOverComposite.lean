module

public import HigherAlgebra.Fibrations.CocartesianEdgesOver
import HigherAlgebra.Quasicategory.ProductProjection

/-!
# CoCartesian edges in base changes of a composite

Let `X ⟶ Y ⟶ S` be maps of simplicial sets and let `B ⟶ Y` be a third map. We compare the base
change of `X ⟶ S` along `B ⟶ S` with the base change of `X ⟶ Y` along `B ⟶ Y`
(`IsCocartesianEdgeOver.of_comp`).

The base change `X ×_Y B` is the base change of `X ×_S B ⟶ Y ×_S B` along the section of
`Y ×_S B ⟶ B` that is given by `B ⟶ Y`. An edge of `X ×_S B` that is coCartesian over `B` and has a
coCartesian image in `Y ×_S B` is coCartesian over `Y ×_S B`, and base change preserves this.
-/

public section

open CategoryTheory Limits SSet
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

/-- Let `f : X ⟶ Y`, `q : Y ⟶ S` and `b : B ⟶ Y` be maps, and let `f` be an inner fibration. Let `e`
and `k` be edges of `X` and `B` with the same image in `Y`. If `e` is coCartesian over `k` for
`f ≫ q` and its image in `Y` is so for `q`, then `e` is coCartesian over `k` for `f`. -/
theorem IsCocartesianEdgeOver.of_comp {X Y S B : SSet.{u}} {f : X ⟶ Y} [InnerFibration f]
    {q : Y ⟶ S} {b : B ⟶ Y} {e : (Δ[1] : SSet.{u}) ⟶ X} {k : (Δ[1] : SSet.{u}) ⟶ B}
    (w : e ≫ f = k ≫ b) (h₁ : IsCocartesianEdgeOver (f ≫ q) (b ≫ q) e k)
    (h₂ : IsCocartesianEdgeOver q (b ≫ q) (e ≫ f) k) : IsCocartesianEdgeOver f b e k := by
  obtain ⟨w₁, h₁⟩ := h₁
  obtain ⟨w₂, h₂⟩ := h₂
  let g : pullback (f ≫ q) (b ≫ q) ⟶ pullback q (b ≫ q) :=
    pullback.lift (pullback.fst _ _ ≫ f) (pullback.snd _ _)
      (by rw [Category.assoc, pullback.condition])
  have hg : g ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
  have hg' : g ≫ pullback.fst _ _ = pullback.fst _ _ ≫ f := pullback.lift_fst _ _ _
  have P : IsPullback (pullback.fst (f ≫ q) (b ≫ q)) g f (pullback.fst q (b ≫ q)) :=
    .of_bot (by rw [hg]; exact .of_hasPullback _ _) hg'.symm (.of_hasPullback _ _)
  have : InnerFibration g := (innerFibration_iff _).2
    (innerFibrations.of_isPullback P (mem_innerFibrations f))
  rw [← hg, isCocartesianEdge_comp_iff_of_image g _ _ (by
    convert h₂ using 1
    apply pullback.hom_ext
    · rw [Category.assoc, hg', pullback.lift_fst_assoc, pullback.lift_fst]
    · rw [Category.assoc, hg, pullback.lift_snd, pullback.lift_snd])] at h₁
  let s : B ⟶ pullback q (b ≫ q) := pullback.lift b (𝟙 _) (Category.id_comp _).symm
  have hs : s ≫ pullback.fst _ _ = b := pullback.lift_fst _ _ _
  let r : pullback f b ⟶ pullback (f ≫ q) (b ≫ q) :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _) (by rw [pullback.condition_assoc])
  have hr : r ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _
  have hr' : r ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
  have Q : IsPullback r (pullback.snd f b) g s :=
    .of_right (by rw [hr, hs]; exact .of_hasPullback _ _) (by
      apply pullback.hom_ext
      · rw [Category.assoc, hg', reassoc_of% hr, Category.assoc, hs, pullback.condition]
      · rw [Category.assoc, hg, hr', Category.assoc, pullback.lift_snd, Category.comp_id]) P
  refine ⟨w, HigherToposTheory.isCocartesianEdge_of_isPullback Q _ ?_⟩
  convert h₁ using 1
  apply pullback.hom_ext
  · rw [Category.assoc, hr, pullback.lift_fst, pullback.lift_fst]
  · rw [Category.assoc, hr', pullback.lift_snd, pullback.lift_snd]

end HigherAlgebra.Quasicategory
