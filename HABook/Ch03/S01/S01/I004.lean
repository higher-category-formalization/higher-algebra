module

public import HASpec.Ch03.S01.S01.I004
import all HABook.Ch03.S01.S01.I015
import all HigherToposTheory.Chapter4.RelativeColimitInvariance
import HigherToposTheory.Chapter4.RelativeColimitMappingFibers
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter2.UndercategoryFiberHomotopy
import HigherToposTheory.Chapter4.CofinalUndercategories

open CategoryTheory HigherAlgebra HigherToposTheory Limits SSet
open scoped Simplicial
universe u

namespace HABook
noncomputable section

-- The comparison of relative undercategories commutes strictly with restriction,
-- also after fixing the family of allowed targets.
private theorem cofinalComparisonSquare {A B A' B' X Y V : SSet.{u}}
    (i : A ⟶ B) (j : A' ⟶ B') (a : A ⟶ A') (b : B ⟶ B') (w : i ≫ b = a ≫ j)
    (d : B' ⟶ X) (q : X ⟶ Y) (v : V ⟶ X) :
    ∃ (bot : relativeSimplicialUndercategory j d q ⟶ relativeSimplicialUndercategory i (b ≫ d) q)
      (hb : bot ≫ relativeSimplicialUndercategoryProjection i (b ≫ d) q =
        relativeSimplicialUndercategoryProjection j d q),
      bot ≫ pullback.fst _ _ = pullback.fst _ _ ≫
        simplicialUndercategoryChange (j ≫ d) a (𝟙 X)
          (by rw [Category.comp_id, ← Category.assoc, ← w, Category.assoc]) ∧
      bot ≫ pullback.snd _ _ = pullback.snd _ _ ≫ underRestrict b (d ≫ q) ∧
      overPullbackMap (underRestrict b d) (p := simplicialUndercategoryProjection d)
        (q := simplicialUndercategoryProjection (b ≫ d))
        (by rw [simplicialUndercategoryChange_projection, Category.comp_id]) v ≫
          restrictedComparison i (b ≫ d) q v =
        restrictedComparison j d q v ≫ overPullbackMap bot hb v := by
  let d₀ := i ≫ b ≫ d
  let d₁ := j ≫ d
  let left : simplicialUndercategory d₁ ⟶ simplicialUndercategory d₀ :=
    simplicialUndercategoryChange d₁ a (𝟙 X) (by simpa [d₀, d₁, Category.assoc] using
      (congrArg (· ≫ d) w.symm))
  let base : simplicialUndercategory (d₁ ≫ q) ⟶ simplicialUndercategory (d₀ ≫ q) :=
    simplicialUndercategoryChange (d₁ ≫ q) a (𝟙 Y) (by
      simpa [d₀, d₁, Category.assoc] using congrArg (· ≫ d ≫ q) w.symm)
  have wL : underPost d₁ q ≫ base = left ≫ underPost d₀ q := by
    dsimp only [left, base]
    rw [simplicialUndercategoryChange_comp, simplicialUndercategoryChange_comp]
    simp only [Category.comp_id, Category.id_comp]
  have wR : underRestrict j (d ≫ q) ≫ base =
      underRestrict b (d ≫ q) ≫ underRestrict i ((b ≫ d) ≫ q) := by
    dsimp only [base, underRestrict]
    erw [simplicialUndercategoryChange_comp, simplicialUndercategoryChange_comp]
    exact underChange_congr _ _ w.symm _ _
  let bot : relativeSimplicialUndercategory j d q ⟶
      relativeSimplicialUndercategory i (b ≫ d) q :=
    pullback.map _ _ _ _ left (underRestrict b (d ≫ q)) base wL wR
  have wBot : bot ≫ relativeSimplicialUndercategoryProjection i (b ≫ d) q =
      relativeSimplicialUndercategoryProjection j d q := by
    simp only [bot, pullback.map, relativeSimplicialUndercategoryProjection, pullback.lift_fst_assoc, left]
    rw [Category.assoc, simplicialUndercategoryChange_projection, Category.comp_id]
  have wTop : underRestrict b d ≫ simplicialUndercategoryProjection (b ≫ d) =
      simplicialUndercategoryProjection d := by
    rw [simplicialUndercategoryChange_projection, Category.comp_id]
  have wNat : underRestrict b d ≫ simplicialUndercategoryRelativeComparison i (b ≫ d) q =
      simplicialUndercategoryRelativeComparison j d q ≫ bot := by
    apply pullback.hom_ext
    · simp only [Category.assoc, simplicialUndercategoryRelativeComparison_fst, bot, pullback.map,
        pullback.lift_fst, simplicialUndercategoryRelativeComparison_fst_assoc, left, underRestrict]
      rw [simplicialUndercategoryChange_comp, simplicialUndercategoryChange_comp]
      exact underChange_congr _ _ w _ _
    · simp only [Category.assoc, simplicialUndercategoryRelativeComparison_snd, bot, pullback.map,
        pullback.lift_snd, simplicialUndercategoryRelativeComparison_snd_assoc]
      rw [simplicialUndercategoryChange_comp, simplicialUndercategoryChange_comp]
      simp only [Category.comp_id, Category.id_comp]
  have square : overPullbackMap (underRestrict b d) wTop v ≫ restrictedComparison i (b ≫ d) q v =
      restrictedComparison j d q v ≫ overPullbackMap bot wBot v := by
    apply pullback.hom_ext

    · simp only [overPullbackMap, pullback.map, restrictedComparison, Category.assoc, pullback.lift_fst,
        pullback.lift_fst_assoc, wNat]
    · simp [overPullbackMap, restrictedComparison]
  exact ⟨bot, wBot, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _, square⟩

end
end HABook
