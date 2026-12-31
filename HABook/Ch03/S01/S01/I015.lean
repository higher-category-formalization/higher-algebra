module
public import HASpec.Ch03.S01.S01.I015

import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import all HigherToposTheory.Chapter4.RelativeColimitCocartesianHomotopy
import HigherToposTheory.Chapter4.RelativeColimitMappingFibers
import HigherToposTheory.Chapter4.RelativeColimits
import HigherToposTheory.Chapter2.FibrationClasses
import HigherToposTheory.Chapter2.UndercategoryFiberHomotopy
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory

open CategoryTheory CartesianMonoidalCategory HigherAlgebra.Quasicategory HigherToposTheory
  Limits MonoidalCategory MorphismProperty Opposite SSet
open scoped Simplicial
universe u

namespace HABook

private theorem isEquivalenceEdge_of_cocartesian {X S : SSet.{u}} [X.Quasicategory] [S.Quasicategory]
    (p : X ⟶ S) [InnerFibration p] (e : (Δ[1] : SSet.{u}) ⟶ X)
    (he : IsCocartesianEdge p e) (hp : IsEquivalenceEdge (e ≫ p)) :
    IsEquivalenceEdge e := by
  let f := Edge.mk' (SSet.yonedaEquiv e)
  have hf : SSet.yonedaEquiv.symm f.edge = e := SSet.yonedaEquiv.symm_apply_apply e
  have hfp : SSet.yonedaEquiv.symm (f.map p).edge = e ≫ p := by
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hf]
  rw [← hf, HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff]
  exact (isIso_homMk_iff_nonempty_invStruct f).2
    (nonempty_invStruct_of_isCocartesianEdge f (hf.symm ▸ he)
      ((isIso_homMk_iff_nonempty_invStruct (f.map p)).1
        ((HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff (f.map p)).1 (hfp.symm ▸ hp))))

private theorem trivialKanFibrations_restrict_equivalenceEdge {X : SSet.{u}} [X.Quasicategory]
    (e : (Δ[1] : SSet.{u}) ⟶ X) (he : IsEquivalenceEdge e) :
    trivialKanFibrations
      (simplicialUndercategoryChange (r := stdSimplex.δ (1 : Fin 2) ≫ e) e
        (stdSimplex.δ (1 : Fin 2)) (𝟙 X) (by simp)) := by
  let p : X ⟶ (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.from X
  let : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 0
  let : InnerFibration p := (quasicategory_iff_of_isTerminal p stdSimplex.isTerminalObj₀).1 ‹X.Quasicategory›
  have hc : IsCocartesianEdge p e := by
    let f := Edge.mk' (SSet.yonedaEquiv e)
    have hf : SSet.yonedaEquiv.symm f.edge = e := SSet.yonedaEquiv.symm_apply_apply e
    rw [← hf]
    let : IsIso (HomotopyCategory.homMk f) :=
      ((HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff f).1 (hf.symm ▸ he))
    exact isCocartesianEdge_of_isIso_homMk p f
  exact trivialKanFibrations_simplicialUndercategoryRestrict_of_isCocartesianEdge_degenerate p e hc
    ⟨stdSimplex.obj₀Equiv.symm 0, stdSimplex.isTerminalObj₀.hom_ext _ _⟩


noncomputable section

private abbrev underRestrict {A B X : SSet.{u}} (a : A ⟶ B) (d : B ⟶ X) :
    simplicialUndercategory d ⟶ simplicialUndercategory (a ≫ d) :=
  simplicialUndercategoryChange d a (𝟙 X) (by simp)

private abbrev underPost {A X Y : SSet.{u}} (d : A ⟶ X) (q : X ⟶ Y) :
    simplicialUndercategory d ⟶ simplicialUndercategory (d ≫ q) :=
  simplicialUndercategoryChange d (𝟙 A) q (by simp)

-- Restrict the codomain of each cone to the same family of vertices.
private abbrev overPullbackMap {X Y Z V : SSet.{u}} {p : X ⟶ Z} {q : Y ⟶ Z}
    (f : X ⟶ Y) (h : f ≫ q = p) (v : V ⟶ Z) : pullback p v ⟶ pullback q v :=
  pullback.map _ _ _ _ f (𝟙 V) (𝟙 Z) (by simp [h]) (by simp)

private theorem isPullback_overPullbackMap {X Y Z V : SSet.{u}} {p : X ⟶ Z} {q : Y ⟶ Z}
    (f : X ⟶ Y) (h : f ≫ q = p) (v : V ⟶ Z) :
    IsPullback (pullback.fst p v) (overPullbackMap f h v) f (pullback.fst q v) := by
  have outer : IsPullback (overPullbackMap f h v ≫ pullback.snd q v)
      (pullback.fst p v) v (f ≫ q) := by
    simpa [overPullbackMap, h] using (IsPullback.of_hasPullback p v).flip
  exact (IsPullback.of_right outer (by simp [overPullbackMap])
    (IsPullback.of_hasPullback q v).flip).flip

private theorem trivialKanFibrations_iff_of_square {X₀ X₁ Y₀ Y₁ : SSet.{u}}
    {f₀ : X₀ ⟶ Y₀} {f₁ : X₁ ⟶ Y₁} {t : X₀ ⟶ X₁} {b : Y₀ ⟶ Y₁}
    (sq : t ≫ f₁ = f₀ ≫ b) (ht : trivialKanFibrations t) (hb : trivialKanFibrations b)
    (hf₀ : IsLeftFibration f₀) (hf₁ : IsLeftFibration f₁) :
    trivialKanFibrations f₀ ↔ trivialKanFibrations f₁ := by
  have criterion {X Y : SSet.{u}} (f : X ⟶ Y) (hf : IsLeftFibration f) :
      trivialKanFibrations f ↔ SSet.categoricalEquivalences f := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms,
      ← SSet.categoricalFibrations_inf_categoricalEquivalences]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hf.isCocartesianFibration.categoricalFibrations_of_arbitrary_base, h⟩⟩
  rw [criterion f₀ hf₀, criterion f₁ hf₁]
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at ht hb
  have ht' := SSet.categoricalEquivalence_of_rlp_monomorphisms ht
  have hb' := SSet.categoricalEquivalence_of_rlp_monomorphisms hb
  exact ⟨fun h ↦ SSet.categoricalEquivalences.of_precomp t f₁ ht'
      (sq ▸ SSet.categoricalEquivalences.comp_mem f₀ b h hb'),
    fun h ↦ SSet.categoricalEquivalences.of_postcomp f₀ b hb'
      (sq ▸ SSet.categoricalEquivalences.comp_mem t f₁ ht' h)⟩

private abbrev restrictedComparison {A B X Y V : SSet.{u}} (i : A ⟶ B) (d : B ⟶ X)
    (q : X ⟶ Y) (v : V ⟶ X) :=
  overPullbackMap (simplicialUndercategoryRelativeComparison i d q)
    (simplicialUndercategoryRelativeComparison_projection i d q) v

private theorem underChange_congr {A B X Y : SSet.{u}} (d : B ⟶ X) (q : X ⟶ Y)
    {r : A ⟶ Y} {a b : A ⟶ B} (w : a = b)
    (ha : a ≫ d ≫ q = r) (hb : b ≫ d ≫ q = r) :
    simplicialUndercategoryChange d a q ha = simplicialUndercategoryChange d b q hb := by
  subst b
  rfl

-- Compare the same restriction problem on the two sides of a square of diagram shapes.
private theorem restrictedComparison_iff_of_square {A B A' B' X Y V : SSet.{u}}
    (i : A ⟶ B) (j : A' ⟶ B') [Mono i] [Mono j]
    (a : A ⟶ A') (b : B ⟶ B') (w : i ≫ b = a ≫ j)
    (d : B' ⟶ X) (q : X ⟶ Y) [InnerFibration q] (v : V ⟶ X)
    (hA : trivialKanFibrations (simplicialUndercategoryRelativeComparison a (j ≫ d) q))
    (hB : trivialKanFibrations (underRestrict b d))
    (hY : trivialKanFibrations (underRestrict b (d ≫ q))) :
    trivialKanFibrations (restrictedComparison j d q v) ↔
      trivialKanFibrations (restrictedComparison i (b ≫ d) q v) := by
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
  have hrel : trivialKanFibrations (pullback.lift left (underPost d₁ q) wL.symm :
      simplicialUndercategory d₁ ⟶ pullback (underPost d₀ q) base) := by
    have e : a ≫ d₁ = d₀ := congrArg (· ≫ d) w.symm
    have prove {g : A ⟶ X} (hg : a ≫ d₁ = g) :
        trivialKanFibrations (pullback.lift
          (simplicialUndercategoryChange d₁ a (𝟙 X) (by simpa using hg))
          (underPost d₁ q)
          (show _ = _ from by
            rw [simplicialUndercategoryChange_comp, simplicialUndercategoryChange_comp]
            simp only [Category.comp_id, Category.id_comp]) :
          simplicialUndercategory d₁ ⟶ pullback (underPost g q)
            (simplicialUndercategoryChange (d₁ ≫ q) a (𝟙 Y) (by
              simpa [Category.assoc] using congrArg (· ≫ q) hg))) := by
      subst g
      have e' : simplicialUndercategoryRelativeComparison a d₁ q = pullback.lift
          (underRestrict a d₁) (underPost d₁ q) (by
            rw [simplicialUndercategoryChange_comp, simplicialUndercategoryChange_comp]
            simp only [Category.comp_id, Category.id_comp]) := by
        apply pullback.hom_ext
        · rw [simplicialUndercategoryRelativeComparison_fst, pullback.lift_fst]
        · rw [simplicialUndercategoryRelativeComparison_snd, pullback.lift_snd]
      rw [← e']
      exact hA
    exact prove e
  have hbot : trivialKanFibrations bot :=
    trivialKanFibrations_pullbackMap_of_relativeComparison_and_right wL wR hrel hY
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
  apply trivialKanFibrations_iff_of_square square
    (trivialKanFibrations.of_isPullback (isPullback_overPullbackMap _ wTop v) hB)
    (trivialKanFibrations.of_isPullback (isPullback_overPullbackMap _ wBot v) hbot)
  · exact (isLeftFibration_iff_leftFibrations _).2
      (LeanFormalizations.Quasicategories.leftFibrations.of_isPullback (isPullback_overPullbackMap _ _ _)
        ((isLeftFibration_iff_leftFibrations _).1
          (isLeftFibration_simplicialUndercategoryRelativeComparison j d q)))
  · exact (isLeftFibration_iff_leftFibrations _).2
      (LeanFormalizations.Quasicategories.leftFibrations.of_isPullback (isPullback_overPullbackMap _ _ _)
        ((isLeftFibration_iff_leftFibrations _).1
          (isLeftFibration_simplicialUndercategoryRelativeComparison i (b ≫ d) q)))

private abbrev leftEndpoint (i : Fin 2) (A : SSet.{u}) : A ⟶ (Δ[1] : SSet.{u}) ⊗ A :=
  lift (stdSimplex.isTerminalObj₀.from A ≫ stdSimplex.δ i) (𝟙 A)

private abbrev coneApexEdge (K : SSet.{u}) : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ simplicialRightCone K :=
  lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _ ≫ simplicialRightConePoint.app K)

private theorem coneApexEdge_eq (K : SSet.{u}) :
    coneApexEdge K =
      lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (simplicialRightConeVertex K)) := by
  have h : simplicialRightConePoint.app K =
      SSet.const (simplicialRightConeVertex K) :=
    (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm.trans (SSet.yonedaEquiv_symm_zero _)
  rw [coneApexEdge, h, SSet.comp_const]

-- Restriction to the initial cone is controlled by the equivalence at its apex.
private theorem trivialKanFibrations_initialCone {K X : SSet.{u}} [X.Quasicategory]
    (H : (Δ[1] : SSet.{u}) ⊗ simplicialRightCone K ⟶ X)
    (he : IsEquivalenceEdge (coneApexEdge K ≫ H)) :
    trivialKanFibrations (underRestrict (leftEndpoint 1 (simplicialRightCone K)) H) := by
  let a : (Δ[0] : SSet.{u}) ⟶ simplicialRightCone K := simplicialRightConePoint.app K
  let i := leftEndpoint 1 (simplicialRightCone K)
  let e := coneApexEdge K
  have w : a ≫ i = stdSimplex.δ (1 : Fin 2) ≫ e := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [i, leftEndpoint, e, coneApexEdge, Category.assoc, lift_fst, Category.comp_id]
      rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext (a ≫ stdSimplex.isTerminalObj₀.from _)
        (𝟙 _), Category.id_comp]
    · simp only [i, leftEndpoint, e, coneApexEdge, Category.assoc, lift_snd, Category.comp_id]
      rw [← Category.assoc,
        stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.isTerminalObj₀.from _)
          (𝟙 _)]
      exact (Category.id_comp _).symm
  let bot : simplicialUndercategory (e ≫ H) ⟶ simplicialUndercategory (a ≫ i ≫ H) :=
    simplicialUndercategoryChange (e ≫ H) (stdSimplex.δ (1 : Fin 2)) (𝟙 X)
      (by simpa [Category.assoc] using congrArg (· ≫ H) w.symm)
  have hbot : trivialKanFibrations bot := by
    have h : stdSimplex.δ (1 : Fin 2) ≫ (e ≫ H) = a ≫ i ≫ H := by
      rw [← Category.assoc, ← w, Category.assoc]
    have aux {f : (Δ[0] : SSet.{u}) ⟶ X} (hf : stdSimplex.δ (1 : Fin 2) ≫ (e ≫ H) = f) :
        trivialKanFibrations
          (simplicialUndercategoryChange (e ≫ H) (stdSimplex.δ (1 : Fin 2)) (𝟙 X)
            (by simpa using hf)) := by
      subst f
      exact trivialKanFibrations_restrict_equivalenceEdge (e ≫ H) he
    exact aux h
  have ha : IsRightAnodyne a :=
    (isRightAnodyne_iff_rightAnodyneExtensions _).2
      (LeanFormalizations.Quasicategories.rightAnodyneExtensions_simplicialJoinInr_point K)
  have hcomp : underRestrict i H ≫ underRestrict a (i ≫ H) = underRestrict e H ≫ bot := by
    dsimp only [underRestrict, bot]
    rw [simplicialUndercategoryChange_comp, simplicialUndercategoryChange_comp]
    exact underChange_congr _ _ w _ _
  let : Mono i := mono_of_mono_fac (lift_snd _ _ : i ≫ snd _ _ = 𝟙 _)
  apply trivialKanFibrations_of_isLeftFibration_of_comp_right
    (isLeftFibration_simplicialUndercategoryRestrict i H)
    (trivialKanFibrations_simplicialUndercategoryRestrict a ha (i ≫ H))
  rw [hcomp]
  exact trivialKanFibrations.comp_mem _ _
    (trivialKanFibrations_simplicialUndercategoryRestrict _ (isRightAnodyne_apexEdge K) H) hbot

private theorem restrictedComparison_iff_of_cocartesianCylinder {K X Y V : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] (q : X ⟶ Y) [InnerFibration q] (v : V ⟶ X)
    (H : (Δ[1] : SSet.{u}) ⊗ simplicialRightCone K ⟶ X)
    (h : ∀ x : (simplicialRightCone K) _⦋0⦌,
      IsCocartesianEdge q (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const x) ≫ H))
    (he : IsEquivalenceEdge ((coneApexEdge K ≫ H) ≫ q)) :
    trivialKanFibrations (restrictedComparison (simplicialRightConeDiagram.app K)
      (leftEndpoint 1 _ ≫ H) q v) ↔
    trivialKanFibrations (restrictedComparison (simplicialRightConeDiagram.app K)
      (leftEndpoint 0 _ ≫ H) q v) := by
  let k : K ⟶ simplicialRightCone K := simplicialRightConeDiagram.app K
  let j : (Δ[1] : SSet.{u}) ⊗ K ⟶ (Δ[1] : SSet.{u}) ⊗ simplicialRightCone K :=
    (Δ[1] : SSet.{u}) ◁ k
  let : Mono k := LeanFormalizations.Quasicategories.mono_rightConeInclusion K
  let : Mono j := mono_whiskerLeft' _ k
  have w (i : Fin 2) : k ≫ leftEndpoint i (simplicialRightCone K) = leftEndpoint i K ≫ j := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, leftEndpoint, lift_fst, j, whiskerLeft_fst]
      rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
        (k ≫ stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.from K)]
    · simp only [Category.assoc, leftEndpoint, lift_snd, j, whiskerLeft_snd,
        Category.comp_id]
      rw [← Category.assoc, lift_snd, Category.id_comp]
  have hBase : trivialKanFibrations
      (simplicialUndercategoryRelativeComparison (leftEndpoint 1 K) (j ≫ H) q) := by
    apply trivialKanFibrations_simplicialUndercategoryRelativeComparison_of_isCocartesian_natTrans
    intro x
    have eq : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const x) ≫ j =
        lift (𝟙 _) (SSet.const (k.app (op ⦋0⦌) x)) := by
      dsimp only [j]
      rw [lift_whiskerLeft, SSet.const_comp]
    rw [← Category.assoc, eq]
    exact h _
  have hep : IsEquivalenceEdge (coneApexEdge K ≫ H) :=
    isEquivalenceEdge_of_cocartesian q _ (by rw [coneApexEdge_eq]; exact h _) he
  have h₀ := restrictedComparison_iff_of_square k j (leftEndpoint 1 K) (leftEndpoint 1 _) (w 1)
    H q v hBase (trivialKanFibrations_initialCone H hep)
    (trivialKanFibrations_initialCone (H ≫ q) he)
  have h₁ := restrictedComparison_iff_of_square k j (leftEndpoint 0 K) (leftEndpoint 0 _) (w 0)
    H q v (trivialKanFibrations_simplicialUndercategoryRelativeComparison_of_rightAnodyne _
      (isRightAnodyne_incl₁ _) _ _)
    (trivialKanFibrations_simplicialUndercategoryRestrict _ (isRightAnodyne_incl₁ _) H)
    (trivialKanFibrations_simplicialUndercategoryRestrict _ (isRightAnodyne_incl₁ _) (H ≫ q))
  exact h₀.symm.trans h₁

end
end HABook
