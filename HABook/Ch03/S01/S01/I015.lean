module
public import HASpec.Ch03.S01.S01.I015
import LeanFormalizations.Quasicategories.CoherentIsomorphismExtensions
import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms
import all HigherToposTheory.Chapter2.HomotopySubcategories
import HigherToposTheory.Chapter2.NerveInnerFibrations
import HigherToposTheory.Chapter2.CocartesianEdges
import all HigherAlgebra.FactorizationSystems.Nerve
import HigherAlgebra.Quasicategory.NerveCommaObject
import HigherAlgebra.FinitePointed.Active

import all HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.CocartesianEdgeLifts
import HigherAlgebra.Operad.BaseChange
import HigherAlgebra.Operad.OperadMap
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherAlgebra.Quasicategory.EquivalenceEdges
import all HigherToposTheory.Chapter4.RelativeColimitCocartesianHomotopy
import HigherToposTheory.Chapter4.RelativeColimitMappingFibers
import HigherToposTheory.Chapter4.RelativeColimits
import HigherToposTheory.Chapter2.FibrationClasses
import HigherToposTheory.Chapter2.UndercategoryFiberHomotopy
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory

open CategoryTheory CartesianMonoidalCategory HigherAlgebra HigherAlgebra.Quasicategory HigherToposTheory
  Limits MonoidalCategory MorphismProperty Opposite SSet
open HigherAlgebra.Quasicategory (nerveEdge_comp_nerveMap)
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

private def activeArity : MorphismProperty FinitePointed.{u} :=
  fun _ _ f ↦ f.toFun ⁻¹' {none} = {none}

private instance activeArity_multiplicative : activeArity.{u}.IsMultiplicative where
  id_mem _ := rfl
  comp_mem f g hf hg := FinitePointed.active_comp _ _ _ f g hf hg

private abbrev activeNerve : SSet.{u} :=
  nerve (WideSubcategory activeArity.{u})

private abbrev activeNerveIncl : activeNerve.{u} ⟶ FinitePointed.nerve.{u} :=
  nerveMap (wideSubcategoryInclusion activeArity.{u})

private abbrev activeNerveRange : FinitePointed.nerve.{u}.Subcomplex :=
  SSet.Subcomplex.range activeNerveIncl.{u}

private theorem mem_activeNerveRange_iff {n : SimplexCategoryᵒᵖ}
    (s : FinitePointed.nerve.{u}.obj n) :
    s ∈ activeNerveRange.obj n ↔
      ∀ α : ⦋1⦌ ⟶ n.unop, ∃ (M N : FinitePointed.{u}) (f : M ⟶ N),
        SSet.yonedaEquiv.symm (FinitePointed.nerve.map α.op s) = nerveEdge f ∧ activeArity f := by
  constructor
  · rintro ⟨v, rfl⟩ α
    obtain ⟨M, N, f, hf⟩ := ComposableArrows.mk₁_surjective (activeNerve.{u}.map α.op v)
    refine ⟨M.obj, N.obj, (wideSubcategoryInclusion activeArity).map f, ?_, f.property⟩
    rw [← NatTrans.naturality_apply, hf]
    exact (SSet.yonedaEquiv_symm_comp _ _).symm.trans
      (nerveEdge_comp_nerveMap (wideSubcategoryInclusion activeArity) f)
  · intro h
    have hall {a b : Fin (n.unop.len + 1)} (f : a ⟶ b) : activeArity (s.map f) := by
      have hα := h (edgeOfOrdinalArrow f)
      rw [nerve_map_edgeOfOrdinalArrow s f] at hα
      exact (HigherAlgebra.FactorizationSystems.exists_nerveEdge_iff (W := activeArity)).1 hα
    let v : activeNerve.{u}.obj n :=
      { obj a := ⟨s.obj a⟩
        map f := ⟨s.map f, hall f⟩
        map_id a := WideSubcategory.hom_ext activeArity (s.map_id a)
        map_comp f g := WideSubcategory.hom_ext activeArity (s.map_comp f g) }
    refine ⟨v, ?_⟩
    change v ⋙ wideSubcategoryInclusion activeArity = s
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun a b f ↦ ?_
    simp [v]
    exact (Category.id_comp _).symm

private abbrev activeSub {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) :
    X.Subcomplex :=
  activeNerveRange.preimage p

private theorem mem_activeSub_iff {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
    {n : SimplexCategoryᵒᵖ} (s : X.obj n) :
    s ∈ (activeSub p).obj n ↔
      ∀ α : ⦋1⦌ ⟶ n.unop, ∃ (M N : FinitePointed.{u}) (f : M ⟶ N),
        SSet.yonedaEquiv.symm (X.map α.op s) ≫ p = nerveEdge f ∧ activeArity f := by
  change _ ∈ activeNerveRange.obj n ↔ _
  rw [mem_activeNerveRange_iff]
  apply forall_congr'
  intro α
  rw [SSet.yonedaEquiv_symm_comp, NatTrans.naturality_apply]

private theorem isPullback_activeSub {X Y : SSet.{u}}
    (p : Y ⟶ FinitePointed.nerve.{u}) (q : X ⟶ Y)
    (g : (activeSub (q ≫ p) : SSet.{u}) ⟶ (activeSub p : SSet.{u}))
    (w : g ≫ (activeSub p).ι = (activeSub (q ≫ p)).ι ≫ q) :
    IsPullback (activeSub (q ≫ p)).ι g q (activeSub p).ι := by
  let R := activeSub p
  change IsPullback (R.preimage q).ι g q R.ι
  have hg : g = R.fromPreimage q := (cancel_mono R.ι).1
    (w.trans (R.fromPreimage_ι q).symm)
  rw [hg]
  exact (R.isPullback_fromPreimage q).flip

private theorem innerFibration_activeSub {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) :
    InnerFibration (activeSub p).ι := by
  let F := wideSubcategoryInclusion activeArity.{u}
  let : Mono activeNerveIncl.{u} :=
    LeanFormalizations.Quasicategories.nerveMap_mono_of_injective F fun a b h ↦ by
      cases a
      cases b
      cases h
      rfl
  let e := asIso (SSet.Subcomplex.toRange activeNerveIncl.{u})
  have hR : SSet.innerFibrations activeNerveRange.{u}.ι :=
    (SSet.innerFibrations.arrow_mk_iso_iff
      (Arrow.isoMk e (Iso.refl _) (by
        change SSet.Subcomplex.toRange activeNerveIncl.{u} ≫ activeNerveRange.ι =
          activeNerveIncl ≫ 𝟙 _
        rw [Category.comp_id, SSet.Subcomplex.toRange_ι]) :
        Arrow.mk activeNerveIncl.{u} ≅ Arrow.mk activeNerveRange.ι)).1
      ((SSet.innerFibration_iff _).1 (innerFibration_nerveMap F))
  exact (SSet.innerFibration_iff _).2
    (SSet.innerFibrations.of_isPullback (activeNerveRange.isPullback_fromPreimage p) hR)

private theorem isEquivalenceEdge_activeSub {Y : SSet.{u}} [Y.Quasicategory]
    (p : Y ⟶ FinitePointed.nerve.{u}) (e : (Δ[1] : SSet.{u}) ⟶ (activeSub p : SSet.{u}))
    (he : IsEquivalenceEdge (e ≫ (activeSub p).ι)) : IsEquivalenceEdge e := by
  let : InnerFibration (activeSub p).ι := innerFibration_activeSub p
  let : (activeSub p : SSet.{u}).Quasicategory := quasicategory_of_innerFibration (activeSub p).ι
  obtain ⟨g, hg⟩ := (LeanFormalizations.Quasicategories.nonempty_invStruct_iff_exists_coherentIso_extension
    (e ≫ (activeSub p).ι)).1 ((isIso_homMk_iff_nonempty_invStruct _).1 he)
  let g' : coherentIso.{u} ⟶ (activeSub p : SSet.{u}) :=
    SSet.Subcomplex.lift g (by
      rintro n s ⟨t, rfl⟩
      apply (mem_activeSub_iff p _).2
      intro α
      rw [← NatTrans.naturality_apply, ← SSet.yonedaEquiv_symm_comp, Category.assoc]
      let z := SSet.yonedaEquiv.symm (coherentIso.{u}.map α.op t)
      have hz : IsEquivalenceEdge z := by
        obtain ⟨M, N, f, hf⟩ := HigherToposTheory.NerveSimplices.edge_exists z
        rw [← hf]
        have hsv : SSet.yonedaEquiv (HigherToposTheory.NerveSimplices.edge f) =
            ComposableArrows.mk₁ f := Equiv.apply_symm_apply _ _
        rw [IsEquivalenceEdge, hsv]
        refine isIso_homMk_of_edge_eq (nerve.edgeMk f) _ (nerve.edgeMk_edge f) ?_
        exact (isIso_homMk_nerve_iff (nerve.edgeMk f)).2 (by
          rw [nerve.homEquiv_edgeMk]
          exact ⟨(Codiscrete.iso M N).inv, Subsingleton.elim _ _, Subsingleton.elim _ _⟩)
      obtain ⟨M, N, f, hf⟩ := HigherToposTheory.NerveSimplices.edge_exists (z ≫ g ≫ p)
      change nerveEdge f = z ≫ g ≫ p at hf
      have hi : IsIso f := HigherAlgebra.FactorizationSystems.isIso_of_isEquivalenceEdge
        (hf ▸ UniversalToposSheafMorphisms.IsEquivalenceEdge.comp_functor hz (g ≫ p))
      exact ⟨M, N, f, hf.symm, FinitePointed.active_iso _ _ (asIso f)⟩)
  apply (isIso_homMk_iff_nonempty_invStruct _).2
  apply (LeanFormalizations.Quasicategories.nonempty_invStruct_iff_exists_coherentIso_extension e).2
  refine ⟨g', (cancel_mono (activeSub p).ι).1 ?_⟩
  rw [Category.assoc]
  exact hg

private abbrev underTargets {A X V : SSet.{u}} (v : V ⟶ X) (d : A ⟶ X) :=
  pullback v (simplicialUndercategoryProjection d)

private abbrev restrictTargets {A B X V : SSet.{u}} (v : V ⟶ X) (i : A ⟶ B) (d : B ⟶ X) :
    underTargets v d ⟶ underTargets v (i ≫ d) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ underRestrict i d)
    (by rw [Category.assoc, simplicialUndercategoryChange_projection, Category.comp_id,
      pullback.condition])

private abbrev postTargetsAlong {B X Y V W : SSet.{u}}
    {v : V ⟶ X} {w : W ⟶ Y} {q : X ⟶ Y} (m : V ⟶ W) (hm : m ≫ w = v ≫ q) (d : B ⟶ X)
    (e : B ⟶ Y) (he : d ≫ q = e) :
    underTargets v d ⟶ underTargets w e :=
  pullback.lift (pullback.fst _ _ ≫ m)
    (pullback.snd _ _ ≫ simplicialUndercategoryChange d (𝟙 B) q (by simpa using he))
    (by rw [Category.assoc, Category.assoc, hm, simplicialUndercategoryChange_projection,
      ← Category.assoc, pullback.condition, Category.assoc])

private abbrev postTargets {B X Y V W : SSet.{u}}
    {v : V ⟶ X} {w : W ⟶ Y} {q : X ⟶ Y} (m : V ⟶ W) (hm : m ≫ w = v ≫ q) (d : B ⟶ X) :=
  postTargetsAlong m hm d (d ≫ q) rfl

private theorem targets_square {A B X Y V W : SSet.{u}}
    {v : V ⟶ X} {w : W ⟶ Y} {q : X ⟶ Y} (m : V ⟶ W) (hm : m ≫ w = v ≫ q)
    (i : A ⟶ B) (d : B ⟶ X) :
    restrictTargets v i d ≫ postTargetsAlong m hm (i ≫ d) (i ≫ d ≫ q) (Category.assoc _ _ _) =
      postTargets m hm d ≫ restrictTargets w i (d ≫ q) := by
  apply pullback.hom_ext
  · simp [restrictTargets, postTargets, postTargetsAlong, Category.assoc]
  · simp only [Category.assoc, restrictTargets, postTargets, postTargetsAlong, pullback.lift_snd,
      pullback.lift_snd_assoc, underRestrict, simplicialUndercategoryChange_comp,
      Category.id_comp, Category.comp_id]

private theorem trivialKanFibrations_targets_iff {A B X Y V W : SSet.{u}}
    {v : V ⟶ X} {w : W ⟶ Y} {q : X ⟶ Y} (m : V ⟶ W) (hm : m ≫ w = v ≫ q)
    (i : A ⟶ B) (d : B ⟶ X) :
    trivialKanFibrations (pullback.lift (restrictTargets v i d) (postTargets m hm d)
      (targets_square m hm i d)) ↔ trivialKanFibrations (restrictedComparison i d q v) := by
  let f := postTargetsAlong m hm (i ≫ d) (i ≫ d ≫ q) (Category.assoc _ _ _)
  let g := restrictTargets w i (d ≫ q)
  let R := relativeSimplicialUndercategory i d q
  let P := pullback f g
  let π := relativeSimplicialUndercategoryProjection i d q
  let ψ : underTargets v d ⟶ P :=
    pullback.lift (restrictTargets v i d) (postTargets m hm d) (targets_square m hm i d)
  let a : P ⟶ V := pullback.fst f g ≫ pullback.fst _ _
  have aO : a ≫ m = pullback.snd f g ≫ pullback.fst _ _ := by
    have eq := congrArg (· ≫ pullback.fst w (simplicialUndercategoryProjection (i ≫ d ≫ q)))
      (pullback.condition (f := f) (g := g))
    simpa [a, f, g, postTargets, postTargetsAlong, restrictTargets, Category.assoc] using eq
  let b : P ⟶ R := pullback.lift (pullback.fst f g ≫ pullback.snd _ _)
    (pullback.snd f g ≫ pullback.snd _ _) (by
      have eq := congrArg (· ≫ pullback.snd w (simplicialUndercategoryProjection (i ≫ d ≫ q)))
        (pullback.condition (f := f) (g := g))
      simpa only [f, g, postTargets, postTargetsAlong, restrictTargets, Category.assoc, pullback.lift_snd,
        pullback.lift_snd_assoc] using eq)
  have hb : b ≫ π = a ≫ v := by
    dsimp only [b, π, relativeSimplicialUndercategoryProjection, a]
    simp only [Category.assoc, pullback.lift_fst_assoc]
    rw [← pullback.condition]
  have square : IsPullback b a π v := by
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux' (PullbackCone.mk _ _ hb) fun s ↦ ?_)
    have hx : s.snd ≫ v = (s.fst ≫ pullback.fst _ _) ≫ simplicialUndercategoryProjection (i ≫ d) :=
      s.condition.symm
    let u : s.pt ⟶ underTargets v (i ≫ d) :=
      pullback.lift s.snd (s.fst ≫ pullback.fst _ _) hx
    have hy : (s.snd ≫ m) ≫ w = (s.fst ≫ pullback.snd _ _) ≫
        simplicialUndercategoryProjection (d ≫ q) := by
      have eq := congrArg (· ≫ simplicialUndercategoryProjection (i ≫ d ≫ q))
        (pullback.condition (f := simplicialUndercategoryChange (r := i ≫ d ≫ q)
          (i ≫ d) (𝟙 A) q (by simp))
          (g := underRestrict i (d ≫ q)))
      simp only [Category.assoc, underRestrict, simplicialUndercategoryChange_projection,
        Category.comp_id] at eq
      rw [Category.assoc, hm, ← Category.assoc, hx, Category.assoc]
      simpa only [Category.assoc] using congrArg (s.fst ≫ ·) eq
    let z : s.pt ⟶ underTargets w (d ≫ q) :=
      pullback.lift (s.snd ≫ m) (s.fst ≫ pullback.snd _ _) hy
    have huz : u ≫ f = z ≫ g := by
      apply pullback.hom_ext
      · simp [u, z, f, g, postTargetsAlong, restrictTargets, Category.assoc]
      · simp only [u, z, f, g, postTargetsAlong, restrictTargets, Category.assoc,
          pullback.lift_snd, pullback.lift_snd_assoc]
        exact congrArg (s.fst ≫ ·) (pullback.condition (f :=
          simplicialUndercategoryChange (r := i ≫ d ≫ q) (i ≫ d) (𝟙 A) q (by simp))
          (g := underRestrict i (d ≫ q)))
    let l := pullback.lift u z huz
    have hla : l ≫ a = s.snd := by simp [l, a, u]
    have hlb : l ≫ b = s.fst := by
      apply pullback.hom_ext <;> simp [l, b, u, z, Category.assoc]
    refine ⟨l, hlb, hla, fun {l'} hb' ha' ↦ ?_⟩
    change s.pt ⟶ P at l'
    dsimp only [PullbackCone.mk_fst, PullbackCone.mk_snd] at hb' ha'
    have hbX := congrArg (· ≫ pullback.fst _ _) hb'
    have hbY := congrArg (· ≫ pullback.snd _ _) hb'
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · simpa [l, u, a, Category.assoc] using ha'
      · simpa [l, u, b, Category.assoc] using hbX
    · apply pullback.hom_ext
      · rw [Category.assoc, ← aO, ← Category.assoc, ha', Category.assoc]
        simp [l, z]
      · simpa [l, z, b, Category.assoc] using hbY
  let src := (pullbackSymmetry v (simplicialUndercategoryProjection d))
  have e : Arrow.mk ψ ≅ Arrow.mk (restrictedComparison i d q v) := by
    refine Arrow.isoMk src square.isoPullback ?_
    change src.hom ≫ restrictedComparison i d q v = ψ ≫ square.isoPullback.hom
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, square.isoPullback_hom_fst]
      apply pullback.hom_ext
      · simp [Category.assoc, b, ψ, restrictTargets, src,
          restrictedComparison, overPullbackMap, pullback.map,
          simplicialUndercategoryRelativeComparison_fst]
      · simp [Category.assoc, b, ψ, postTargets, postTargetsAlong, src,
          restrictedComparison, overPullbackMap, pullback.map,
          simplicialUndercategoryRelativeComparison_snd]
    · rw [Category.assoc, Category.assoc, square.isoPullback_hom_snd]
      simp [a, ψ, restrictTargets, src, restrictedComparison, overPullbackMap]
  exact (trivialKanFibrations.arrow_mk_iso_iff e)

-- Weak operadic colimits use the relative comparison with targets in the fiber over ⟨1⟩.
private theorem activeWeakComparison {C O CV OV K : SSet.{u}} [C.Quasicategory] [O.Quasicategory]
    (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O) [InnerFibration q]
    (A : C.Subcomplex) (B : O.Subcomplex) (hA : A = activeSub (q ≫ r)) (hB : B = activeSub r)
    (qA : (A : SSet.{u}) ⟶ (B : SSet.{u})) (hqA : qA ≫ B.ι = A.ι ≫ q)
    (v : CV ⟶ (A : SSet.{u})) (w : OV ⟶ (B : SSet.{u})) (m : CV ⟶ OV)
    (hm : m ≫ w = v ≫ qA)
    (H : (Δ[1] : SSet.{u}) ⊗ simplicialRightCone K ⟶ (A : SSet.{u}))
    (h : ∀ x : (simplicialRightCone K) _⦋0⦌,
      IsCocartesianEdge q ((lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const x) ≫ H) ≫ A.ι))
    (he : IsEquivalenceEdge (((coneApexEdge K ≫ H) ≫ A.ι) ≫ q)) :
    let i := simplicialRightConeDiagram.app K
    let d₀ := leftEndpoint 1 _ ≫ H
    let d₁ := leftEndpoint 0 _ ≫ H
    trivialKanFibrations (pullback.lift (restrictTargets v i d₀) (postTargets m hm d₀)
      (targets_square m hm i d₀)) ↔
    trivialKanFibrations (pullback.lift (restrictTargets v i d₁) (postTargets m hm d₁)
      (targets_square m hm i d₁)) := by
  subst A B
  let : InnerFibration (activeSub (q ≫ r)).ι := innerFibration_activeSub _
  let : InnerFibration (activeSub r).ι := innerFibration_activeSub _
  let : ((activeSub (q ≫ r) : C.Subcomplex) : SSet.{u}).Quasicategory :=
    quasicategory_of_innerFibration (activeSub (q ≫ r)).ι
  let : ((activeSub r : O.Subcomplex) : SSet.{u}).Quasicategory :=
    quasicategory_of_innerFibration (activeSub r).ι
  have sq := isPullback_activeSub r q qA hqA
  let : InnerFibration qA := (innerFibration_iff _).2
    (innerFibrations.of_isPullback sq (mem_innerFibrations q))
  have hApex : IsEquivalenceEdge ((coneApexEdge K ≫ H) ≫ qA) := by
    apply isEquivalenceEdge_activeSub r
    have hw : ((coneApexEdge K ≫ H) ≫ qA) ≫ (activeSub r).ι =
        ((coneApexEdge K ≫ H) ≫ (activeSub (q ≫ r)).ι) ≫ q := by
      simp only [Category.assoc, hqA]
    exact hw.symm ▸ he
  exact (trivialKanFibrations_targets_iff m hm _ _).trans
    ((restrictedComparison_iff_of_cocartesianCylinder qA v H
      (fun x ↦ isCocartesianEdge_of_isPullback sq _ (h x)) hApex).trans
      (trivialKanFibrations_targets_iff m hm _ _).symm)

open HigherAlgebra.Operad HigherToposTheory.SliceClassification
open SSet.HomotopyCategory (homMk homMk_comp_homMk)

section
variable {C O : SSet.{u}} [C.Quasicategory] [O.Quasicategory]
  {q : C ⟶ O} {r : O ⟶ FinitePointed.nerve.{u}} [InnerFibration q]

-- Factor the candidate through a chosen lift. Detect the vertical comparison
-- using the one-output projections, grouped into the two blocks of the sum.
private theorem cocartesian_of_projected_composites
    (hr : HasInertLifts r) (hC : IsInfinityOperad (q ≫ r)) (hq : IsCocartesianFibration q)
    {x y : C _⦋0⦌} (g : Edge x y) {M : FinitePointed.{u}}
    (hy : (q ≫ r).app (op ⦋0⦌) y = ComposableArrows.mk₀ M)
    (h : ∀ k : ULift.{u} (Fin M.arity), ∃ (N : FinitePointed.{u}) (f : M ⟶ N)
        (j : ULift.{u} (Fin N.arity)) (z : C _⦋0⦌) (b : Edge y z) (d : Edge x z),
      FinitePointed.IsInert f ∧ f.toFun (some k) = some j ∧ IsCocartesianLift (q ≫ r) b f ∧
      Nonempty (Edge.CompStruct g b d) ∧ IsCocartesianEdge q (SSet.yonedaEquiv.symm d.edge)) :
    IsCocartesianEdge q (SSet.yonedaEquiv.symm g.edge) := by
  have : InnerFibration r := (innerFibration_nerve_iff_quasicategory r).2 ‹_›
  have : InnerFibration (q ≫ r) := (innerFibration_nerve_iff_quasicategory _).2 ‹_›
  obtain ⟨w, a, ha, hca⟩ := exists_cocartesian_edge hq (g.map q) (x := x) rfl
  obtain ⟨v, ⟨t⟩, hv⟩ := exists_edge_of_isCocartesianEdge a g hca ha
  have hvi : q.app (op ⦋1⦌) v.edge = (Edge.id (q.app _ y)).edge := by
    have eq := (v.map q).tgt_eq
    change O.δ 0 (q.app _ v.edge) = q.app _ y at eq
    rw [hv] at eq
    have hwy := (Edge.id (q.app _ w)).tgt_eq.symm.trans eq
    rw [hv, hwy]; rfl
  have hvo : EdgeOver (q ≫ r) v (𝟙 M) := by
    change r.app _ (q.app _ v.edge) = _
    rw [hvi]
    exact EdgeOver.id (p := r) (x := q.app _ y) hy
  have hi : FinitePointed.IsInert (𝟙 M) :=
    fun i ↦ ⟨some i, rfl, fun _ e ↦ e⟩
  have hvr : IsCocartesianEdge r (SSet.yonedaEquiv.symm (v.map q).edge) := by
    change IsCocartesianEdge r (SSet.yonedaEquiv.symm (q.app _ v.edge))
    rw [hvi]
    have : IsIso (homMk (Edge.id (q.app _ y))) := by rw [HomotopyCategory.homMk_id]; infer_instance
    exact isCocartesianEdge_of_isIso_homMk r (Edge.id _)
  have each (k : ULift.{u} (Fin M.arity)) :
      ∃ (u : C _⦋0⦌) (c : Edge y u) (l : Edge w u),
        IsCocartesianLift (q ≫ r) c (FinitePointed.ρ M k) ∧ Nonempty (Edge.CompStruct v c l) ∧
        IsCocartesianEdge (q ≫ r) (SSet.yonedaEquiv.symm l.edge) := by
    obtain ⟨N, f, j, z, b, d, hf, hk, hb, ⟨s⟩, hd⟩ := h k
    obtain ⟨m, ⟨tm⟩⟩ := exists_compStruct v b
    obtain ⟨td⟩ : Nonempty (Edge.CompStruct a m d) := nonempty_compStruct_iff.2 (by
      rw [← homMk_comp_homMk tm, ← Category.assoc, homMk_comp_homMk t, homMk_comp_homMk s])
    have hm := (isCocartesianEdge_iff_of_compStruct td hca).2 hd
    have hb' := ((hr.isInertEdge_comp_iff hq).1
      (isInertEdge_iff.2 ⟨M, N, f, hf, hb⟩)).1.2
    rw [SSet.yonedaEquiv_symm_comp] at hb'
    have hmr := (isCocartesianEdge_iff_of_compStruct (tm.map q) hvr).1 hb'
    have hmo : EdgeOver (q ≫ r) m f := by simpa using hvo.comp tm hb.1
    have hm' : IsCocartesianEdge (q ≫ r) (SSet.yonedaEquiv.symm m.edge) := by
      refine ((hr.isInertEdge_comp_iff hq).2 ⟨⟨⟨M, N, f, ?_, hf⟩, ?_⟩, hm⟩).2
      · rw [Category.assoc]; exact (symm_edge_comp_eq_nerveEdge_iff m f).2 hmo
      · rw [SSet.yonedaEquiv_symm_comp]; exact hmr
    obtain ⟨u, e, he⟩ := hC.1 N _ _ (FinitePointed.isInert_ρ N j) z hb.1.target
    obtain ⟨c, ⟨tc⟩⟩ := exists_compStruct b e
    obtain ⟨l, ⟨tl⟩⟩ := exists_compStruct m e
    refine ⟨u, c, l, ⟨?_, (isCocartesianEdge_iff_of_compStruct tc hb.2).1 he.2⟩,
      nonempty_compStruct_iff.2 ?_, (isCocartesianEdge_iff_of_compStruct tl hm').1 he.2⟩
    · rw [← comp_ρ_eq hf hk]; exact hb.1.comp tc he.1
    · rw [← homMk_comp_homMk tc, ← Category.assoc, homMk_comp_homMk tm, homMk_comp_homMk tl]
  choose u c l hc ht hl using each
  have hv' := (isCocartesianEdge_iff_forall_ρ hC.1 hC.2.1 hi hvo hc
    (fun k ↦ (ht k).some)).2 hl
  exact (isCocartesianEdge_iff_of_compStruct t hca).1
    ((hr.isInertEdge_comp_iff hq).1 (isInertEdge_iff.2 ⟨M, M, 𝟙 M, hi, hvo, hv'⟩)).2

end

private theorem projected_composite {C O D : SSet.{u}} [C.Quasicategory] [O.Quasicategory]
    {q : C ⟶ O} [InnerFibration q]
    {F G : D ⟶ C} (T : SSet.Homotopy F G) {x y : D _⦋0⦌} (e : Edge x y)
    (ht : IsCocartesianEdge q (SSet.yonedaEquiv.symm (homEdge T x).edge))
    (he : IsCocartesianEdge q (SSet.yonedaEquiv.symm (e.map G).edge)) :
    ∃ d : Edge (F.app _ x) (G.app _ y), Nonempty (Edge.CompStruct (e.map F) (homEdge T y) d) ∧
      IsCocartesianEdge q (SSet.yonedaEquiv.symm d.edge) := by
  obtain ⟨d, ⟨s⟩⟩ := exists_compStruct (homEdge T x) (e.map G)
  exact ⟨d, nonempty_compStruct_iff.2 ((homEdge_naturality T e).trans (homMk_comp_homMk s)),
    (isCocartesianEdge_iff_of_compStruct s ht).1 he⟩

/- HA 3.1.1.15. Transport weak colimits along the cylinder, then repeat after
concatenation with each fixed object, using the two inert projection squares. -/
set_option maxHeartbeats 4000000 in
public theorem operadicColimitCocartesianInvariance : HASpec.operadicColimitCocartesianInvariance.{u} := by
  unfold HASpec.operadicColimitCocartesianInvariance
  intro inert active ρ isInfinityOperad inertEdge activeEdge isOperadMap isOperadFibration
    actSub fiberOne fiberOneToAct underOneAct binConcatObj binConcatMap binProj1 binProj2
    binConcatHomotopy binProjNerve binConcatNerve IsBinConcat IsWeakOperadicColimit IsOperadicColimit
    O C hO hC r q hOr hCr hq K H H₀ H₁ edgeAt hEdge hApex
  let A := actSub (q ≫ r)
  let B := actSub r
  have act_eq {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) :
      actSub p = activeSub p := by
    ext n s
    exact (mem_activeSub_iff p s).symm
  let qA : (A : SSet.{u}) ⟶ (B : SSet.{u}) :=
    SSet.Subcomplex.lift (A.ι ≫ q) (by
      intro n s hs α
      obtain ⟨⟨t, ht⟩, rfl⟩ := hs
      obtain ⟨M, N, f, hf, hact⟩ := ht α
      refine ⟨M, N, f, ?_, hact⟩
      rw [← hf]
      apply SSet.yonedaEquiv.injective
      simp [SSet.yonedaEquiv_comp])
  have hqA : qA ≫ B.ι = A.ι ≫ q := SSet.Subcomplex.lift_ι _ _
  let qOne : fiberOne (q ≫ r) ⟶ fiberOne r :=
    pullback.lift (pullback.fst _ _ ≫ q) (pullback.snd _ _)
      (by rw [Category.assoc, pullback.condition])
  let v := fiberOneToAct (q ≫ r)
  let w := fiberOneToAct r
  have hqOne : qOne ≫ w = v ≫ qA := by
    apply (cancel_mono B.ι).1
    rw [Category.assoc, Category.assoc, hqA, ← Category.assoc v]
    change qOne ≫ pullback.fst _ _ = pullback.fst _ _ ≫ q
    exact pullback.lift_fst _ _ _
  let : InnerFibration q := SimplicialMap.IsCategoricalFibration.innerFibration hq.2
  have endpoint₀ (L : SSet.{u}) :
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 L) = leftEndpoint 1 L := by
    simp [leftEndpoint, stdSimplex.δ_one_eq_const, SSet.comp_const]
  have endpoint₁ (L : SSet.{u}) :
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 L) = leftEndpoint 0 L := by
    simp [leftEndpoint, stdSimplex.δ_zero_eq_const, SSet.comp_const]
  have weak (T : (Δ[1] : SSet.{u}) ⊗ simplicialRightCone K ⟶ (A : SSet.{u}))
      (ht : ∀ x : (simplicialRightCone K) _⦋0⦌,
        IsCocartesianEdge q (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const x) ≫ T ≫ A.ι))
      (he : IsEquivalenceEdge
        (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (simplicialRightConeVertex K)) ≫ T ≫ A.ι ≫ q)) :
      IsWeakOperadicColimit r q (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ T) ↔
      IsWeakOperadicColimit r q (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ T) := by
    rw [endpoint₀, endpoint₁]
    exact activeWeakComparison r q A B (act_eq _) (act_eq _) qA hqA v w qOne hqOne T
      (fun x ↦ by simpa only [Category.assoc] using ht x)
      (by rw [coneApexEdge_eq]; simpa only [Category.assoc] using he)
  refine ⟨weak H hEdge (by simpa only [edgeAt, Category.assoc] using hApex), ?_⟩
  intro hQ
  have hr : HasInertLifts r := hOr.1
  have hc : IsInfinityOperad (q ≫ r) := hCr
  have il (M N : FinitePointed.{u}) : FinitePointed.IsInert (binProj1 M N) := by
    rintro ⟨i⟩
    refine ⟨some ⟨finSumFinEquiv (Sum.inl i)⟩, by simp [binProj1], ?_⟩
    rintro (_ | ⟨⟨k⟩⟩) h
    · cases h
    change Fin (M.arity + N.arity) at k
    induction k using Fin.addCases with
    | left j => simp [binProj1, finSumFinEquiv] at h; subst j; rfl
    | right j => simp [binProj1, finSumFinEquiv] at h
  have ir (M N : FinitePointed.{u}) : FinitePointed.IsInert (binProj2 M N) := by
    rintro ⟨i⟩
    refine ⟨some ⟨finSumFinEquiv (Sum.inr i)⟩, by simp [binProj2], ?_⟩
    rintro (_ | ⟨⟨k⟩⟩) h
    · cases h
    change Fin (M.arity + N.arity) at k
    induction k using Fin.addCases with
    | left j => simp [binProj2, finSumFinEquiv] at h
    | right j => simp [binProj2, finSumFinEquiv] at h; subst j; rfl
  -- The comparison of HA 2.2.4.8, with the second edge the identity.
  have compat : ∀ F, IsBinConcat (q ≫ r) F → ∀ (c : (A : SSet.{u}) _⦋0⦌)
      (e : (Δ[1] : SSet.{u}) ⟶ (A : SSet.{u})),
      IsCocartesianEdge q (e ≫ A.ι) →
        IsCocartesianEdge q (e ≫ lift (𝟙 _) (SSet.const c) ≫ F ≫ A.ι) := by
    rintro F ⟨_, ⟨L, l₀, l₁, lp, lc⟩, ⟨R, r₀, r₁, rp, rc⟩⟩ c e he
    let D := (A : SSet.{u}) ⊗ (A : SSet.{u})
    let P := A.ι ≫ q ≫ r
    let M (x : D _⦋0⦌) := nerveEquiv (P.app (op ⦋0⦌) x.1)
    let N (x : D _⦋0⦌) := nerveEquiv (P.app (op ⦋0⦌) x.2)
    let TL : SSet.Homotopy (F ≫ A.ι) (fst _ _ ≫ A.ι) :=
      { h := L, h₀ := l₀, h₁ := l₁, rel := by ext _ ⟨a, _⟩; exact a.property.elim }
    let TR : SSet.Homotopy (F ≫ A.ι) (snd _ _ ≫ A.ι) :=
      { h := R, h₀ := r₀, h₁ := r₁, rel := by ext _ ⟨a, _⟩; exact a.property.elim }
    have base (x : D _⦋0⦌) :
        lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ ((P ⊗ₘ P) ⊗ₘ 𝟙 _) =
          lift (SSet.const (ComposableArrows.mk₀ (M x), ComposableArrows.mk₀ (N x)) :
            (Δ[1] : SSet.{u}) ⟶ (FinitePointed.nerve ⊗ FinitePointed.nerve)) (𝟙 _) := by
      rw [tensorHom_id, lift_whiskerRight, SSet.const_comp]
      have h (v : FinitePointed.nerve.{u} _⦋0⦌) : v = ComposableArrows.mk₀ (nerveEquiv v) :=
        (nerveEquiv.symm_apply_apply v).symm
      exact congrArg (fun v ↦ lift (SSet.const v : (Δ[1] : SSet.{u}) ⟶
        (FinitePointed.nerve ⊗ FinitePointed.nerve)) (𝟙 _))
        (Prod.ext (h (P.app _ x.1)) (h (P.app _ x.2)))
    have hL (x : D _⦋0⦌) : IsCocartesianLift (q ≫ r) (homEdge TL x) (binProj1 (M x) (N x)) := by
      refine ⟨(symm_edge_comp_eq_nerveEdge_iff _ _).1 ?_, by rw [homEdge_yoneda]; exact lc x⟩
      rw [homEdge_yoneda, Category.assoc, show TL.h = L from rfl, lp, ← Category.assoc, base]
      apply SSet.yonedaEquiv.eq_symm_apply.mpr
      rw [SSet.yonedaEquiv_comp]
      apply ComposableArrows.ext
      case h => intro i; fin_cases i <;> rfl
      case w =>
        intro i hi
        have hi0 : i = 0 := by dsimp at hi; omega
        subst i
        exact Category.comp_id _
    have hR (x : D _⦋0⦌) : IsCocartesianLift (q ≫ r) (homEdge TR x) (binProj2 (M x) (N x)) := by
      refine ⟨(symm_edge_comp_eq_nerveEdge_iff _ _).1 ?_, by rw [homEdge_yoneda]; exact rc x⟩
      rw [homEdge_yoneda, Category.assoc, show TR.h = R from rfl, rp, ← Category.assoc, base]
      apply SSet.yonedaEquiv.eq_symm_apply.mpr
      rw [SSet.yonedaEquiv_comp]
      apply ComposableArrows.ext
      case h => intro i; fin_cases i <;> rfl
      case w =>
        intro i hi
        have hi0 : i = 0 := by dsimp at hi; omega
        subst i
        exact Category.comp_id _
    let a : (Δ[1] : SSet.{u}) ⟶ D := e ≫ lift (𝟙 (A : SSet.{u})) (SSet.const c)
    let b := Edge.mk' (SSet.yonedaEquiv a)
    have eb : SSet.yonedaEquiv.symm b.edge = a := Equiv.symm_apply_apply _ _
    have em (G : D ⟶ C) : SSet.yonedaEquiv.symm (b.map G).edge = a ≫ G := by
      exact (SSet.yonedaEquiv_symm_comp b.edge G).symm.trans (congrArg (· ≫ G) eb)
    have h₁ : IsCocartesianEdge q (SSet.yonedaEquiv.symm (b.map (fst _ _ ≫ A.ι)).edge) := by
      rw [em]
      simpa only [a, Category.assoc, lift_fst_assoc, Category.id_comp] using he
    have h₂ : IsCocartesianEdge q (SSet.yonedaEquiv.symm (b.map (snd _ _ ≫ A.ι)).edge) := by
      rw [em]
      simp only [a, Category.assoc, lift_snd_assoc, SSet.comp_const, SSet.const_comp]
      exact HigherToposTheory.isCocartesianEdge_const q _
    obtain ⟨d, td, hd⟩ := projected_composite (q := q) TL b
      ((hr.isInertEdge_comp_iff hQ).1 (isInertEdge_iff.2 ⟨_, _, _, il _ _, hL _⟩)).2 h₁
    obtain ⟨d', td', hd'⟩ := projected_composite (q := q) TR b
      ((hr.isInertEdge_comp_iff hQ).1 (isInertEdge_iff.2 ⟨_, _, _, ir _ _, hR _⟩)).2 h₂
    rw [← Category.assoc e, ← em (F ≫ A.ι)]
    refine cocartesian_of_projected_composites hr hc hQ (b.map (F ≫ A.ι)) (hL _).1.source ?_
    rintro ⟨k⟩
    cases h : finSumFinEquiv.symm k with
    | inl i => exact ⟨_, _, ⟨i⟩, _, _, d, il _ _, by simp [binProj1, h], hL _, td, hd⟩
    | inr j => exact ⟨_, _, ⟨j⟩, _, _, d', ir _ _, by simp [binProj2, h], hR _, td', hd'⟩
  have hAf {D : C.Subcomplex} (hD : D = activeSub (q ≫ r))
      {e : (Δ[1] : SSet.{u}) ⟶ (D : SSet.{u})}
      (he : IsEquivalenceEdge (e ≫ D.ι)) : IsEquivalenceEdge e := by
    subst D
    exact isEquivalenceEdge_activeSub (q ≫ r) e he
  let apex := lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (simplicialRightConeVertex K)) ≫ H
  have hApex' : IsEquivalenceEdge apex :=
    hAf (act_eq (q ≫ r)) (isEquivalenceEdge_of_cocartesian q _ (hEdge _) hApex)
  have transfer (F : (A : SSet.{u}) ⊗ (A : SSet.{u}) ⟶ (A : SSet.{u}))
      (hF : IsBinConcat (q ≫ r) F) (c : (A : SSet.{u}) _⦋0⦌) :
      IsWeakOperadicColimit r q (H₀ ≫ lift (𝟙 _) (SSet.const c) ≫ F) ↔
      IsWeakOperadicColimit r q (H₁ ≫ lift (𝟙 _) (SSet.const c) ≫ F) := by
    let U := lift (𝟙 (A : SSet.{u})) (SSet.const c) ≫ F
    have ht (x : (simplicialRightCone K) _⦋0⦌) :
        IsCocartesianEdge q (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const x) ≫ (H ≫ U) ≫ A.ι) := by
      simpa only [U, Category.assoc] using
        compat F hF c (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const x) ≫ H) (hEdge x)
    have he : IsEquivalenceEdge (apex ≫ U ≫ A.ι ≫ q) :=
      UniversalToposSheafMorphisms.IsEquivalenceEdge.comp_functor hApex' (U ≫ A.ι ≫ q)
    simpa only [U, H₀, H₁, Category.assoc] using
      weak (H ≫ U) ht (by simpa only [apex, Category.assoc] using he)
  exact ⟨fun ⟨F, hF, h⟩ ↦ ⟨F, hF, fun c ↦ (transfer F hF c).1 (h c)⟩,
    fun ⟨F, hF, h⟩ ↦ ⟨F, hF, fun c ↦ (transfer F hF c).2 (h c)⟩⟩

end
end HABook
