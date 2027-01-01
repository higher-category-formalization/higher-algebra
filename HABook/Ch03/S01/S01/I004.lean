module

public import HASpec.Ch03.S01.S01.I004
import all HABook.Ch03.S01.S01.I015
import all HigherToposTheory.Chapter4.RelativeColimitInvariance
import HigherToposTheory.Chapter4.RelativeColimitMappingFibers
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter2.UndercategoryFiberHomotopy
import HigherToposTheory.Chapter4.CofinalUndercategories
import HigherAlgebra.Quasicategory.FiberFinalObjects
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence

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

-- Base change over X preserves equivalences between these left fibrations.
private theorem unaryEquivalence {M N X V : SSet.{u}} [X.Quasicategory] [V.Quasicategory]
    {p : M ⟶ X} {q : N ⟶ X} (f : M ⟶ N) (h : f ≫ q = p) (v : V ⟶ X)
    (hp : IsLeftFibration p) (hq : IsLeftFibration q) (hf : categoricalEquivalences f) :
    categoricalEquivalences (overPullbackMap f h v) := by
  exact categoricalEquivalences_of_pullbackMap
    (IsPullback.of_hasPullback p v).flip (IsPullback.of_hasPullback q v).flip
    (quasicategoryIsofibrations_of_isLeftFibration hp)
    (quasicategoryIsofibrations_of_isLeftFibration hq)
    (r := 𝟙 V) (p := 𝟙 X) (by rw [Category.comp_id, Category.id_comp])
    (by rw [Category.comp_id, h]) (MorphismProperty.of_isIso _ _)
    (MorphismProperty.of_isIso _ _) hf (pullback.lift_snd _ _ _) (pullback.lift_fst _ _ _)

private theorem cofinalChange {A B X : SSet.{u}} [X.Quasicategory]
    {a : A ⟶ B} (ha : IsCofinal a) (d : B ⟶ X) {e : A ⟶ X}
    (h : a ≫ d ≫ 𝟙 X = e) :
    categoricalEquivalences (simplicialUndercategoryChange d a (𝟙 X) h) := by
  subst e
  exact ha.categoricalEquivalences_simplicialUndercategoryRestrict d

private theorem unaryTargetQuasicategory {M X V : SSet.{u}} [V.Quasicategory]
    {p : M ⟶ X} (hp : IsLeftFibration p) (v : V ⟶ X) :
    (pullback p v).Quasicategory := by
  let : InnerFibration (pullback.snd p v) := innerFibration_of_isPullback'
    (IsPullback.of_hasPullback p v)
    ((quasicategoryIsofibrations_iff _).1 (quasicategoryIsofibrations_of_isLeftFibration hp)).1
  exact quasicategory_of_innerFibration (pullback.snd p v)

private theorem restrictedCofinal {A B A' B' X Y V : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] [V.Quasicategory]
    (i : A ⟶ B) (j : A' ⟶ B') [Mono i] [Mono j]
    {a : A ⟶ A'} {b : B ⟶ B'} (ha : IsCofinal a) (hb : IsCofinal b)
    (w : i ≫ b = a ≫ j) (d : B' ⟶ X) (q : X ⟶ Y) [InnerFibration q] (v : V ⟶ X) :
    trivialKanFibrations (restrictedComparison j d q v) ↔
      trivialKanFibrations (restrictedComparison i (b ≫ d) q v) := by
  obtain ⟨bot, hbot, hfst, hsnd, square⟩ := cofinalComparisonSquare i j a b w d q v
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
  let : (simplicialUndercategory d₁).Quasicategory := quasicategory_simplicialUndercategory _
  let : (simplicialUndercategory d₀).Quasicategory := quasicategory_simplicialUndercategory _
  let : (simplicialUndercategory (j ≫ d ≫ q)).Quasicategory := quasicategory_simplicialUndercategory _
  let : (simplicialUndercategory (i ≫ (b ≫ d) ≫ q)).Quasicategory := quasicategory_simplicialUndercategory _
  have he : categoricalEquivalences bot :=
    categoricalEquivalences_of_pullbackMap
      (IsPullback.of_hasPullback _ _) (IsPullback.of_hasPullback _ _)
      (quasicategoryIsofibrations_of_isLeftFibration
        (isLeftFibration_simplicialUndercategoryRestrict j (d ≫ q)))
      (quasicategoryIsofibrations_of_isLeftFibration
        (isLeftFibration_simplicialUndercategoryRestrict i ((b ≫ d) ≫ q)))
      wL wR (cofinalChange ha d₁ _) (cofinalChange ha (d₁ ≫ q) _)
      (hb.categoricalEquivalences_simplicialUndercategoryRestrict (d ≫ q)) hfst hsnd
  have hj := isLeftFibration_relativeSimplicialUndercategoryProjection j d q
  have hi := isLeftFibration_relativeSimplicialUndercategoryProjection i (b ≫ d) q
  let := unaryTargetQuasicategory hj v
  let := unaryTargetQuasicategory hi v
  apply trivialKanFibrations_iff_of_square_categoricalEquivalences square.symm
  · exact (isLeftFibration_iff_leftFibrations _).2
      (LeanFormalizations.Quasicategories.leftFibrations.of_isPullback (isPullback_overPullbackMap _ _ _)
        ((isLeftFibration_iff_leftFibrations _).1
          (isLeftFibration_simplicialUndercategoryRelativeComparison j d q)))
  · exact (isLeftFibration_iff_leftFibrations _).2
      (LeanFormalizations.Quasicategories.leftFibrations.of_isPullback (isPullback_overPullbackMap _ _ _)
        ((isLeftFibration_iff_leftFibrations _).1
          (isLeftFibration_simplicialUndercategoryRelativeComparison i (b ≫ d) q)))
  · exact unaryEquivalence _ _ v (isLeftFibration_simplicialUndercategoryProjection d)
      (isLeftFibration_simplicialUndercategoryProjection (b ≫ d))
      (hb.categoricalEquivalences_simplicialUndercategoryRestrict d)
  · exact unaryEquivalence bot hbot v hj hi he

private theorem activeCofinal {C O CV OV K L : SSet.{u}} [C.Quasicategory] [O.Quasicategory]
    [CV.Quasicategory]
    (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O) [InnerFibration q]
    (A : C.Subcomplex) (B : O.Subcomplex) (hA : A = activeSub (q ≫ r)) (hB : B = activeSub r)
    (qA : (A : SSet.{u}) ⟶ (B : SSet.{u})) (hqA : qA ≫ B.ι = A.ι ≫ q)
    (v : CV ⟶ (A : SSet.{u})) (w : OV ⟶ (B : SSet.{u})) (m : CV ⟶ OV)
    (hm : m ≫ w = v ≫ qA) (d : simplicialRightCone K ⟶ (A : SSet.{u}))
    {f : L ⟶ K} (hf : IsCofinal f) :
    let i := simplicialRightConeDiagram.app K
    let j := simplicialRightConeDiagram.app L
    let e := simplicialRightConeFunctor.map f ≫ d
    trivialKanFibrations (pullback.lift (restrictTargets v i d) (postTargets m hm d)
      (targets_square m hm i d)) →
    trivialKanFibrations (pullback.lift (restrictTargets v j e) (postTargets m hm e)
      (targets_square m hm j e)) := by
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
  let : Mono (simplicialRightConeDiagram.app K) := LeanFormalizations.Quasicategories.mono_rightConeInclusion K
  let : Mono (simplicialRightConeDiagram.app L) := LeanFormalizations.Quasicategories.mono_rightConeInclusion L
  exact fun h ↦ (trivialKanFibrations_targets_iff m hm _ _).2
    ((restrictedCofinal (simplicialRightConeDiagram.app L) (simplicialRightConeDiagram.app K)
      hf (isCofinal_simplicialJoin_map_id_point f) (simplicialRightConeDiagram.naturality f).symm
      d qA v).1 ((trivialKanFibrations_targets_iff m hm _ _).1 h))

/-- Higher Algebra, Remark 3.1.1.4. -/
public theorem weakOperadicColimitOfCofinal : HASpec.weakOperadicColimitOfCofinal.{u} := by
  unfold HASpec.weakOperadicColimitOfCofinal
  intro inert active ρ isInfinityOperad inertEdge activeEdge isOperadMap isOperadFibration
    actSub fiberOne fiberOneToAct underOneAct IsWeakOperadicColimit O C hO hC r q hOr hCr hq
    K L d hd f hf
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
      rw [← hf, ← Category.assoc]
      apply congrArg (· ≫ r)
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp,
        SSet.yonedaEquiv.apply_symm_apply, SSet.yonedaEquiv.apply_symm_apply]
      exact ConcreteCategory.congr_hom (q.naturality α.op).symm t)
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
  let : InnerFibration (q ≫ r) :=
    (innerFibration_nerve_iff_quasicategory (C := FinitePointed.{u}) (q ≫ r)).2 hC
  let : (fiberOne (q ≫ r)).Quasicategory :=
    HigherAlgebra.Quasicategory.quasicategory_pullback_const (q ≫ r) _
  exact activeCofinal r q A B (act_eq _) (act_eq _) qA hqA v w qOne hqOne d hf hd

end
end HABook
