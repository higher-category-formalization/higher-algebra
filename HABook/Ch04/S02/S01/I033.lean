module

public import HASpec.Ch04.S02.S01.I033
import HABook.Ch04.S02.S01.I007
import HABook.Ch04.S02.S01.I026
import HABook.Ch04.S02.S01.I028
import HigherAlgebra.Operad.BaseChange
import HigherToposTheory.Chapter5.PresentableAdjointFunctor.RightAdjoint
import HigherToposTheory.Chapter5.PresentableAdjointFunctor.OriginalReflection
import HigherToposTheory.Chapter5.PresentableAdjointFunctor.ClassifierDescent
import HigherToposTheory.Chapter5.PresentableAdjointFunctor.Comma
import HigherToposTheory.Chapter5.PresentableAdjointFunctor.PointValueModels
import HigherToposTheory.Chapter5.PresentableAdjointFunctor.SmallKanValue
import HigherToposTheory.Chapter5.PresentableRepresentability

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift)
open HigherToposTheory HigherToposTheory.PresentableAdjointFunctor
  HigherToposTheory.PresentableRepresentability
open scoped Simplicial

universe u

namespace HABook

/-- HA 4.2.1.33 (2), representability step. The small classifier is chosen for
`Map(-, N)` before restriction along the action with second input `M`. -/
private theorem representedTensorMappingPresheaf {Ca Cm : SSet.{u + 1}}
    (hm : IsPresentableQuasicategory.{u, u + 1} Cm)
    (ha : IsPresentableQuasicategory.{u, u + 1} Ca)
    (T : Ca ⊗ Cm ⟶ Cm) (M N : Cm _⦋0⦌)
    (hT : ∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K]
      (c : simplicialRightCone K ⟶ Ca), IsColimitDiagram c →
        IsColimitDiagram (c ≫ lift (𝟙 Ca) (SSet.const M) ≫ T)) :
    ∃ a : Cm.op ⟶ spaces.{u},
      AreHomotopic (SSet.uliftFunctor.{u+2,u+1}.map a ≫ spacesValueUniverseLift)
        (printedCovariantYonedaRestriction (SSet.opObjEquiv.symm N : Cm.op _⦋0⦌)) ∧
      IsRepresented (opFunctor.map (lift (𝟙 Ca) (SSet.const M) ≫ T) ≫ a) := by
  let : Cm.Quasicategory := hm.1.2.choose_spec.1.quasicategory
  let : Ca.Quasicategory := ha.1.2.choose_spec.1.quasicategory
  obtain ⟨a, hN⟩ := exists_small_label_of_essentialImage
    (printedCovariantYonedaRestriction (SSet.opObjEquiv.symm N : Cm.op _⦋0⦌)) (by
      intro x
      let X := SSet.opObjEquiv x.down
      have hx : ULift.up (SSet.opObjEquiv.symm X : Cm.op _⦋0⦌) = x :=
        ULift.down_injective (Equiv.symm_apply_apply _ _)
      rw [← hx]
      exact essentialImage_smallKanValue _
        (pointOver_label_value_essentiallySmall N X (hm.1.1 X N)))
  refine ⟨a, hN, (representable_iff_preservesSmallLimits ha _).2 ?_⟩
  exact PreservesSmallLimits.comp
    (preservesSmallLimits_op_of_preservesSmallColimits (fun {K} _ ↦ hT K))
    ((representable_iff_preservesSmallLimits hm a).1 ⟨N, hN⟩)

/-- The representing equivalence gives a universal evaluation in the actual
pullback of the overcategory of `N` along `(-) ⊗ M`. -/
private theorem tensorEvaluationFinal {Ca Cm : SSet.{u + 1}}
    (hm : IsPresentableQuasicategory.{u, u + 1} Cm)
    (ha : IsPresentableQuasicategory.{u, u + 1} Ca)
    (T : Ca ⊗ Cm ⟶ Cm) (M N : Cm _⦋0⦌)
    (hT : PresheafAmbient.PreservesSmallColimits.{u} (lift (𝟙 Ca) (SSet.const M) ≫ T)) :
    ∃ x : (pullback (simplicialOvercategoryProjection (SSet.const N : Δ[0] ⟶ Cm))
      (lift (𝟙 Ca) (SSet.const M) ≫ T)) _⦋0⦌, LeanFormalizations.Quasicategories.IsFinal _ x := by
  let : Cm.Quasicategory := hm.1.2.choose_spec.1.quasicategory
  let : Ca.Quasicategory := ha.1.2.choose_spec.1.quasicategory
  let F := lift (𝟙 Ca) (SSet.const M) ≫ T
  obtain ⟨a, hN, R, hR⟩ := representedTensorMappingPresheaf hm ha T M N (fun _ _ ↦ hT)
  obtain ⟨m, hm'⟩ := originalPointOverComparison N a hN
    (fun f hf ↦ original_classifier_reflection.{u+1,u+2} f hf)
  obtain ⟨n, hn⟩ := originalPointOverComparison R (opFunctor.map F ≫ a) hR
    (fun f hf ↦ original_classifier_reflection.{u+1,u+2} f hf)
  let π := opFunctor.map pointedSpacesProjection.{u}
  have hπ : IsRightFibration π := (isLeftFibration_iff_op_isRightFibration _).1
    ((isLeftFibration_iff_leftFibrations _).2 leftFibrations_pointedSpacesProjection)
  let p := simplicialOvercategoryProjection (SSet.const R : Δ[0] ⟶ Ca)
  have sq : IsPullback (𝟙 _) p p (𝟙 Ca) := IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, Category.comp_id]⟩
  have hp := isRepresentableRightFibration_pointOvercategory R
  have h := (exists_final_iff_of_rightFibrationPullbackClassifier sq n hp.1 hπ hn).1 hp.2
  let hasFinal (b : Ca ⟶ spaces.{u}.op) := ∃ x : (pullback π b) _⦋0⦌,
    LeanFormalizations.Quasicategories.IsFinal _ x
  have hF := (congrArg hasFinal ((Category.id_comp _).trans (pointRightLabel_comp F a))).mp h
  exact (exists_final_iff_of_rightFibrationPullbackClassifier (IsPullback.of_hasPullback _ F)
    m (isRightFibration_simplicialOvercategoryProjection _) hπ hm').2 hF

/-- The family of adjunctions consumed by the enrichment criterion in
HA 4.2.1.28. No choice of the action or comparison of LM mapping spaces
is part of this step. -/
private theorem tensorSliceRightAdjoints {Ca Cm : SSet.{u + 1}}
    (hm : IsPresentableQuasicategory.{u, u + 1} Cm)
    (ha : IsPresentableQuasicategory.{u, u + 1} Ca)
    (T : Ca ⊗ Cm ⟶ Cm)
    (hT : ∀ (M : Cm _⦋0⦌) (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K]
      (c : simplicialRightCone K ⟶ Ca), IsColimitDiagram c →
        IsColimitDiagram (c ≫ lift (𝟙 Ca) (SSet.const M) ≫ T)) :
    ∀ M : Cm _⦋0⦌, ∃ G : Cm ⟶ Ca,
      IsQuasicategoryLeftAdjoint (lift (𝟙 Ca) (SSet.const M) ≫ T) G := by
  let : Cm.Quasicategory := hm.1.2.choose_spec.1.quasicategory
  let : Ca.Quasicategory := ha.1.2.choose_spec.1.quasicategory
  intro M
  exact (exists_rightAdjoint_iff_pointOvercategory_final _).2
    (fun N ↦ tensorEvaluationFinal hm ha T M N (fun {K} _ ↦ hT M K))

open HigherAlgebra

set_option maxHeartbeats 4000000 in
/-- HA 4.2.1.33. Apply HTT 5.5.2.2 to the two families of tensor slices.
For cotensors the action criterion uses the unary comparison of Remark 4.2.1.30. -/
public theorem presentableEnrichedAndCotensored :
    HASpec.presentableEnrichedAndCotensored.{u} := by
  unfold HASpec.presentableEnrichedAndCotensored
  intro IsLinOrd LinOrd fiber compRel hasLift compLinOrd AssocObj toFP assocCat assocProj
    LMObj objA objM lmSeq isLMMor lmCat lmToAssoc lmProj LMNerve lmMap isStdOrd
    isRhoSeqA isRhoSeqM isActSeq isDropFirst isIdActR inert ρ isInfinityOperad
    isOperadCocartesianFibration IsHomotopyInverse PreservesColimitsOfShape
  obtain ⟨a, m, act, drop, mu, tensor, d, i, ha, hm, hact, hd, hmu, ht, hd', hi, H⟩ :=
    enrichedAndCotensored.{u+1}
  refine ⟨a, m, act, d, i, ha, hm, hact, hd', hi, ?_⟩
  obtain ⟨a', m', act', drop', mu', tensor', _, _, ha', hm', hact', hdrop', hmu', ht',
    _, _, L⟩ := leftTensoredCriterion.{u+1}
  -- The two criteria quantify their operations independently. Standard orders
  -- determine active maps, and the projections have at most one input per fiber.
  have ext {A B : LMObj} (f g : A ⟶ B)
      (he : ∀ k, f.1.1.toFun (some k) = g.1.1.toFun (some k))
      (ord : (isStdOrd f ∧ isStdOrd g) ∨
        (∀ j (x y : fiber f.1.1 j), x = y)) : f = g := by
    have eq : f.1.1 = g.1.1 := by
      apply Pointed.Hom.ext
      funext x
      cases x with
      | none => exact f.1.1.map_point.trans g.1.1.map_point.symm
      | some k => exact he k
    rcases f with ⟨⟨f, r⟩, hr⟩
    rcases g with ⟨⟨g, s⟩, hs⟩
    change f = g at eq
    subst g
    apply Subtype.ext
    change (⟨f, r⟩ : Σ α : toFP A.1 ⟶ toFP B.1, ∀ j, LinOrd (fiber α j)) = ⟨f, s⟩
    refine Sigma.ext rfl (heq_of_eq ?_)
    funext j
    apply Subtype.ext
    funext x y
    apply propext
    rcases ord with ⟨hf, hg⟩ | h
    · exact (hf j x y).trans (hg j x y).symm
    · obtain rfl := h j x y
      exact iff_of_true ((r j).2.1 x) ((s j).2.1 x)
  have single {n : ℕ} {B : LMObj} (f : lmSeq n ⟶ B) (k : ℕ)
      (hk : ∀ x j, f.1.1.toFun (some x) = some j → x.down.val = k) :
      ∀ j (x y : fiber f.1.1 j), x = y :=
    fun j x y ↦ Subtype.ext (ULift.down_injective
      (Fin.ext ((hk _ j x.2).trans (hk _ j y.2).symm)))
  have ea : a = a' := by
    funext n j
    refine ext _ _ (fun x ↦ (ha n j x).trans (ha' n j x).symm) (.inr (single _ j.val ?_))
    intro x k h
    rw [ha n j x] at h
    split at h
    · assumption
    · contradiction
  have em : m = m' := by
    funext n
    refine ext _ _ (fun x ↦ (hm n x).trans (hm' n x).symm) (.inr (single _ n ?_))
    intro x k h
    rw [hm n x] at h
    split at h
    · assumption
    · contradiction
  have eact : act = act' := by
    funext n
    exact ext _ _ (fun x ↦ ((hact n).1 x).trans ((hact' n).1 x).symm)
      (.inl ⟨(hact n).2, (hact' n).2⟩)
  have edrop : drop = drop' := by
    funext n
    refine ext _ _ (fun x ↦ (hd n x).trans (hdrop' n x).symm) (.inr ?_)
    intro j x y
    have val (z : fiber (drop n).1.1 j) : z.1.down.val = j.down.val := by
      have hz := z.2
      rw [hd n z.1] at hz
      split at hz
      · exact congrArg (fun t : ULift.{u+1} (Fin n) ↦ t.down.val) (Option.some.inj hz)
      · contradiction
    exact Subtype.ext (ULift.down_injective (Fin.ext ((val x).trans (val y).symm)))
  have emu : mu = mu' := by
    funext n
    exact ext _ _ (fun x ↦ ((hmu n).1 x).trans ((hmu' n).1 x).symm)
      (.inl ⟨(hmu n).2, (hmu' n).2⟩)
  have et : tensor = tensor' := by
    funext n
    exact ext _ _ (fun x ↦ ((ht n).1 x).trans ((ht' n).1 x).symm)
      (.inl ⟨(ht n).2, (ht' n).2⟩)
  subst a' m' act' drop' mu' tensor'
  intro C inst q hq
  have hLM : Operad.IsInfinityOperad lmMap := leftModuleOperad.{u+1}.2.2.1
  have hf := hLM.1.isOperadFibration_of_isCocartesianFibration hq.1
  have pseudo := ((L C q hq.2 hf).mp hq.1).1
  obtain ⟨_, hex, criterion⟩ := (H C q hq.2 hf pseudo).2.2 hq.1
  refine fun hCm hCa ↦ ⟨hex, fun T hT ↦ ⟨?_, ?_⟩⟩
  · intro hcolim
    apply (criterion T hT).2.mpr
    intro c
    let := hCm.1.2.choose_spec.1.quasicategory
    exact exists_rightAdjoint_of_preservesSmallColimits_inAmbient.{u,0}
      _ hCm hCm (fun {K} _ ↦ hcolim c K)
  · intro hcolim M N
    obtain ⟨R, X, eA, eM, α, hα⟩ :=
      (criterion T hT).1.mpr (tensorSliceRightAdjoints hCm hCa T hcolim) M N
    exact ⟨R, X, eA, eM, α, hα⟩

end HABook
