module

public import HASpec.Ch03.S04.S02.I002

import HigherAlgebra.Quasicategory.FiberwiseDiagrams
import HigherToposTheory.Chapter2.CartesianOvercategories
import HigherToposTheory.Chapter2.TrivialKanSimplexLifts
import HigherToposTheory.Chapter2.JoinedAnodyneExtensions
import HigherToposTheory.Chapter3.CocartesianSliceExponentials
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter4.FiberwiseLeftKanExtension
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.PointwiseKanExtensionEquivalences
import HigherToposTheory.Chapter4.PointwiseKanExtensionRestriction
import HigherToposTheory.Chapter4.RelativeColimitInvariance
import HigherToposTheory.Chapter4.SmoothMaps
import HigherToposTheory.Chapter4.SectionSpaceGluing
import HigherToposTheory.Chapter5.LimitClosedSectionCategories
import HigherToposTheory.Chapter5.LocallyCocartesianCriterion
import HigherToposTheory.Chapter5.RelativeUndercategorySections
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations
import LeanFormalizations.Quasicategories.FinalVertexRightAnodyne
import LeanFormalizations.Quasicategories.PointOvercategoryFinal
import LeanFormalizations.Quasicategories.SimplicialSubcomplexPullbacks
import LeanFormalizations.Quasicategories.TriangleSectionFamilies
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits

open CategoryTheory Limits Opposite SSet
open HigherToposTheory
open HigherToposTheory.FiberwiseLeftKanExtension
  (Fiber commaToBase fiberCommaIn fiberCommaIn_evaluation_assoc fiberCommaIn_projection_assoc
   fiberCommaToBase
   fiberComma_isPullback fiberIn fiberPoint_base fiberProperty fiberSourceIn)
open HigherToposTheory.PointwiseKanExtension
  (relativeLink linkProjection linkEvaluation linkEvaluation_inl inducedCommaCone IsRelativeLeftKanExtensionAt
   isRelativeLeftKanExtensionAt_iff IsPointwiseRelativeLeftKanExtension
   isPointwiseRelativeLeftKanExtension_iff_forall exists_pointwiseRelativeLeftKanExtension_iff
   isRelativeColimitDiagram_iff_relativeColimits)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HABook

noncomputable section

private abbrev selectedIn {C : SSet.{u}} (P : ObjectProperty C.HomotopyCategory) :=
  (fullSubcategory C P).ι

/-- Fullness retains a slice horn filler when the horn already contains all vertices. -/
private theorem liftFullCommaHorn {C E : SSet.{u}} (P : ObjectProperty C.HomotopyCategory)
    (p : C ⟶ E) (x : Δ[0] ⟶ C) {n : ℕ} (i : Fin (n + 3))
    {d : (Λ[n + 2, i] : SSet.{u}) ⟶ relativeLink (selectedIn P) x}
    {b : Δ[n + 2] ⟶ simplicialOvercategory (x ≫ p)}
    (sq : CommSq d (horn (n + 2) i).ι (commaToBase P p x rfl) b)
    (ambient : CommSq (d ≫ pullback.fst _ _) (horn (n + 2) i).ι
      (simplicialOvercategoryPostcomp x p) b) (h : ambient.HasLift) : sq.HasLift := by
  obtain ⟨l⟩ := h.exists_lift
  let a := l.l ≫ simplicialOvercategoryProjection x
  have ha : Subcomplex.range a ≤ fullSubcategory C P := by
    apply range_le_fullSubcategory_of_vertices
    intro v
    let v' : (Λ[n + 2, i] : SSet.{u}) _⦋0⦌ :=
      ⟨v, by rw [horn_obj_eq_univ i 0 (by omega)]; trivial⟩
    have h₀ : (horn (n + 2) i).ι ≫ a = d ≫ linkProjection _ x ≫ selectedIn P := by
      rw [← Category.assoc, l.fac_left, Category.assoc, pullback.condition]
    have hv := ConcreteCategory.congr_hom (congr_app h₀ (op ⦋0⦌)) v'
    change a.app (op ⦋0⦌) v = ((d ≫ linkProjection _ x).app (op ⦋0⦌) v').val at hv
    rw [hv]
    exact (mem_fullSubcategory_obj_zero P _).1 ((d ≫ linkProjection _ x).app _ v').property
  let k : Δ[n + 2] ⟶ relativeLink (selectedIn P) x :=
    pullback.lift l.l (Subcomplex.lift a ha) (Subcomplex.lift_ι _ _).symm
  refine CommSq.HasLift.mk' ⟨k, ?_, ?_⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, l.fac_left]
    · apply (cancel_mono (selectedIn P)).1
      rw [Category.assoc, Category.assoc, pullback.lift_snd_assoc, Subcomplex.lift_ι,
        ← Category.assoc, l.fac_left, Category.assoc, pullback.condition]
      rfl
  · change k ≫ pullback.fst _ _ ≫ simplicialOvercategoryPostcomp x p = b
    rw [pullback.lift_fst_assoc, l.fac_right]

/-- The selected comma projection has coCartesian lifts obtained from the selected source.
The ambient projection only needs to be an inner fibration. -/
private theorem selectedCommaCocartesian {C E : SSet.{u}} (P : ObjectProperty C.HomotopyCategory)
    {p : C ⟶ E} [InnerFibration p] (hp₀ : IsCocartesianFibration (selectedIn P ≫ p))
    (preserves : ∀ e, IsCocartesianEdge (selectedIn P ≫ p) e →
      IsCocartesianEdge p (e ≫ selectedIn P)) (x : Δ[0] ⟶ C) :
    IsCocartesianFibration (commaToBase P p x rfl) := by
  have h₀ := (isCocartesianFibration_iff_shared _).1 hp₀
  have hInner : InnerFibration (simplicialOvercategoryPostcomp x p) := inferInstance
  apply (isCocartesianFibration_iff_shared _).2
  constructor
  · rw [show commaToBase P p x rfl = pullback.fst _ _ ≫ simplicialOvercategoryPostcomp x p from rfl]
    exact innerFibrations.comp_mem _ _
      (innerFibrations.of_isPullback (IsPullback.of_hasPullback _ _).flip
        (innerFibration_fullSubcategory_ι P).mem) hInner.mem
  · intro a b hab
    obtain ⟨e, he₀, heb, he⟩ := h₀.2 (a ≫ linkProjection _ x)
      (b ≫ simplicialOvercategoryProjection (x ≫ p)) (by
        rw [Category.assoc, ← pullback.condition_assoc, ← Category.assoc,
          ← simplicialOvercategoryPostcomp_projection, ← Category.assoc]
        change (a ≫ commaToBase P p x rfl) ≫ _ = _
        rw [hab, Category.assoc])
    have heAmbient := (isCocartesianEdge_iff_shared _ _).1
      (preserves e ((isCocartesianEdge_iff_shared _ _).2 he))
    obtain ⟨f, hf₀, hfb, hfe⟩ := exists_simplicialOvercategoryPostcomp_of_isCocartesianEdge
      x p (a ≫ pullback.fst _ _) b heAmbient
      (by rw [← Category.assoc, he₀, Category.assoc, Category.assoc, pullback.condition])
      (by rwa [Category.assoc]) (by simpa only [Category.assoc] using hab)
    let g : Δ[1] ⟶ relativeLink (selectedIn P) x := pullback.lift f e hfe
    refine ⟨g, ?_, ?_, ?_⟩
    · apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, hf₀]
      · rw [Category.assoc, pullback.lift_snd, he₀]
    · change g ≫ pullback.fst _ _ ≫ simplicialOvercategoryPostcomp x p = b
      rw [pullback.lift_fst_assoc, hfb]
    · have hf := isCocartesianEdge_simplicialOvercategoryPostcomp_of_isCocartesianEdge
        x p f (hfe.symm ▸ heAmbient)
      rw [LeanFormalizations.Quasicategories.isCocartesianEdge_iff_hasLift_firstOuterHorn] at hf ⊢
      intro n d c sq hedge
      let ambient : CommSq (d ≫ pullback.fst _ _) (horn (0 + n + 2) 0).ι
          (simplicialOvercategoryPostcomp x p) c :=
        ⟨by simpa only [Category.assoc] using sq.w⟩
      apply liftFullCommaHorn P p x 0 sq ambient
      apply hf n ambient
      rw [← Category.assoc, hedge, pullback.lift_fst]

/-- Push an object in the selected comma over the edge to the identity of the base vertex.
The coCartesian lift expresses the factorization through the strict fiber. -/
private theorem fiberCommaIsCofinal {C E : SSet.{u}} [E.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory) {p : C ⟶ E} [InnerFibration p]
    (hp₀ : IsCocartesianFibration (selectedIn P ≫ p))
    (preserves : ∀ e, IsCocartesianEdge (selectedIn P ≫ p) e →
      IsCocartesianEdge p (e ≫ selectedIn P))
    (i : E _⦋0⦌) (x : Δ[0] ⟶ Fiber p i) : IsCofinal (fiberCommaIn P p i x) := by
  have hId : IsCofinal (actualPointOvercategoryIdentity i) := by
    let e := simplicialOvercategoryIsoShared
      (FiberwiseLeftKanExtension.point i)
    have h : IsCofinal (actualPointOvercategoryIdentity i ≫ e.hom) := by
      rw [actualPointOvercategoryIdentity_shared]
      exact isCofinal_of_isRightAnodyne ((isRightAnodyne_iff_rightAnodyneExtensions _).2
        (LeanFormalizations.Quasicategories.isFinal_pointOvercategoryIdentity i).rightAnodyneExtensions_point)
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using
      h.comp (isCofinal_of_isIso e.inv)
  apply hId.of_isPullback_isCocartesianFibration (fiberComma_isPullback P p i x).flip
  have h (z : Δ[0] ⟶ E) (hz : (x ≫ fiberIn p i) ≫ p = z) :
      IsCocartesianFibration (commaToBase P p (x ≫ fiberIn p i) hz) := by
    subst z
    exact selectedCommaCocartesian P hp₀ preserves _
  exact h _ (fiberPoint_base p i x)

private abbrev pullbackProperty {X T : SSet.{u}} (P : ObjectProperty X.HomotopyCategory)
    (f : T ⟶ X) : ObjectProperty T.HomotopyCategory :=
  P.inverseImage (SSet.mapHomotopyCategory f)

/-- The selected vertices of the pullback give the ordinary preimage of the full subcategory. -/
private theorem fullSubcategoryPreimage {X T : SSet.{u}} (P : ObjectProperty X.HomotopyCategory)
    (f : T ⟶ X) : fullSubcategory T (pullbackProperty P f) = (fullSubcategory X P).preimage f := by
  ext d a
  change _ ↔ f.app d a ∈ (fullSubcategory X P).obj d
  simp only [mem_fullSubcategory_obj, pullbackProperty, ObjectProperty.prop_inverseImage_iff,
    SSet.mapHomotopyCategory_obj_mk, NatTrans.naturality_apply]

private theorem selectedPullback {X S T : SSet.{u}} {p : X ⟶ S}
    (P : ObjectProperty X.HomotopyCategory) (σ : T ⟶ S) :
    let Pσ := pullbackProperty P (pullback.snd σ p)
    ∃ k, IsPullback k (selectedIn Pσ ≫ pullback.fst σ p) (selectedIn P ≫ p) σ ∧
      k ≫ selectedIn P = selectedIn Pσ ≫ pullback.snd σ p := by
  let f := pullback.snd σ p
  let e := Subcomplex.eqToIso (fullSubcategoryPreimage P f)
  let k := e.hom ≫ (fullSubcategory X P).fromPreimage f
  have square : IsPullback k (selectedIn (pullbackProperty P f)) (selectedIn P) f := by
    refine ((fullSubcategory X P).isPullback_fromPreimage f).of_iso'
      e (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp [k]) ?_ (by simp) (by simp)
    simp [e, Subcomplex.eqToIso]
  exact ⟨k, square.paste_vert (IsPullback.of_hasPullback σ p).flip, square.w⟩

/-- The actual comma indexed by a simplex fiber is cofinal after base change along that simplex. -/
private theorem simplexFiberCommaIsCofinal {X S : SSet.{u}} {p : X ⟶ S} (hp : InnerFibration p)
    (P : ObjectProperty X.HomotopyCategory) (hp₀ : IsCocartesianFibration (selectedIn P ≫ p))
    (preserves : ∀ e, IsCocartesianEdge (selectedIn P ≫ p) e →
      IsCocartesianEdge p (e ≫ selectedIn P))
    {n : ℕ} (σ : Δ[n] ⟶ S) (i : (Δ[n] : SSet.{u}) _⦋0⦌)
    (x : Δ[0] ⟶ Fiber (pullback.fst σ p) i) :
    IsCofinal (fiberCommaIn (pullbackProperty P (pullback.snd σ p)) (pullback.fst σ p) i x) := by
  have pb := (IsPullback.of_hasPullback σ p).flip
  let : InnerFibration (pullback.fst σ p) := ⟨innerFibrations.of_isPullback pb hp.mem⟩
  obtain ⟨k, hk, hw⟩ := selectedPullback P σ
  apply fiberCommaIsCofinal _ (isCocartesianFibration_of_isPullback hk hp₀) _ i x
  intro e he
  apply HigherToposTheory.isCocartesianEdge_of_isPullback pb
  rw [Category.assoc, ← hw, ← Category.assoc]
  exact preserves _ ((CocartesianSliceExponentials.isCocartesianEdge_iff_of_isPullback hp₀ hk e).1 he)

private theorem vertexInOwnFiber {C E : SSet.{u}} (p : C ⟶ E) (x : C _⦋0⦌) :
    ∃ z : (Fiber p (p.app (op ⦋0⦌) x)) _⦋0⦌, (fiberIn p _).app (op ⦋0⦌) z = x := by
  let a := SSet.yonedaEquiv.symm x
  have ha : a ≫ p = (𝟙 (Δ[0] : SSet.{u})) ≫ FiberwiseLeftKanExtension.point (p.app (op ⦋0⦌) x) := by
    apply SSet.yonedaEquiv.injective
    rw [Category.id_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
  refine ⟨SSet.yonedaEquiv (pullback.lift a (𝟙 _) ha), ?_⟩
  rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]

private theorem relativeKanAtFiberIff {C E Y Z : SSet.{u}} [Y.Quasicategory] [Z.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory) (p : C ⟶ E) (q : Y ⟶ Z) [InnerFibration q]
    (F : C ⟶ Y) (i : E _⦋0⦌) (x : (Fiber p i) _⦋0⦌)
    (hc : IsCofinal (fiberCommaIn P p i (SSet.yonedaEquiv.symm x))) :
    IsRelativeLeftKanExtensionAt P q F ((fiberIn p i).app (op ⦋0⦌) x) ↔
      IsRelativeLeftKanExtensionAt (fiberProperty P p i) q (fiberIn p i ≫ F) x := by
  let s := SSet.yonedaEquiv.symm x
  have hs : SSet.yonedaEquiv.symm ((fiberIn p i).app (op ⦋0⦌) x) = s ≫ fiberIn p i := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have h := trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_isCofinal
    q hc (linkEvaluation (selectedIn P) (s ≫ fiberIn p i) ≫ F)
  rw [fiberCommaIn_evaluation_assoc] at h
  change HigherToposTheory.IsRelativeColimitDiagram q
      (linkEvaluation (selectedIn P) (SSet.yonedaEquiv.symm ((fiberIn p i).app (op ⦋0⦌) x)) ≫ F) ↔
    HigherToposTheory.IsRelativeColimitDiagram q
      (linkEvaluation (selectedIn (fiberProperty P p i)) s ≫ fiberIn p i ≫ F)
  rw [hs]
  exact h

/-- Assertion (a) on p. 418, with the diagram on the strict simplex pullback. -/
private theorem simplexRelativeKanIffFibers {X S Y Z : SSet.{u}} [Y.Quasicategory] [Z.Quasicategory]
    {p : X ⟶ S} (hp : InnerFibration p) (P : ObjectProperty X.HomotopyCategory)
    (hp₀ : IsCocartesianFibration (selectedIn P ≫ p))
    (preserves : ∀ e, IsCocartesianEdge (selectedIn P ≫ p) e →
      IsCocartesianEdge p (e ≫ selectedIn P))
    {n : ℕ} (σ : Δ[n] ⟶ S) (q : Y ⟶ Z) [InnerFibration q] (F : pullback σ p ⟶ Y) :
    let Pσ := pullbackProperty P (pullback.snd σ p)
    let r := pullback.fst σ p
    (∀ x, IsRelativeLeftKanExtensionAt Pσ q F x) ↔
      ∀ i x, IsRelativeLeftKanExtensionAt (fiberProperty Pσ r i) q (fiberIn r i ≫ F) x := by
  intro Pσ r
  have h i x := relativeKanAtFiberIff Pσ r q F i x
    (simplexFiberCommaIsCofinal hp P hp₀ preserves σ i (SSet.yonedaEquiv.symm x))
  refine ⟨fun H i x ↦ (h i x).1 (H _), fun H x ↦ ?_⟩
  obtain ⟨z, hz⟩ := vertexInOwnFiber r x
  rw [← hz]
  exact (h _ z).2 (H _ z)

/-- Extend a relative colimit cone across the monomorphic cofinal comparison,
keeping both the larger diagram and the prescribed cone in the base. -/
private theorem extendRelativeCone {A B Y Z : SSet.{u}} [Y.Quasicategory] [Z.Quasicategory]
    {j : A ⟶ B} [Mono j] (hj : IsCofinal j) (q : Y ⟶ Z) [InnerFibration q]
    (F : B ⟶ Y) (G : simplicialJoin B Δ[0] ⟶ Z)
    (hG : simplicialJoinInl B Δ[0] ≫ G = F ≫ q)
    (c : simplicialJoin A Δ[0] ⟶ Y)
    (hF : simplicialJoinInl A Δ[0] ≫ c = j ≫ F)
    (hc : c ≫ q = simplicialJoinBifunctor.map (j ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ G)
    (hcol : HigherToposTheory.IsRelativeColimitDiagram q c) :
    ∃ d : simplicialJoin B Δ[0] ⟶ Y, simplicialJoinInl B Δ[0] ≫ d = F ∧
      d ≫ q = G ∧ HigherToposTheory.IsRelativeColimitDiagram q d := by
  let N := (⊥_ SSet.{u})
  let k : N ⟶ Δ[0] := initial.to _
  let W := Functor.PushoutObjObj.ofHasPushout (Functor.curry.obj simplicialJoinBifunctor.{u}) j k
  let eA := simplicialJoinRightUnitIso (initialIsInitial (C := SSet.{u})) A
  let eB := simplicialJoinRightUnitIso (initialIsInitial (C := SSet.{u})) B
  have eAh : eA.hom = simplicialJoinInl A N := simplicialJoinRightUnitIso_hom _ _
  have eBh : eB.hom = simplicialJoinInl B N := simplicialJoinRightUnitIso_hom _ _
  let s := eB.hom ≫ W.inl
  have hs : s ≫ W.ι = simplicialJoinInl B Δ[0] := by
    rw [Category.assoc, W.inl_ι, eBh]
    change simplicialJoinInl B N ≫ simplicialJoinBifunctor.map (𝟙 B ×ₘ k) = _
    rw [simplicialJoinInl_naturality, Category.id_comp]
  have po : IsPushout j (simplicialJoinInl A Δ[0]) s W.inr := by
    refine W.isPushout.of_iso' eA eB (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · rw [eAh, eBh]
      exact simplicialJoinInl_naturality j (𝟙 N)
    · rw [eAh]
      change simplicialJoinInl A N ≫ simplicialJoinBifunctor.map (𝟙 A ×ₘ k) = _
      rw [simplicialJoinInl_naturality]
      simp
    · simp [s]
    · simp
  let a := po.desc F c hF.symm
  have ha₀ : s ≫ a = F := po.inl_desc _ _ _
  have ha₁ : W.inr ≫ a = c := po.inr_desc _ _ _
  have sq : CommSq a W.ι q G := ⟨by
    apply po.hom_ext
    · rw [← Category.assoc, ha₀, ← Category.assoc, hs, hG]
    · rw [← Category.assoc, ha₁, ← Category.assoc, W.inr_ι]
      exact hc⟩
  have hW := innerAnodyneExtensions_of_isPushout_rightAnodyne_join j
    ((isCofinal_iff_isRightAnodyne_of_mono _).1 hj) k W.isPushout W.inl_ι W.inr_ι
  rw [SSet.innerAnodyneExtensions_eq_llp_rlp] at hW
  obtain ⟨l⟩ := ((hW q (inferInstance : InnerFibration q).mem).sq_hasLift sq).exists_lift
  refine ⟨l.l, ?_, l.fac_right, ?_⟩
  · rw [← hs, Category.assoc, l.fac_left, ha₀]
  · apply (trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_isCofinal
      q hj l.l).2
    have hι : W.inr ≫ W.ι = simplicialJoinBifunctor.map (j ×ₘ 𝟙 (Δ[0] : SSet.{u})) := W.inr_ι
    rw [← hι, Category.assoc, l.fac_left, ha₁]
    exact hcol

/-- Assertion (b) on p. 418, with existence over the prescribed base diagram. -/
private theorem existsSimplexRelativeKanOfFibers {X S Y Z : SSet.{u}} [Z.Quasicategory]
    {p : X ⟶ S} (hp : InnerFibration p) (P : ObjectProperty X.HomotopyCategory)
    (hp₀ : IsCocartesianFibration (selectedIn P ≫ p))
    (preserves : ∀ e, IsCocartesianEdge (selectedIn P ≫ p) e →
      IsCocartesianEdge p (e ≫ selectedIn P))
    {n : ℕ} (σ : Δ[n] ⟶ S) (q : Y ⟶ Z) (hq : SSet.categoricalFibrations q) :
    let Pσ := pullbackProperty P (pullback.snd σ p)
    let r := pullback.fst σ p
    ∀ (F₀ : (fullSubcategory (pullback σ p) Pσ : SSet.{u}) ⟶ Y) (G : pullback σ p ⟶ Z),
      F₀ ≫ q = selectedIn Pσ ≫ G →
      (∀ i, ∃ Fᵢ : Fiber r i ⟶ Y, selectedIn (fiberProperty Pσ r i) ≫ Fᵢ =
        fiberSourceIn Pσ r i ≫ F₀ ∧ Fᵢ ≫ q = fiberIn r i ≫ G ∧
        ∀ x, IsRelativeLeftKanExtensionAt (fiberProperty Pσ r i) q Fᵢ x) →
      ∃ F, IsPointwiseRelativeLeftKanExtension Pσ F₀ q G F := by
  intro Pσ r F₀ G hFG hFibers
  let : InnerFibration r := ⟨innerFibrations.of_isPullback (IsPullback.of_hasPullback σ p).flip hp.mem⟩
  let : (pullback σ p).Quasicategory := quasicategory_of_innerFibration r
  let : InnerFibration q :=
    ((SSet.quasicategoryIsofibrations_iff q).1 (SSet.categoricalFibrations_le_quasicategoryIsofibrations q hq)).1
  let : Y.Quasicategory := quasicategory_of_innerFibration q
  apply (exists_pointwiseRelativeLeftKanExtension_iff Pσ F₀ q G hq hFG).2
  intro v
  let i := r.app (op ⦋0⦌) v
  obtain ⟨x, hx⟩ := vertexInOwnFiber r v
  obtain ⟨Fᵢ, hFᵢ, hGᵢ, hKanᵢ⟩ := hFibers i
  rw [← hx]
  let u := SSet.yonedaEquiv.symm x
  have hv : SSet.yonedaEquiv.symm ((fiberIn r i).app (op ⦋0⦌) x) = u ≫ fiberIn r i := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  let j := fiberCommaIn Pσ r i u
  let f := linkProjection (selectedIn Pσ) (u ≫ fiberIn r i) ≫ F₀
  let g := linkEvaluation (selectedIn Pσ) (u ≫ fiberIn r i) ≫ G
  let c := inducedCommaCone (fiberProperty Pσ r i) Fᵢ x
  have hg : simplicialJoinInl _ Δ[0] ≫ g = f ≫ q := by
    dsimp only [g, f]
    rw [← Category.assoc, linkEvaluation_inl, Category.assoc, Category.assoc, hFG]
  have hc₀ : simplicialJoinInl _ Δ[0] ≫ c = j ≫ f := by
    dsimp only [c, inducedCommaCone, j, f]
    rw [← Category.assoc, linkEvaluation_inl, Category.assoc, hFᵢ, fiberCommaIn_projection_assoc]
  have hc₁ : c ≫ q = simplicialJoinBifunctor.map (j ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ g := by
    dsimp only [c, inducedCommaCone, j, g]
    rw [Category.assoc, hGᵢ, fiberCommaIn_evaluation_assoc]
  let : Mono (actualPointOvercategoryIdentity i) := stdSimplex.isTerminalObj₀.mono_from _
  let : Mono j := (fiberComma_isPullback Pσ r i u).mono_fst_of_mono
  obtain ⟨d, hd₀, hd₁, hd⟩ := extendRelativeCone (simplexFiberCommaIsCofinal hp P hp₀ preserves σ i u)
    q f g hg c hc₀ hc₁ (hKanᵢ x)
  let w := SSet.yonedaEquiv.symm ((fiberIn r i).app (op ⦋0⦌) x)
  have h : ∃ d' : simplicialJoin (relativeLink (selectedIn Pσ) w) Δ[0] ⟶ Y,
      simplicialJoinInl _ Δ[0] ≫ d' = linkProjection (selectedIn Pσ) w ≫ F₀ ∧
        d' ≫ q = linkEvaluation (selectedIn Pσ) w ≫ G ∧
          HigherToposTheory.IsRelativeColimitDiagram q d' := by
    change w = u ≫ fiberIn r i at hv
    rw [hv]
    exact ⟨d, hd₀, hd₁, hd⟩
  obtain ⟨d', hd₀', hd₁', hd'⟩ := h
  exact ⟨d', ⟨hd₀', hd₁', (isRelativeColimitDiagram_iff_relativeColimits q d').2 hd'⟩⟩

private abbrev vertexBaseChange {X S T : SSet.{u}} (p : X ⟶ S) (σ : T ⟶ S)
    (v : Δ[0] ⟶ T) : pullback (v ≫ σ) p ⟶ pullback σ p :=
  pullback.map (v ≫ σ) p σ p v (𝟙 _) (𝟙 _) (by simp) (by simp)

private theorem representedFiberPullback {X S T : SSet.{u}} (p : X ⟶ S) (σ : T ⟶ S)
    (i : T _⦋0⦌) :
    IsPullback (pullback.snd (pullback.fst σ p) (FiberwiseLeftKanExtension.point i))
      (fiberIn (pullback.fst σ p) i ≫ pullback.snd σ p)
      (FiberwiseLeftKanExtension.point i ≫ σ) p :=
  ((IsPullback.of_hasPullback _ _).paste_horiz (IsPullback.of_hasPullback σ p).flip).flip

private theorem representedFiberComparison {X S T : SSet.{u}} (p : X ⟶ S) (σ : T ⟶ S)
    (i : T _⦋0⦌) :
    (representedFiberPullback p σ i).isoPullback.hom ≫
      vertexBaseChange p σ (FiberwiseLeftKanExtension.point i) = fiberIn (pullback.fst σ p) i := by
  apply pullback.hom_ext
  · rw [Category.assoc, vertexBaseChange, pullback.map, pullback.lift_fst,
      ← Category.assoc, IsPullback.isoPullback_hom_fst]
    exact pullback.condition.symm
  · rw [Category.assoc, vertexBaseChange, pullback.map, pullback.lift_snd,
      Category.comp_id, IsPullback.isoPullback_hom_snd]

private theorem pullbackProperty_comp {A B C : SSet.{u}} (P : ObjectProperty C.HomotopyCategory)
    (f : A ⟶ B) (g : B ⟶ C) :
    pullbackProperty (pullbackProperty P g) f = pullbackProperty P (f ≫ g) := by
  funext a
  obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective a
  change P ((mapHomotopyCategory g).obj ((mapHomotopyCategory f).obj (HomotopyCategory.mk x))) =
    P ((mapHomotopyCategory (f ≫ g)).obj (HomotopyCategory.mk x))
  simp only [SSet.mapHomotopyCategory_obj_mk, NatTrans.comp_app_apply]

private theorem relativeKanIffReindexIso {A B Y Z : SSet.{u}}
    [A.Quasicategory] [B.Quasicategory] [Y.Quasicategory] [Z.Quasicategory]
    (e : A ≅ B) (P : ObjectProperty B.HomotopyCategory) (q : Y ⟶ Z) [InnerFibration q]
    (F : B ⟶ Y) :
    (∀ x, IsRelativeLeftKanExtensionAt (pullbackProperty P e.hom) q (e.hom ≫ F) x) ↔
      ∀ x, IsRelativeLeftKanExtensionAt P q F x := by
  let k := (fullSubcategory B P).fromPreimage e.hom
  let : IsIso k := ((fullSubcategory B P).isPullback_fromPreimage e.hom).isIso_fst_of_isIso
  let e₀ := Subcomplex.eqToIso (fullSubcategoryPreimage P e.hom) ≪≫ asIso k
  have hw : selectedIn (pullbackProperty P e.hom) ≫ e.hom = e₀.hom ≫ selectedIn P := by
    simp only [e₀, Iso.trans_hom, asIso_hom, Category.assoc, k, Subcomplex.fromPreimage_ι]
    rw [← Category.assoc, show (Subcomplex.eqToIso (fullSubcategoryPreimage P e.hom)).hom ≫
      ((fullSubcategory B P).preimage e.hom).ι = selectedIn (pullbackProperty P e.hom) by
        simp [Subcomplex.eqToIso]]
  have h := PointwiseKanExtension.isPointwiseRelativeLeftKanExtension_iff_of_categoricalEquivalences
    (p := q) (p' := q) (d := 𝟙 Y) (e := 𝟙 Z)
    hw (show (e.hom ≫ F) ≫ 𝟙 Y = e.hom ≫ F by simp)
    (by simp) (SSet.categoricalEquivalences.of_isIso e₀.hom)
    (SSet.categoricalEquivalences.of_isIso e.hom) (MorphismProperty.id_mem _ _)
    (MorphismProperty.id_mem _ _)
  exact (isPointwiseRelativeLeftKanExtension_iff_forall rfl rfl).symm.trans
    (h.trans (isPointwiseRelativeLeftKanExtension_iff_forall rfl rfl))

/-- The strict-fiber predicate tests the same diagram as the vertex pullback in HASpec. -/
private theorem relativeKanIffRepresentedFiber {X S Y Z : SSet.{u}} [Y.Quasicategory] [Z.Quasicategory]
    {p : X ⟶ S} (hp : InnerFibration p) (P : ObjectProperty X.HomotopyCategory)
    {n : ℕ} (σ : Δ[n] ⟶ S) (q : Y ⟶ Z) [InnerFibration q]
    (F : pullback σ p ⟶ Y) (i : (Δ[n] : SSet.{u}) _⦋0⦌) :
    let v := FiberwiseLeftKanExtension.point i
    let Pσ := pullbackProperty P (pullback.snd σ p)
    let r := pullback.fst σ p
    (∀ x, IsRelativeLeftKanExtensionAt (fiberProperty Pσ r i) q (fiberIn r i ≫ F) x) ↔
      ∀ x, IsRelativeLeftKanExtensionAt (pullbackProperty P (pullback.snd (v ≫ σ) p)) q
        (vertexBaseChange p σ v ≫ F) x := by
  intro v Pσ r
  let pb := representedFiberPullback p σ i
  let e := pb.isoPullback
  let : InnerFibration (pullback.fst (v ≫ σ) p) :=
    ⟨innerFibrations.of_isPullback (IsPullback.of_hasPullback _ _).flip hp.mem⟩
  let : (pullback (v ≫ σ) p).Quasicategory := quasicategory_of_innerFibration (pullback.fst _ _)
  let : InnerFibration (pullback.snd r v) :=
    ⟨innerFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      (innerFibrations.of_isPullback (IsPullback.of_hasPullback σ p).flip hp.mem)⟩
  let : (Fiber r i).Quasicategory := quasicategory_of_innerFibration (pullback.snd r v)
  have hP : pullbackProperty (pullbackProperty P (pullback.snd (v ≫ σ) p)) e.hom =
      fiberProperty Pσ r i := by
    rw [pullbackProperty_comp, show e.hom ≫ pullback.snd (v ≫ σ) p =
      fiberIn r i ≫ pullback.snd σ p from pb.isoPullback_hom_snd, ← pullbackProperty_comp]
    rfl
  have he : e.hom ≫ vertexBaseChange p σ v = fiberIn r i := representedFiberComparison p σ i
  simpa only [hP, ← Category.assoc, he] using
    (relativeKanIffReindexIso e (pullbackProperty P (pullback.snd (v ≫ σ) p)) q
      (vertexBaseChange p σ v ≫ F))

section CellInduction

open MonoidalCategory MonoidalClosed MorphismProperty
open CartesianMonoidalCategory (fst snd whiskerRight_snd)
open HigherAlgebra.Quasicategory (fiberwiseDiagrams)
open HigherAlgebra.Quasicategory.fiberwiseDiagrams (ι proj uncurry_comp exists_lift)
open LeanFormalizations.Quasicategories
  (sectionSpace sectionSpaceHomEquiv sectionSpaceHomEquiv_comp_parameter
   sectionSpaceHomEquiv_comp_restriction sectionSpaceRestriction)

private def fiberwiseRestriction {X Y U V : SSet.{u}} (p : X ⟶ Y) (j : U ⟶ V) :
    fiberwiseDiagrams V p ⟶ fiberwiseDiagrams U p :=
  pullback.lift (ι V p ≫ (pre j).app X) (proj V p) (by
    rw [Category.assoc, ← (pre j).naturality p, ← Category.assoc, pullback.condition,
      Category.assoc, curry_pre_app, whiskerRight_snd])

private theorem fiberwiseRestriction_proj {X Y U V : SSet.{u}} (p : X ⟶ Y) (j : U ⟶ V) :
    fiberwiseRestriction p j ≫ proj U p = proj V p :=
  pullback.lift_snd _ _ _

private theorem fiberwiseRestriction_ι {X Y U V : SSet.{u}} (p : X ⟶ Y) (j : U ⟶ V) :
    fiberwiseRestriction p j ≫ ι U p = ι V p ≫ (pre j).app X :=
  pullback.lift_fst _ _ _

private theorem fiberwiseDiagramHomExt {X Y T K : SSet.{u}} {p : X ⟶ Y}
    {g h : T ⟶ fiberwiseDiagrams K p} (hp : g ≫ proj K p = h ≫ proj K p)
    (hι : uncurry (g ≫ ι K p) = uncurry (h ≫ ι K p)) : g = h :=
  pullback.hom_ext (uncurry_injective hι) hp

private def diagramFamilyEquiv {X Y T K : SSet.{u}} (p : X ⟶ Y) (b : T ⟶ Y) :
    {g : T ⟶ fiberwiseDiagrams K p // g ≫ proj K p = b} ≃ (K ⟶ sectionSpace p b) :=
  (Equiv.ofBijective (fun g : {g : T ⟶ fiberwiseDiagrams K p // g ≫ proj K p = b} ↦
    (⟨(β_ T K).hom ≫ uncurry (g.val ≫ ι K p), by
      rw [Category.assoc, uncurry_comp, g.property, CartesianMonoidalCategory.braiding_hom_snd_assoc]⟩ :
      {F : T ⊗ K ⟶ X // F ≫ p = fst T K ≫ b})) (by
    constructor
    · intro g h H
      apply Subtype.ext
      apply fiberwiseDiagramHomExt (g.property.trans h.property.symm)
      exact (cancel_epi (β_ T K).hom).1 (congrArg Subtype.val H)
    · intro F
      obtain ⟨g, hι, hp⟩ := exists_lift ((β_ T K).inv ≫ F.val) b (by
        rw [Category.assoc, F.property, CartesianMonoidalCategory.braiding_inv_fst_assoc])
      refine ⟨⟨g, hp⟩, Subtype.ext ?_⟩
      change (β_ T K).hom ≫ uncurry (g ≫ ι K p) = F.val
      rw [hι, uncurry_curry, Iso.hom_inv_id_assoc])).trans (sectionSpaceHomEquiv p b K).symm

private theorem diagramFamilyEquiv_eval {X Y T K : SSet.{u}} (p : X ⟶ Y) (b : T ⟶ Y)
    (g : {g : T ⟶ fiberwiseDiagrams K p // g ≫ proj K p = b}) :
    (sectionSpaceHomEquiv p b K (diagramFamilyEquiv p b g)).val =
      (β_ T K).hom ≫ uncurry (g.val ≫ ι K p) := by
  simp only [diagramFamilyEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

private theorem diagramFamilyEquiv_precomp {X Y T K L : SSet.{u}} (p : X ⟶ Y) (b : T ⟶ Y)
    (j : K ⟶ L) (g : {g : T ⟶ fiberwiseDiagrams L p // g ≫ proj L p = b}) :
    diagramFamilyEquiv p b ⟨g.val ≫ fiberwiseRestriction p j,
      by rw [Category.assoc, fiberwiseRestriction_proj, g.property]⟩ =
      j ≫ diagramFamilyEquiv p b g := by
  apply (sectionSpaceHomEquiv p b K).injective
  apply Subtype.ext
  rw [diagramFamilyEquiv_eval, sectionSpaceHomEquiv_comp_parameter, diagramFamilyEquiv_eval]
  rw [Category.assoc, fiberwiseRestriction_ι, ← Category.assoc g.val, uncurry_pre_app,
    BraidedCategory.braiding_naturality_right_assoc]

private theorem diagramFamilyEquiv_shape {X Y A T K : SSet.{u}} (p : X ⟶ Y) (b : T ⟶ Y)
    (k : A ⟶ T) (g : {g : T ⟶ fiberwiseDiagrams K p // g ≫ proj K p = b}) :
    diagramFamilyEquiv p (k ≫ b) ⟨k ≫ g.val, by rw [Category.assoc, g.property]⟩ =
      diagramFamilyEquiv p b g ≫ sectionSpaceRestriction k p b := by
  apply (sectionSpaceHomEquiv p (k ≫ b) K).injective
  apply Subtype.ext
  rw [diagramFamilyEquiv_eval, sectionSpaceHomEquiv_comp_restriction, diagramFamilyEquiv_eval]
  rw [Category.assoc, uncurry_natural_left, BraidedCategory.braiding_naturality_left_assoc]

private theorem fiberwiseRestrictionLiftIff {X Y U V A T : SSet.{u}}
    (p : X ⟶ Y) (j : U ⟶ V) (k : A ⟶ T) :
    HasLiftingProperty k (fiberwiseRestriction p j) ↔
      ∀ b : T ⟶ Y, HasLiftingProperty j (sectionSpaceRestriction k p b) := by
  constructor
  · intro hk b
    constructor
    intro a c sq
    let g := (diagramFamilyEquiv p (k ≫ b)).symm c
    let h := (diagramFamilyEquiv p b).symm a
    have heq :
        (⟨g.val ≫ fiberwiseRestriction p j, by rw [Category.assoc, fiberwiseRestriction_proj, g.property]⟩ :
          {f : A ⟶ fiberwiseDiagrams U p // f ≫ proj U p = k ≫ b}) =
        ⟨k ≫ h.val, by rw [Category.assoc, h.property]⟩ := by
      apply (diagramFamilyEquiv p (k ≫ b)).injective
      rw [diagramFamilyEquiv_precomp, diagramFamilyEquiv_shape]
      simpa only [g, h, Equiv.apply_symm_apply] using sq.w.symm
    let dsq : CommSq g.val k (fiberwiseRestriction p j) h.val := ⟨congrArg Subtype.val heq⟩
    obtain ⟨l⟩ := (hk.sq_hasLift dsq).exists_lift
    let m : {f : T ⟶ fiberwiseDiagrams V p // f ≫ proj V p = b} :=
      ⟨l.l, (congrArg (l.l ≫ ·) (fiberwiseRestriction_proj p j).symm).trans
        ((Category.assoc _ _ _).symm.trans (l.fac_right.symm ▸ h.property))⟩
    refine CommSq.HasLift.mk' ⟨diagramFamilyEquiv p b m, ?_, ?_⟩
    · rw [← diagramFamilyEquiv_precomp]
      exact (congrArg (diagramFamilyEquiv p b) (Subtype.ext l.fac_right)).trans
        (Equiv.apply_symm_apply _ a)
    · rw [← diagramFamilyEquiv_shape]
      exact (congrArg (diagramFamilyEquiv p (k ≫ b)) (Subtype.ext l.fac_left)).trans
        (Equiv.apply_symm_apply _ c)
  · intro hj
    constructor
    intro a c sq
    let b := c ≫ proj U p
    have ha : a ≫ proj V p = k ≫ b := by
      rw [← fiberwiseRestriction_proj p j, ← Category.assoc, sq.w, Category.assoc]
    let g : {f : A ⟶ fiberwiseDiagrams V p // f ≫ proj V p = k ≫ b} := ⟨a, ha⟩
    let h : {f : T ⟶ fiberwiseDiagrams U p // f ≫ proj U p = b} := ⟨c, rfl⟩
    have dsq : CommSq (diagramFamilyEquiv p b h) j (sectionSpaceRestriction k p b)
        (diagramFamilyEquiv p (k ≫ b) g) := ⟨by
      rw [← diagramFamilyEquiv_shape, ← diagramFamilyEquiv_precomp]
      exact congrArg (diagramFamilyEquiv p (k ≫ b)) (Subtype.ext sq.w.symm)⟩
    obtain ⟨l⟩ := ((hj b).sq_hasLift dsq).exists_lift
    let m := (diagramFamilyEquiv p b).symm l.l
    refine CommSq.HasLift.mk' ⟨m.val, ?_, ?_⟩
    · have hm : (⟨k ≫ m.val, by rw [Category.assoc, m.property]⟩ :
          {f : A ⟶ fiberwiseDiagrams V p // f ≫ proj V p = k ≫ b}) = g := by
        apply (diagramFamilyEquiv p (k ≫ b)).injective
        rw [diagramFamilyEquiv_shape]
        simpa only [m, Equiv.apply_symm_apply] using l.fac_right
      exact congrArg Subtype.val hm
    · have hm : (⟨m.val ≫ fiberwiseRestriction p j,
          by rw [Category.assoc, fiberwiseRestriction_proj, m.property]⟩ :
          {f : T ⟶ fiberwiseDiagrams U p // f ≫ proj U p = b}) = h := by
        apply (diagramFamilyEquiv p b).injective
        rw [diagramFamilyEquiv_precomp]
        simpa only [m, Equiv.apply_symm_apply] using l.fac_left
      exact congrArg Subtype.val hm

private theorem liftEmptyFromCells {T X Y : SSet.{u}} (p : X ⟶ Y)
    (h : ∀ c : (SSet.relativeCellComplex T).Cells, HasLiftingProperty (boundary c.j).ι p) :
    HasLiftingProperty ((⊥ : T.Subcomplex).ι) p := by
  let J := (MorphismProperty.ofHoms (fun _ : Unit ↦ p)).llp
  have hcell := (SSet.relativeCellComplex T).transfiniteCompositionOfShape' (I := J) (by
    intro c
    rintro _ _ _ ⟨⟨⟩⟩
    exact h c)
  have hc : J ((⊥ : T.Subcomplex).ι) :=
    J.transfiniteCompositionsOfShape_le ℕ _ ⟨hcell.ofLE (pushouts_le_iff.mpr (coproducts_le_iff.mpr le_rfl))⟩
  exact hc p (MorphismProperty.ofHoms.mk ())

private theorem boundarySectionsTrivial {X Y : SSet.{u}} (p : X ⟶ Y) (n : ℕ)
    (b : (∂Δ[n] : SSet.{u}) ⟶ Y)
    (h : ∀ m < n, ∀ c : Δ[m] ⟶ Y,
      trivialKanFibrations (sectionSpaceRestriction (boundary m).ι p c)) :
    trivialKanFibrations (stdSimplex.isTerminalObj₀.from (sectionSpace p b)) := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  intro U V j hj
  constructor
  intro a c _
  let T := (∂Δ[n] : SSet.{u})
  let k := (⊥ : T.Subcomplex).ι
  have hk : HasLiftingProperty k (fiberwiseRestriction p j) := by
    apply liftEmptyFromCells
    intro cell
    apply (fiberwiseRestrictionLiftIff p j _).2
    intro c
    have hlt : cell.j < n := T.dim_lt_of_nonDegenerate ⟨cell.k.simplex, cell.k.nonDegenerate⟩ n
    have hp := h cell.j hlt c
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at hp
    exact hp _ hj
  let init (K : SSet.{u}) := (Subcomplex.isInitialBot (X := T)).isInitialObj (tensorRight K)
  let c₀ : V ⟶ sectionSpace p (k ≫ b) :=
    (sectionSpaceHomEquiv p (k ≫ b) V).symm ⟨(init V).to _, (init V).hom_ext _ _⟩
  have sq' : CommSq a j (sectionSpaceRestriction k p b) c₀ := ⟨by
    apply (sectionSpaceHomEquiv p (k ≫ b) U).injective
    exact Subtype.ext ((init U).hom_ext _ _)⟩
  obtain ⟨l⟩ := (((fiberwiseRestrictionLiftIff p j k).1 hk b).sq_hasLift sq').exists_lift
  exact CommSq.HasLift.mk' ⟨l.l, l.fac_left, stdSimplex.isTerminalObj₀.hom_ext _ _⟩

/-- The dimension induction from the proof of HA 3.4.2.2, at a fixed diagram.
The categorical fibration hypothesis only concerns restriction of sections. -/
private theorem trivialKanOfSimplexSections {X Y : SSet.{u}} (p : X ⟶ Y)
    (hSimplex : ∀ (n : ℕ) (b : Δ[n] ⟶ Y),
      trivialKanFibrations (stdSimplex.isTerminalObj₀.from (sectionSpace p b)))
    (hCategorical : ∀ (n : ℕ) (b : Δ[n] ⟶ Y),
      SSet.categoricalFibrations (sectionSpaceRestriction (boundary n).ι p b)) :
    trivialKanFibrations p := by
  have hBoundary : ∀ (n : ℕ) (b : Δ[n] ⟶ Y),
      trivialKanFibrations (sectionSpaceRestriction (boundary n).ι p b) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro b
      let r := sectionSpaceRestriction (boundary n).ι p b
      let s := stdSimplex.isTerminalObj₀.from (sectionSpace p ((boundary n).ι ≫ b))
      have hs := boundarySectionsTrivial p n ((boundary n).ι ≫ b) (fun m hm c ↦ ih m hm c)
      have ht := hSimplex n b
      rw [trivialKanFibrations_eq_rlp_monomorphisms,
        ← SSet.categoricalFibrations_inf_categoricalEquivalences] at hs ht ⊢
      refine ⟨hCategorical n b, SSet.categoricalEquivalences.of_postcomp r s hs.2 ?_⟩
      rw [stdSimplex.isTerminalObj₀.hom_ext (r ≫ s) (stdSimplex.isTerminalObj₀.from (sectionSpace p b))]
      exact ht.2
  apply (trivialKanFibrations_iff p).2
  intro n
  constructor
  intro a b sq
  let v := (PointwiseKanExtension.strictSectionVertexEquiv p ((boundary n).ι ≫ b)).symm ⟨a, sq.w⟩
  obtain ⟨w, hw⟩ := trivialKanFibrations_surjective_app (hBoundary n b) (op ⦋0⦌) v
  let l := PointwiseKanExtension.strictSectionVertexEquiv p b w
  refine CommSq.HasLift.mk' ⟨l.val, ?_, l.property⟩
  have hv := congrArg
    (fun z ↦ (PointwiseKanExtension.strictSectionVertexEquiv p ((boundary n).ι ≫ b) z).val) hw
  rw [PointwiseKanExtension.strictSectionVertexEquiv_restriction, show
    PointwiseKanExtension.strictSectionVertexEquiv p ((boundary n).ι ≫ b) v = ⟨a, sq.w⟩ from
      Equiv.apply_symm_apply _ _] at hv
  exact hv


end CellInduction

section RepresentedFamilies

open MonoidalCategory CartesianMonoidalCategory

private def shapeChange {X S T A : SSet.{u}} (p : X ⟶ S) {σ : T ⟶ S} {π : A ⟶ S}
    (f : T ⟶ A) (h : f ≫ π = σ) : pullback σ p ⟶ pullback π p :=
  pullback.map σ p π p f (𝟙 _) (𝟙 _) (by simp [h]) (by simp)

@[reassoc (attr := simp)]
private theorem shapeChange_fst {X S T A : SSet.{u}} (p : X ⟶ S) {σ : T ⟶ S} {π : A ⟶ S}
    (f : T ⟶ A) (h : f ≫ π = σ) : shapeChange p f h ≫ pullback.fst π p = pullback.fst σ p ≫ f :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
private theorem shapeChange_snd {X S T A : SSet.{u}} (p : X ⟶ S) {σ : T ⟶ S} {π : A ⟶ S}
    (f : T ⟶ A) (h : f ≫ π = σ) : shapeChange p f h ≫ pullback.snd π p = pullback.snd σ p := by
  rw [shapeChange, pullback.map, pullback.lift_snd, Category.comp_id]

private theorem shapeChange_comp {X S T A B : SSet.{u}} (p : X ⟶ S)
    {σ : T ⟶ S} {π : A ⟶ S} {τ : B ⟶ S}
    (f : T ⟶ A) (g : A ⟶ B) (hf : f ≫ π = σ) (hg : g ≫ τ = π) :
    shapeChange p f hf ≫ shapeChange p g hg = shapeChange p (f ≫ g) (by rwa [Category.assoc, hg]) := by
  apply pullback.hom_ext <;> simp [Category.assoc]

private def sourceChange {X₀ X S T : SSet.{u}} (δ : X₀ ⟶ X) (p : X ⟶ S)
    (σ : T ⟶ S) : pullback σ (δ ≫ p) ⟶ pullback σ p :=
  pullback.map σ (δ ≫ p) σ p (𝟙 _) δ (𝟙 _) (by simp) (by simp)

@[reassoc (attr := simp)]
private theorem sourceChange_fst {X₀ X S T : SSet.{u}} (δ : X₀ ⟶ X) (p : X ⟶ S)
    (σ : T ⟶ S) : sourceChange δ p σ ≫ pullback.fst σ p = pullback.fst σ (δ ≫ p) := by
  rw [sourceChange, pullback.map, pullback.lift_fst, Category.comp_id]

@[reassoc (attr := simp)]
private theorem sourceChange_snd {X₀ X S T : SSet.{u}} (δ : X₀ ⟶ X) (p : X ⟶ S)
    (σ : T ⟶ S) : sourceChange δ p σ ≫ pullback.snd σ p = pullback.snd σ (δ ≫ p) ≫ δ :=
  pullback.lift_snd _ _ _

private theorem sourceChange_natural {X₀ X S T A : SSet.{u}} (δ : X₀ ⟶ X) (p : X ⟶ S)
    {σ : T ⟶ S} {π : A ⟶ S} (f : T ⟶ A) (h : f ≫ π = σ) :
    sourceChange δ p σ ≫ shapeChange p f h =
      shapeChange (δ ≫ p) f h ≫ sourceChange δ p π := by
  apply pullback.hom_ext <;> simp [Category.assoc]

private def parameterPullbackIso {X S T : SSet.{u}} (σ : T ⟶ S) (p : X ⟶ S) (K : SSet.{u}) :
    pullback σ p ⊗ K ≅ pullback (fst T K ≫ σ) p where
  hom := pullback.lift (lift (fst _ K ≫ pullback.fst σ p) (snd _ K))
    (fst _ K ≫ pullback.snd σ p) (by rw [lift_fst_assoc, Category.assoc, pullback.condition, Category.assoc])
  inv := lift
    (pullback.lift (pullback.fst _ _ ≫ fst T K) (pullback.snd _ _) (by
      rw [Category.assoc, pullback.condition]))
    (pullback.fst _ _ ≫ snd T K)
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · apply pullback.hom_ext <;> simp
    · simp
  inv_hom_id := by
    apply pullback.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> simp
    · simp

@[reassoc (attr := simp)]
private theorem parameterPullbackIso_hom_fst {X S T : SSet.{u}} (σ : T ⟶ S)
    (p : X ⟶ S) (K : SSet.{u}) :
    (parameterPullbackIso σ p K).hom ≫ pullback.fst (fst T K ≫ σ) p =
      lift (fst _ K ≫ pullback.fst σ p) (snd _ K) := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
private theorem parameterPullbackIso_hom_snd {X S T : SSet.{u}} (σ : T ⟶ S)
    (p : X ⟶ S) (K : SSet.{u}) :
    (parameterPullbackIso σ p K).hom ≫ pullback.snd (fst T K ≫ σ) p =
      fst _ K ≫ pullback.snd σ p := pullback.lift_snd _ _ _

private theorem parameterPullbackIso_parameter {X S T U V : SSet.{u}} (σ : T ⟶ S)
    (p : X ⟶ S) (j : U ⟶ V) :
    (pullback σ p ◁ j) ≫ (parameterPullbackIso σ p V).hom =
      (parameterPullbackIso σ p U).hom ≫ shapeChange p (T ◁ j) (by simp) := by
  apply pullback.hom_ext
  · apply CartesianMonoidalCategory.hom_ext <;> simp [Category.assoc]
  · simp [Category.assoc]

private theorem parameterPullbackIso_shape {X S T A : SSet.{u}} {σ : T ⟶ S}
    (p : X ⟶ S) (k : A ⟶ T) (K : SSet.{u}) :
    (shapeChange p k (σ := k ≫ σ) rfl ▷ K) ≫ (parameterPullbackIso σ p K).hom =
      (parameterPullbackIso (k ≫ σ) p K).hom ≫ shapeChange p (k ▷ K) (by simp) := by
  apply pullback.hom_ext
  · apply CartesianMonoidalCategory.hom_ext <;> simp [Category.assoc]
  · simp [Category.assoc]

private theorem parameterPullbackIso_source {X₀ X S T : SSet.{u}} (δ : X₀ ⟶ X) (p : X ⟶ S)
    (σ : T ⟶ S) (K : SSet.{u}) :
    (sourceChange δ p σ ▷ K) ≫ (parameterPullbackIso σ p K).hom =
      (parameterPullbackIso σ (δ ≫ p) K).hom ≫ sourceChange δ p (fst T K ≫ σ) := by
  apply pullback.hom_ext
  · apply CartesianMonoidalCategory.hom_ext <;> simp [Category.assoc]
  · simp [Category.assoc]

private abbrev evaluate {X S T A Y : SSet.{u}} (p : X ⟶ S) {σ : T ⟶ S} {π : A ⟶ S}
    (ev : pullback π p ⟶ Y) (f : T ⟶ A) (hf : f ≫ π = σ) : pullback σ p ⟶ Y :=
  shapeChange p f hf ≫ ev

private theorem evaluate_shape {X S T U A Y : SSet.{u}} (p : X ⟶ S) {σ : T ⟶ S} {π : A ⟶ S}
    (ev : pullback π p ⟶ Y) (f : T ⟶ A) (hf : f ≫ π = σ) (v : U ⟶ T) :
    evaluate p ev (v ≫ f) (by rw [Category.assoc, hf]) =
      shapeChange p v (σ := v ≫ σ) rfl ≫ evaluate p ev f hf := by
  have h := shapeChange_comp p v f (σ := v ≫ σ) rfl hf
  exact (congrArg (· ≫ ev) h.symm).trans (Category.assoc _ _ _)

private theorem evaluate_commaBase {X₀ X S B Y Z T : SSet.{u}} (δ : X₀ ⟶ X) (p : X ⟶ S)
    (q : Y ⟶ Z) {π : B ⟶ S}
    (ev₀ : pullback π (δ ≫ p) ⟶ Y) (ev₁ : pullback π p ⟶ Z)
    (he : ev₀ ≫ q = sourceChange δ p π ≫ ev₁)
    {σ : T ⟶ S} (f : T ⟶ B) (hf : f ≫ π = σ) :
    evaluate (δ ≫ p) ev₀ f hf ≫ q = sourceChange δ p σ ≫ evaluate p ev₁ f hf := by
  rw [Category.assoc, he, ← Category.assoc, ← sourceChange_natural, Category.assoc]

private theorem evaluate_restrict {X₀ X S A B Y T : SSet.{u}} (δ : X₀ ⟶ X) (p : X ⟶ S)
    {πA : A ⟶ S} {πB : B ⟶ S} (φ : A ⟶ B) (hφ : φ ≫ πB = πA)
    (evA : pullback πA p ⟶ Y) (evB : pullback πB (δ ≫ p) ⟶ Y)
    (he : evaluate (δ ≫ p) evB φ hφ = sourceChange δ p πA ≫ evA)
    {σ : T ⟶ S} (f : T ⟶ A) (hf : f ≫ πA = σ) :
    evaluate (δ ≫ p) evB (f ≫ φ) (by rwa [Category.assoc, hφ]) =
      sourceChange δ p σ ≫ evaluate p evA f hf := by
  subst σ
  rw [evaluate_shape (δ ≫ p) evB φ hφ f, he, ← Category.assoc, ← sourceChange_natural, Category.assoc]

private theorem evaluate_postcomp {X S A B Y Z T : SSet.{u}} (p : X ⟶ S)
    {πA : A ⟶ S} {πB : B ⟶ S} (φ : A ⟶ B) (hφ : φ ≫ πB = πA) (q : Y ⟶ Z)
    (evA : pullback πA p ⟶ Y) (evB : pullback πB p ⟶ Z)
    (he : evaluate p evB φ hφ = evA ≫ q)
    {σ : T ⟶ S} (f : T ⟶ A) (hf : f ≫ πA = σ) :
    evaluate p evB (f ≫ φ) (by rwa [Category.assoc, hφ]) = evaluate p evA f hf ≫ q := by
  subst σ
  rw [evaluate_shape p evB φ hφ f, he, Category.assoc]

private abbrev evaluateFamily {X S T K A Y : SSet.{u}} (p : X ⟶ S) {σ : T ⟶ S} {π : A ⟶ S}
    (ev : pullback π p ⟶ Y) (f : T ⊗ K ⟶ A) (hf : f ≫ π = fst T K ≫ σ) :
    pullback σ p ⊗ K ⟶ Y :=
  (parameterPullbackIso σ p K).hom ≫ evaluate p ev f hf

private theorem evaluateFamily_parameter {X S T U V A Y : SSet.{u}} (p : X ⟶ S)
    {σ : T ⟶ S} {π : A ⟶ S} (ev : pullback π p ⟶ Y) (f : T ⊗ V ⟶ A)
    (hf : f ≫ π = fst T V ≫ σ) (j : U ⟶ V) :
    evaluateFamily p ev (T ◁ j ≫ f) (σ := σ) (by rw [Category.assoc, hf, whiskerLeft_fst_assoc]) =
      (pullback σ p ◁ j) ≫ evaluateFamily p ev f hf := by
  have h₀ : (T ◁ j) ≫ fst T V ≫ σ = fst T U ≫ σ := by simp
  have h₁ := shapeChange_comp p (T ◁ j) f h₀ hf
  calc
    _ = ((parameterPullbackIso σ p U).hom ≫ shapeChange p (T ◁ j) h₀) ≫ evaluate p ev f hf := by
      simp only [evaluateFamily, evaluate, Category.assoc]
      rw [← Category.assoc (shapeChange p (T ◁ j) h₀), h₁]
    _ = _ := by rw [← parameterPullbackIso_parameter, Category.assoc]

private theorem evaluateFamily_shape {X S T U K A Y : SSet.{u}} (p : X ⟶ S)
    {σ : T ⟶ S} {π : A ⟶ S} (ev : pullback π p ⟶ Y) (f : T ⊗ K ⟶ A)
    (hf : f ≫ π = fst T K ≫ σ) (k : U ⟶ T) :
    evaluateFamily p ev (k ▷ K ≫ f) (σ := k ≫ σ) (by rw [Category.assoc, hf, whiskerRight_fst_assoc]) =
      (shapeChange p k (σ := k ≫ σ) rfl ▷ K) ≫ evaluateFamily p ev f hf := by
  have h₀ : (k ▷ K) ≫ fst T K ≫ σ = fst U K ≫ k ≫ σ := by simp
  have h₁ := shapeChange_comp p (k ▷ K) f h₀ hf
  calc
    _ = ((parameterPullbackIso (k ≫ σ) p K).hom ≫ shapeChange p (k ▷ K) h₀) ≫ evaluate p ev f hf := by
      simp only [evaluateFamily, evaluate, Category.assoc]
      rw [← Category.assoc (shapeChange p (k ▷ K) h₀), h₁]
    _ = _ := by rw [← parameterPullbackIso_shape, Category.assoc]


private theorem parameterPullbackIso_fstShape {X S T K : SSet.{u}} (p : X ⟶ S) (σ : T ⟶ S) :
    (parameterPullbackIso σ p K).hom ≫ shapeChange p (fst T K) (σ := fst T K ≫ σ) rfl =
      fst (pullback σ p) K := by
  apply pullback.hom_ext <;> simp [Category.assoc]

private theorem evaluateFamily_constant {X S T K B Y : SSet.{u}} (p : X ⟶ S) {π : B ⟶ S}
    (ev : pullback π p ⟶ Y) (b : T ⟶ B) :
    evaluateFamily p ev (fst T K ≫ b) (σ := b ≫ π) (by rw [Category.assoc]) =
      fst _ K ≫ evaluate p ev b rfl := by
  change (parameterPullbackIso (b ≫ π) p K).hom ≫ evaluate p ev _ _ = _
  rw [evaluate_shape p ev b rfl (fst T K), ← Category.assoc, parameterPullbackIso_fstShape]

private def evaluatePair {X₀ X S Y Z B T : SSet.{u}} (δ : X₀ ⟶ X) (p : X ⟶ S)
    (q : Y ⟶ Z) {π : B ⟶ S}
    (ev₀ : pullback π (δ ≫ p) ⟶ Y) (ev₁ : pullback π p ⟶ Z)
    (he : ev₀ ≫ q = sourceChange δ p π ≫ ev₁)
    (σ : T ⟶ S) (b : {b : T ⟶ B // b ≫ π = σ}) :
    { F : (pullback σ (δ ≫ p) ⟶ Y) × (pullback σ p ⟶ Z) //
      F.1 ≫ q = sourceChange δ p σ ≫ F.2 } :=
  ⟨⟨evaluate (δ ≫ p) ev₀ b.val b.property, evaluate p ev₁ b.val b.property⟩,
    evaluate_commaBase δ p q ev₀ ev₁ he b.val b.property⟩

private theorem evaluationFamilyConditionsIff {X₀ X S Y Z A B T K : SSet.{u}}
    (δ : X₀ ⟶ X) (p : X ⟶ S) (q : Y ⟶ Z)
    {πA : A ⟶ S} {πB : B ⟶ S} (φ : A ⟶ B) (hφ : φ ≫ πB = πA)
    (evA : pullback πA p ⟶ Y) (ev₀ : pullback πB (δ ≫ p) ⟶ Y) (ev₁ : pullback πB p ⟶ Z)
    (he : ev₀ ≫ q = sourceChange δ p πB ≫ ev₁)
    (hφ₀ : evaluate (δ ≫ p) ev₀ φ hφ = sourceChange δ p πA ≫ evA)
    (hφ₁ : evaluate p ev₁ φ hφ = evA ≫ q)
    (hB : ∀ (K : SSet.{u}) (σ : K ⟶ S),
      Function.Injective (evaluatePair δ p q ev₀ ev₁ he σ))
    (b : T ⟶ B) (f : T ⊗ K ⟶ A) (hf : f ≫ πA = fst T K ≫ b ≫ πB) :
    let F := evaluateFamily p evA f hf
    f ≫ φ = fst T K ≫ b ↔
      (sourceChange δ p (b ≫ πB) ▷ K) ≫ F = fst _ K ≫ evaluate (δ ≫ p) ev₀ b rfl ∧
        F ≫ q = fst _ K ≫ evaluate p ev₁ b rfl := by
  intro F
  have hfφ : (f ≫ φ) ≫ πB = fst T K ≫ b ≫ πB := by rwa [Category.assoc, hφ]
  have h₀ : (sourceChange δ p (b ≫ πB) ▷ K) ≫ F = evaluateFamily (δ ≫ p) ev₀ (f ≫ φ) hfφ := by
    change _ ≫ ((parameterPullbackIso (b ≫ πB) p K).hom ≫ evaluate p evA f hf) =
      (parameterPullbackIso (b ≫ πB) (δ ≫ p) K).hom ≫ evaluate (δ ≫ p) ev₀ (f ≫ φ) hfφ
    rw [← Category.assoc, parameterPullbackIso_source, Category.assoc]
    exact congrArg (_ ≫ ·) (evaluate_restrict δ p φ hφ evA ev₀ hφ₀ f hf).symm
  have h₁ : F ≫ q = evaluateFamily p ev₁ (f ≫ φ) hfφ := by
    dsimp only [F, evaluateFamily]
    rw [Category.assoc, evaluate_postcomp p φ hφ q evA ev₁ hφ₁ f hf]
  rw [h₀, h₁, ← evaluateFamily_constant (δ ≫ p) ev₀ b, ← evaluateFamily_constant p ev₁ b]
  constructor
  · intro h
    simp only [h, and_self]
  · rintro ⟨h₀', h₁'⟩
    have hPair := hB (T ⊗ K) (fst T K ≫ b ≫ πB) (show
        evaluatePair δ p q ev₀ ev₁ he _ ⟨f ≫ φ, hfφ⟩ =
        evaluatePair δ p q ev₀ ev₁ he _ ⟨fst T K ≫ b, Category.assoc _ _ _⟩ from
      Subtype.ext (Prod.ext ((cancel_epi (parameterPullbackIso (b ≫ πB) (δ ≫ p) K).hom).1 h₀')
        ((cancel_epi (parameterPullbackIso (b ≫ πB) p K).hom).1 h₁')))
    exact congrArg Subtype.val hPair


private theorem evaluateFamily_injective {X S Y A T K : SSet.{u}}
    (p : X ⟶ S) {π : A ⟶ S} (evA : pullback π p ⟶ Y) (σ : T ⟶ S)
    (hA : Function.Injective
      (fun f : { f : T ⊗ K ⟶ A // f ≫ π = fst T K ≫ σ } ↦ evaluate p evA f.val f.property)) :
    Function.Injective (fun f : { f : T ⊗ K ⟶ A // f ≫ π = fst T K ≫ σ } ↦
      evaluateFamily p evA f.val f.property) := by
  intro f g h
  exact hA ((cancel_epi (parameterPullbackIso σ p K).hom).1 h)

private theorem existsRepresentedFamily {X₀ X S Y Z A B T K : SSet.{u}}
    (δ : X₀ ⟶ X) (p : X ⟶ S) (q : Y ⟶ Z)
    {πA : A ⟶ S} {πB : B ⟶ S} (φ : A ⟶ B) (hφ : φ ≫ πB = πA)
    (evA : pullback πA p ⟶ Y) (ev₀ : pullback πB (δ ≫ p) ⟶ Y) (ev₁ : pullback πB p ⟶ Z)
    (he : ev₀ ≫ q = sourceChange δ p πB ≫ ev₁)
    (hφ₀ : evaluate (δ ≫ p) ev₀ φ hφ = sourceChange δ p πA ≫ evA)
    (hφ₁ : evaluate p ev₁ φ hφ = evA ≫ q)
    (hA : ∀ (K : SSet.{u}) (σ : K ⟶ S), Function.Surjective
      (fun f : { f : K ⟶ A // f ≫ πA = σ } ↦ evaluate p evA f.val f.property))
    (hB : ∀ (K : SSet.{u}) (σ : K ⟶ S),
      Function.Injective (evaluatePair δ p q ev₀ ev₁ he σ))
    (b : T ⟶ B) (F : pullback (b ≫ πB) p ⊗ K ⟶ Y)
    (h₀ : (sourceChange δ p (b ≫ πB) ▷ K) ≫ F = fst _ K ≫ evaluate (δ ≫ p) ev₀ b rfl)
    (h₁ : F ≫ q = fst _ K ≫ evaluate p ev₁ b rfl) :
    ∃ (f : T ⊗ K ⟶ A) (hf : f ≫ πA = fst T K ≫ b ≫ πB),
      f ≫ φ = fst T K ≫ b ∧ evaluateFamily p evA f hf = F := by
  obtain ⟨f, hf⟩ := hA (T ⊗ K) (fst T K ≫ b ≫ πB)
    ((parameterPullbackIso (b ≫ πB) p K).inv ≫ F)
  have hF : evaluateFamily p evA f.val f.property = F := by
    change (parameterPullbackIso (b ≫ πB) p K).hom ≫ evaluate p evA f.val f.property = F
    change evaluate p evA f.val f.property = (parameterPullbackIso (b ≫ πB) p K).inv ≫ F at hf
    rw [hf, Iso.hom_inv_id_assoc]
  refine ⟨f.val, f.property, ?_, hF⟩
  apply (evaluationFamilyConditionsIff δ p q φ hφ evA ev₀ ev₁ he hφ₀ hφ₁ hB b f.val f.property).2
  exact hF.symm ▸ ⟨h₀, h₁⟩


private theorem evaluateFamily_vertex {X S T K A Y : SSet.{u}} (p : X ⟶ S)
    {σ : T ⟶ S} {π : A ⟶ S} (ev : pullback π p ⟶ Y) (f : T ⊗ K ⟶ A)
    (hf : f ≫ π = fst T K ≫ σ) (x : (T ⊗ K) _⦋0⦌) :
    let t := (fst T K).app (op ⦋0⦌) x
    let k := (snd T K).app (op ⦋0⦌) x
    evaluate p ev ((SSet.const x : Δ[0] ⟶ T ⊗ K) ≫ f) (σ := SSet.const t ≫ σ)
        (by rw [Category.assoc, hf, ← Category.assoc, SSet.const_comp]) =
      shapeChange p (SSet.const t) (σ := SSet.const t ≫ σ) rfl ≫
        lift (𝟙 (pullback σ p)) (SSet.const k) ≫ evaluateFamily p ev f hf := by
  intro t k
  have hx : (SSet.const x : Δ[0] ⟶ T ⊗ K) ≫ fst T K ≫ σ = SSet.const t ≫ σ := by
    rw [← Category.assoc, SSet.const_comp]
  have H :
      shapeChange p (SSet.const x) hx =
        shapeChange p (SSet.const t) (σ := SSet.const t ≫ σ) rfl ≫
          lift (𝟙 (pullback σ p)) (SSet.const k) ≫ (parameterPullbackIso σ p K).hom := by
    apply pullback.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> simp [Category.assoc, t, k, SSet.const_comp]
    · simp [Category.assoc]
  have hc := shapeChange_comp p (SSet.const x) f hx hf
  change shapeChange p (SSet.const x ≫ f) _ ≫ ev = _
  rw [← hc, Category.assoc, H]
  simp only [Category.assoc, evaluateFamily, evaluate]


end RepresentedFamilies


section SelectedPresentation

open FiberwiseLeftKanExtension
  (fiberSource_isStrictFiber fiberSourceIn_inclusion_assoc fiberSourceIn_inclusion)

private def selectedPullbackMap {X S T : SSet.{u}} {p : X ⟶ S}
    (P : ObjectProperty X.HomotopyCategory) (σ : T ⟶ S) :=
  (selectedPullback (p := p) P σ).choose

private theorem selectedPullbackMap_isPullback {X S T : SSet.{u}} {p : X ⟶ S}
    (P : ObjectProperty X.HomotopyCategory) (σ : T ⟶ S) :
    IsPullback (selectedPullbackMap (p := p) P σ)
      (selectedIn (pullbackProperty P (pullback.snd σ p)) ≫ pullback.fst σ p) (selectedIn P ≫ p) σ :=
  ((selectedPullback (p := p) P σ).choose_spec).1

private theorem selectedPullbackMap_inclusion {X S T : SSet.{u}} {p : X ⟶ S}
    (P : ObjectProperty X.HomotopyCategory) (σ : T ⟶ S) :
    selectedPullbackMap (p := p) P σ ≫ selectedIn P =
      selectedIn (pullbackProperty P (pullback.snd σ p)) ≫ pullback.snd σ p :=
  ((selectedPullback (p := p) P σ).choose_spec).2

private def selectedPullbackIso {X S T : SSet.{u}} {p : X ⟶ S}
    (P : ObjectProperty X.HomotopyCategory) (σ : T ⟶ S) :
    (fullSubcategory (pullback σ p) (pullbackProperty P (pullback.snd σ p)) : SSet.{u}) ≅
      pullback σ (selectedIn P ≫ p) :=
  (selectedPullbackMap_isPullback (p := p) P σ).flip.isoPullback

private theorem selectedPullbackIso_inclusion {X S T : SSet.{u}} {p : X ⟶ S}
    (P : ObjectProperty X.HomotopyCategory) (σ : T ⟶ S) :
    (selectedPullbackIso (p := p) P σ).hom ≫ sourceChange (selectedIn P) p σ =
      selectedIn (pullbackProperty P (pullback.snd σ p)) := by
  have h := (selectedPullbackMap_isPullback (p := p) P σ).flip
  apply pullback.hom_ext
  · rw [Category.assoc, sourceChange_fst, selectedPullbackIso, h.isoPullback_hom_fst]
  · rw [Category.assoc, sourceChange_snd, ← Category.assoc, selectedPullbackIso, h.isoPullback_hom_snd]
    exact selectedPullbackMap_inclusion (p := p) P σ

private theorem selectedRepresentedFiberPullback {X S T : SSet.{u}} {p : X ⟶ S}
    (P : ObjectProperty X.HomotopyCategory) (σ : T ⟶ S) (i : T _⦋0⦌) :
    let Pσ := pullbackProperty P (pullback.snd σ p)
    let r := pullback.fst σ p
    IsPullback (selectedIn (fiberProperty Pσ r i) ≫ pullback.snd r (FiberwiseLeftKanExtension.point i))
      (fiberSourceIn Pσ r i ≫ selectedPullbackMap (p := p) P σ)
      (FiberwiseLeftKanExtension.point i ≫ σ) (selectedIn P ≫ p) :=
  ((fiberSource_isStrictFiber (p := pullback.fst σ p) _ rfl i).paste_horiz
    (selectedPullbackMap_isPullback (p := p) P σ)).flip

private theorem selectedRepresentedFiberPullback_inclusion {X S T : SSet.{u}} {p : X ⟶ S}
    (P : ObjectProperty X.HomotopyCategory) (σ : T ⟶ S) (i : T _⦋0⦌) :
    let r := pullback.fst σ p
    let v := FiberwiseLeftKanExtension.point i
    let Pσ := pullbackProperty P (pullback.snd σ p)
    (selectedRepresentedFiberPullback (p := p) P σ i).isoPullback.hom ≫ sourceChange (selectedIn P) p (v ≫ σ) =
      selectedIn (fiberProperty Pσ r i) ≫ (representedFiberPullback p σ i).isoPullback.hom := by
  intro r v Pσ
  have h := selectedRepresentedFiberPullback (p := p) P σ i
  have h' := representedFiberPullback p σ i
  apply pullback.hom_ext
  · rw [Category.assoc, sourceChange_fst, h.isoPullback_hom_fst, Category.assoc,
      h'.isoPullback_hom_fst]
  · rw [Category.assoc, sourceChange_snd, ← Category.assoc, h.isoPullback_hom_snd,
      Category.assoc, selectedPullbackMap_inclusion, Category.assoc, h'.isoPullback_hom_snd,
      ← Category.assoc, fiberSourceIn_inclusion, Category.assoc]

private theorem selectedRepresentedFiberPullback_shape {X S T : SSet.{u}} {p : X ⟶ S}
    (P : ObjectProperty X.HomotopyCategory) (σ : T ⟶ S) (i : T _⦋0⦌) :
    let r := pullback.fst σ p
    let v := FiberwiseLeftKanExtension.point i
    let Pσ := pullbackProperty P (pullback.snd σ p)
    (selectedRepresentedFiberPullback (p := p) P σ i).isoPullback.hom ≫
      shapeChange (selectedIn P ≫ p) v (σ := v ≫ σ) rfl =
        fiberSourceIn Pσ r i ≫ (selectedPullbackIso (p := p) P σ).hom := by
  intro r v Pσ
  have h := selectedRepresentedFiberPullback (p := p) P σ i
  have h' := (selectedPullbackMap_isPullback (p := p) P σ).flip
  apply pullback.hom_ext
  · rw [Category.assoc, shapeChange_fst, ← Category.assoc, h.isoPullback_hom_fst,
      Category.assoc, ← pullback.condition, Category.assoc, selectedPullbackIso, h'.isoPullback_hom_fst]
    have w : fiberSourceIn Pσ r i ≫ selectedIn Pσ =
        selectedIn (fiberProperty Pσ r i) ≫ fiberIn r i := fiberSourceIn_inclusion Pσ r i
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ pullback.fst σ p) w)).symm
  · rw [Category.assoc, shapeChange_snd, h.isoPullback_hom_snd, Category.assoc, selectedPullbackIso, h'.isoPullback_hom_snd]

end SelectedPresentation


section RepresentedMembership

open MonoidalCategory CartesianMonoidalCategory
open PointwiseKanExtension (IsRelativeLeftKanExtensionAt)
open FiberwiseLeftKanExtension (point)

private def representedKanVertex {X S A Y Z : SSet.{u}} (p : X ⟶ S) (P : ObjectProperty X.HomotopyCategory)
    (q : Y ⟶ Z) (πA : A ⟶ S) (evA : pullback πA p ⟶ Y) (a : A _⦋0⦌) : Prop :=
  let va : Δ[0] ⟶ A := SSet.yonedaEquiv.symm a
  let Ps := pullbackProperty P (pullback.snd (va ≫ πA) p)
  ∀ x, IsRelativeLeftKanExtensionAt Ps q (evaluate p evA va rfl) x

private theorem representedKanVertex_family {X S T K A Y Z : SSet.{u}} (p : X ⟶ S)
    (P : ObjectProperty X.HomotopyCategory) (q : Y ⟶ Z)
    {σ : T ⟶ S} {πA : A ⟶ S} (ev : pullback πA p ⟶ Y)
    (f : T ⊗ K ⟶ A) (hf : f ≫ πA = fst T K ≫ σ) (x : (T ⊗ K) _⦋0⦌) :
    let t := (fst T K).app (op ⦋0⦌) x
    let k := (snd T K).app (op ⦋0⦌) x
    representedKanVertex p P q πA ev (f.app (op ⦋0⦌) x) ↔
      ∀ y, IsRelativeLeftKanExtensionAt (pullbackProperty P (pullback.snd (point t ≫ σ) p)) q
        (vertexBaseChange p σ (point t) ≫ lift (𝟙 _) (SSet.const k) ≫ evaluateFamily p ev f hf) y := by
  intro t k
  have hv : SSet.yonedaEquiv.symm (f.app (op ⦋0⦌) x) = SSet.const x ≫ f := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
  have hπ : (SSet.const x ≫ f) ≫ πA = point t ≫ σ := by
    rw [Category.assoc, hf, ← Category.assoc, SSet.const_comp]
  have H := evaluateFamily_vertex p ev f hf x
  let Q (a : (Δ[0] : SSet.{u}) ⟶ A) : Prop :=
    ∀ y, IsRelativeLeftKanExtensionAt (pullbackProperty P (pullback.snd (a ≫ πA) p)) q
      (evaluate p ev a rfl) y
  have hv' : representedKanVertex p P q πA ev (f.app (op ⦋0⦌) x) ↔ Q (SSet.const x ≫ f) :=
    Iff.of_eq (congrArg Q hv)
  refine hv'.trans ?_
  have compareBase (s s' : (Δ[0] : SSet.{u}) ⟶ _) (e : s = s')
      (h : (SSet.const x ≫ f) ≫ πA = s) :
      (∀ y, IsRelativeLeftKanExtensionAt (pullbackProperty P (pullback.snd s p)) q
        (evaluate p ev (SSet.const x ≫ f) h) y) ↔
        ∀ y, IsRelativeLeftKanExtensionAt (pullbackProperty P (pullback.snd s' p)) q
          (evaluate p ev (SSet.const x ≫ f) (h.trans e)) y := by
    subst s'
    rfl
  refine (compareBase _ _ hπ rfl).trans ?_
  have hEval : evaluate p ev (SSet.const x ≫ f) (σ := point t ≫ σ) (rfl.trans hπ) =
      vertexBaseChange p σ (point t) ≫ lift (𝟙 _) (SSet.const k) ≫ evaluateFamily p ev f hf := H
  exact Iff.of_eq (congrArg (fun F : pullback (point t ≫ σ) p ⟶ Y ↦
    ∀ x, IsRelativeLeftKanExtensionAt (pullbackProperty P (pullback.snd (point t ≫ σ) p)) q F x) hEval)

end RepresentedMembership


section RepresentedExistence

open MonoidalCategory CartesianMonoidalCategory
open FiberwiseLeftKanExtension (point)
open PointwiseKanExtension
  (IsRelativeLeftKanExtensionAt IsPointwiseRelativeLeftKanExtension)

set_option maxHeartbeats 1000000 in
private theorem existsPointwiseOverImageVertices {X S Y Z A B : SSet.{u}} [Z.Quasicategory]
    {p : X ⟶ S} (hp : InnerFibration p) (P : ObjectProperty X.HomotopyCategory)
    (hp₀ : IsCocartesianFibration (selectedIn P ≫ p))
    (preserves : ∀ e, IsCocartesianEdge (selectedIn P ≫ p) e →
      IsCocartesianEdge p (e ≫ selectedIn P))
    (q : Y ⟶ Z) (hq : categoricalFibrations q)
    {πA : A ⟶ S} {πB : B ⟶ S} (φ : A ⟶ B) (hφ : φ ≫ πB = πA)
    (evA : pullback πA p ⟶ Y)
    (ev₀ : pullback πB (selectedIn P ≫ p) ⟶ Y) (ev₁ : pullback πB p ⟶ Z)
    (he : ev₀ ≫ q = sourceChange (selectedIn P) p πB ≫ ev₁)
    (hφ₀ : evaluate (selectedIn P ≫ p) ev₀ φ hφ = sourceChange (selectedIn P) p πA ≫ evA)
    (hφ₁ : evaluate p ev₁ φ hφ = evA ≫ q)
    {n : ℕ} (b : Δ[n] ⟶ B)
    (hB : ∀ i : (Δ[n] : SSet.{u}) _⦋0⦌, ∃ a,
      representedKanVertex p P q πA evA a ∧ φ.app (op ⦋0⦌) a = b.app (op ⦋0⦌) i) :
    let σ := b ≫ πB
    let Pσ := pullbackProperty P (pullback.snd σ p)
    ∃ F, IsPointwiseRelativeLeftKanExtension Pσ
      ((selectedPullbackIso (p := p) P σ).hom ≫ evaluate (selectedIn P ≫ p) ev₀ b rfl) q
      (evaluate p ev₁ b rfl) F := by
  intro σ Pσ
  let δ := selectedIn P
  let r := pullback.fst σ p
  let F₀ := evaluate (δ ≫ p) ev₀ b rfl
  let G := evaluate p ev₁ b rfl
  let e₀ := selectedPullbackIso (p := p) P σ
  have hBase : (e₀.hom ≫ F₀) ≫ q = selectedIn Pσ ≫ G := by
    rw [Category.assoc, evaluate_commaBase δ p q ev₀ ev₁ he, ← Category.assoc,
      selectedPullbackIso_inclusion]
  refine existsSimplexRelativeKanOfFibers hp P hp₀ preserves σ q hq _ _ hBase ?_
  intro i
  let v := point i
  obtain ⟨a, ha, hab⟩ := hB i
  let α := SSet.yonedaEquiv.symm a
  have hαφ : α ≫ φ = v ≫ b := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hab, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  have hα : α ≫ πA = v ≫ σ := by
    rw [← hφ, ← Category.assoc, hαφ, Category.assoc]
  let Fᵢ := evaluate p evA α hα
  let aφ : { f : Δ[0] ⟶ B // f ≫ πB = v ≫ σ } :=
    ⟨α ≫ φ, by rw [Category.assoc, hφ, hα]⟩
  let bᵢ : { f : Δ[0] ⟶ B // f ≫ πB = v ≫ σ } := ⟨v ≫ b, Category.assoc _ _ _⟩
  have hab' : aφ = bᵢ := Subtype.ext hαφ
  have hRest : sourceChange δ p (v ≫ σ) ≫ Fᵢ =
      shapeChange (δ ≫ p) v rfl ≫ F₀ := by
    calc
      _ = evaluate (δ ≫ p) ev₀ (α ≫ φ) (by rw [Category.assoc, hφ, hα]) :=
        (evaluate_restrict δ p φ hφ evA ev₀ hφ₀ α hα).symm
      _ = evaluate (δ ≫ p) ev₀ (v ≫ b) (Category.assoc _ _ _) := by
        change evaluate (δ ≫ p) ev₀ aφ.val aφ.property = evaluate (δ ≫ p) ev₀ bᵢ.val bᵢ.property
        rw [hab']
      _ = _ := evaluate_shape (δ ≫ p) ev₀ b rfl v
  have hOver : Fᵢ ≫ q = vertexBaseChange p σ v ≫ G := by
    calc
      _ = evaluate p ev₁ (α ≫ φ) (by rw [Category.assoc, hφ, hα]) :=
        (evaluate_postcomp p φ hφ q evA ev₁ hφ₁ α hα).symm
      _ = evaluate p ev₁ (v ≫ b) (Category.assoc _ _ _) := by
        change evaluate p ev₁ aφ.val aφ.property = evaluate p ev₁ bᵢ.val bᵢ.property
        rw [hab']
      _ = _ := evaluate_shape p ev₁ b rfl v
  let e := (representedFiberPullback p σ i).isoPullback
  let e₀ᵢ := (selectedRepresentedFiberPullback (p := p) P σ i).isoPullback
  refine ⟨e.hom ≫ Fᵢ, ?_, ?_, ?_⟩
  · rw [← Category.assoc, ← selectedRepresentedFiberPullback_inclusion (p := p) P σ i,
      Category.assoc, hRest, ← Category.assoc, selectedRepresentedFiberPullback_shape (p := p) P σ i,
      Category.assoc]
  · rw [Category.assoc, hOver, ← Category.assoc, representedFiberComparison p σ i]
  · let : InnerFibration q :=
      ((SSet.quasicategoryIsofibrations_iff q).1 (SSet.categoricalFibrations_le_quasicategoryIsofibrations q hq)).1
    let : Y.Quasicategory := quasicategory_of_innerFibration q
    let : InnerFibration (pullback.fst (v ≫ σ) p) :=
      ⟨innerFibrations.of_isPullback (IsPullback.of_hasPullback _ _).flip hp.mem⟩
    let : (pullback (v ≫ σ) p).Quasicategory := quasicategory_of_innerFibration (pullback.fst _ _)
    let : InnerFibration (pullback.snd r v) :=
      ⟨innerFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
        (innerFibrations.of_isPullback (IsPullback.of_hasPullback σ p).flip hp.mem)⟩
    let : (Fiber r i).Quasicategory := quasicategory_of_innerFibration (pullback.snd r v)
    let Pᵢ := pullbackProperty P (pullback.snd (v ≫ σ) p)
    have hP : pullbackProperty Pᵢ e.hom = fiberProperty Pσ r i := by
      dsimp only [Pᵢ]
      rw [pullbackProperty_comp, show e.hom ≫ pullback.snd (v ≫ σ) p =
        fiberIn r i ≫ pullback.snd σ p from (representedFiberPullback p σ i).isoPullback_hom_snd,
        ← pullbackProperty_comp]
      rfl
    rw [← hP]
    apply (relativeKanIffReindexIso e Pᵢ q Fᵢ).2
    have compare (s s' : (Δ[0] : SSet.{u}) ⟶ _) (es : s = s') (hs : α ≫ πA = s) :
        (∀ x, IsRelativeLeftKanExtensionAt (pullbackProperty P (pullback.snd s p)) q
          (evaluate p evA α hs) x) ↔
        (∀ x, IsRelativeLeftKanExtensionAt (pullbackProperty P (pullback.snd s' p)) q
          (evaluate p evA α (hs.trans es)) x) := by subst s'; rfl
    exact (compare _ _ hα rfl).1 ha

end RepresentedExistence

section PointwiseFamilyLifts

open MonoidalCategory CartesianMonoidalCategory MorphismProperty
open HigherToposTheory.PointwiseKanExtension
open LeanFormalizations.Quasicategories
  (sectionSpace sectionSpaceHomEquiv sectionSpaceRestriction sectionSpaceHomEquiv_comp_parameter
    sectionSpaceHomEquiv_comp_restriction)

private theorem sectionAtParameter {C Y Z K : SSet.{u}} (q : Y ⟶ Z) (G : C ⟶ Z)
    (f : K ⟶ sectionSpace q G) (k : K _⦋0⦌) :
    (strictSectionVertexEquiv q G (f.app (op ⦋0⦌) k)).val =
      lift (𝟙 C) (SSet.const k) ≫ (sectionSpaceHomEquiv q G K f).val := by
  rw [strictSectionVertexEquiv_parameter, sectionSpaceParameterFamily_eq, ← Category.assoc]
  congr 1

private theorem sectionSpacePoint_read {C Y Z : SSet.{u}} (q : Y ⟶ Z) (G : C ⟶ Z)
    (F : C ⟶ Y) (hF : F ≫ q = G) :
    (strictSectionVertexEquiv q G (sectionSpacePoint q G F hF)).val = F := by
  let k := stdSimplex.obj₀Equiv.symm (0 : Fin 1)
  let b := sectionSpacePoint q G F hF
  have hb : (SSet.const b : (Δ[0] : SSet.{u}) ⟶ _).app (op ⦋0⦌) k = b := by
    exact SSet.yonedaEquiv_const b
  rw [show sectionSpacePoint q G F hF = b from rfl, ← hb, sectionAtParameter,
    sectionSpaceHomEquiv_const_sectionSpacePoint, lift_fst_assoc, Category.id_comp]

private theorem extendPointwiseFamily {C Y Z U V : SSet.{u}}
    [C.Quasicategory] [Y.Quasicategory] [Z.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory) (q : Y ⟶ Z) (hq : categoricalFibrations q)
    (G : C ⟶ Z) (F₀ : (fullSubcategory C P : SSet.{u}) ⟶ Y)
    (h₀ : F₀ ≫ q = (fullSubcategory C P).ι ≫ G)
    (hExists : ∃ F, IsPointwiseRelativeLeftKanExtension P F₀ q G F)
    (j : U ⟶ V) [Mono j] (Fᵤ : C ⊗ U ⟶ Y)
    (hᵤ₀ : ((fullSubcategory C P).ι ▷ U) ≫ Fᵤ = fst _ U ≫ F₀)
    (hᵤ₁ : Fᵤ ≫ q = fst _ U ≫ G)
    (hᵤKan : ∀ u : U _⦋0⦌, ∀ x,
      IsRelativeLeftKanExtensionAt P q (lift (𝟙 C) (SSet.const u) ≫ Fᵤ) x) :
    ∃ Fᵥ : C ⊗ V ⟶ Y, (C ◁ j) ≫ Fᵥ = Fᵤ ∧
      ((fullSubcategory C P).ι ▷ V) ≫ Fᵥ = fst _ V ≫ F₀ ∧ Fᵥ ≫ q = fst _ V ≫ G ∧
      ∀ v : V _⦋0⦌, ∀ x,
        IsRelativeLeftKanExtensionAt P q (lift (𝟙 C) (SSet.const v) ≫ Fᵥ) x := by
  let i := (fullSubcategory C P).ι
  let u := (sectionSpaceHomEquiv q G U).symm ⟨Fᵤ, hᵤ₁⟩
  have hu : (sectionSpaceHomEquiv q G U u).val = Fᵤ := by simp [u]
  have huMem : Subcomplex.range u ≤ pointwiseExtensions P q G := by
    apply range_le_fullSubcategory_of_vertices
    intro v
    have h := (strictSectionVertexEquiv q G (u.app (op ⦋0⦌) v)).property
    apply (mem_fullSubcategory_obj_zero _ _).1
    apply (mem_pointwiseExtensions_vertex P q G _).2
    apply (isPointwiseRelativeLeftKanExtension_iff_forall rfl h).2
    rw [sectionAtParameter, hu]
    exact hᵤKan v
  let a := Subcomplex.lift u huMem
  let v₀ := sectionSpacePoint q (i ≫ G) F₀ h₀
  have hv₀ : v₀ ∈ (commaColimitDiagrams P q G).obj (op ⦋0⦌) := by
    rw [mem_commaColimitDiagrams_vertex, sectionSpacePoint_read]
    obtain ⟨F, hF⟩ := hExists
    exact hF.hasRelativeCommaColimits
  let b : V ⟶ (commaColimitDiagrams P q G : SSet.{u}) := SSet.const ⟨v₀, hv₀⟩
  have hb (W : SSet.{u}) (k : W ⟶ V) :
      (sectionSpaceHomEquiv q (i ≫ G) W (k ≫ b ≫ (commaColimitDiagrams P q G).ι)).val =
        fst _ W ≫ F₀ := by
    have heq : k ≫ b ≫ (commaColimitDiagrams P q G).ι = SSet.const v₀ := by
      change k ≫ SSet.const (⟨v₀, hv₀⟩ : (commaColimitDiagrams P q G : SSet.{u}) _⦋0⦌) ≫
        (commaColimitDiagrams P q G).ι = _
      rw [SSet.const_comp, SSet.comp_const]
      rfl
    rw [heq, sectionSpaceHomEquiv_const_sectionSpacePoint]
  have sq : CommSq a j (pointwiseRestriction P q G) b := ⟨by
    apply (cancel_mono (commaColimitDiagrams P q G).ι).1
    apply (sectionSpaceHomEquiv q (i ≫ G) U).injective
    apply Subtype.ext
    rw [Category.assoc, pointwiseRestriction_ι, Subcomplex.lift_ι_assoc,
      sectionSpaceHomEquiv_comp_restriction, hu, Category.assoc j b, hb U j]
    exact hᵤ₀⟩
  have hrlp := trivialKanFibrations_pointwiseRestriction P q G hq
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hrlp
  obtain ⟨l⟩ := ((hrlp j (monomorphisms.infer_property _)).sq_hasLift sq).exists_lift
  let F := sectionSpaceHomEquiv q G V (l.l ≫ (pointwiseExtensions P q G).ι)
  refine ⟨F.val, ?_, ?_, F.property, ?_⟩
  · have h := congrArg (fun f : U ⟶ (pointwiseExtensions P q G : SSet.{u}) ↦
      (sectionSpaceHomEquiv q G U (f ≫ (pointwiseExtensions P q G).ι)).val) l.fac_left
    rw [Category.assoc, sectionSpaceHomEquiv_comp_parameter, Subcomplex.lift_ι, hu] at h
    exact h
  · have hmap : (l.l ≫ (pointwiseExtensions P q G).ι) ≫ sectionSpaceRestriction i q G =
        b ≫ (commaColimitDiagrams P q G).ι := by
      rw [Category.assoc, ← pointwiseRestriction_ι, ← Category.assoc, l.fac_right]
    have hconst := hb V (𝟙 V)
    rw [Category.id_comp] at hconst
    exact (sectionSpaceHomEquiv_comp_restriction q G i
      (l.l ≫ (pointwiseExtensions P q G).ι)).symm.trans
        ((congrArg (fun f ↦ (sectionSpaceHomEquiv q (i ≫ G) V f).val) hmap).trans hconst)
  · intro v
    have hmem := ((l.l.app (op ⦋0⦌) v)).property
    have h := (mem_pointwiseExtensions_vertex P q G _).1 hmem
    have h' := (isPointwiseRelativeLeftKanExtension_iff_forall h.prefix_eq h.base_eq).1 h
    change ∀ x, IsRelativeLeftKanExtensionAt P q
      (strictSectionVertexEquiv q G ((l.l ≫ (pointwiseExtensions P q G).ι).app (op ⦋0⦌) v)).val x at h'
    rwa [sectionAtParameter] at h'

end PointwiseFamilyLifts


section BoundaryFamilies

open MonoidalCategory CartesianMonoidalCategory MorphismProperty

/-- Lift a family with values prescribed on two subcomplexes of the diagram shape.
Their prescriptions agree on the intersection, and the parameter map is categorical anodyne. -/
private theorem extendFamilyOnUnion {C Y Z U V : SSet.{u}} (D E : C.Subcomplex)
    (q : Y ⟶ Z) (hq : categoricalFibrations q) (G : C ⟶ Z)
    (j : U ⟶ V) [Mono j] (hj : categoricalEquivalences j)
    (F : C ⊗ U ⟶ Y) (F_D : (D : SSet.{u}) ⊗ V ⟶ Y) (F_E : (E : SSet.{u}) ⊗ V ⟶ Y)
    (hD : (D : SSet.{u}) ◁ j ≫ F_D = D.ι ▷ U ≫ F)
    (hE : (E : SSet.{u}) ◁ j ≫ F_E = E.ι ▷ U ≫ F)
    (hDE : Subcomplex.homOfLE (inf_le_left : D ⊓ E ≤ D) ▷ V ≫ F_D =
      Subcomplex.homOfLE (inf_le_right : D ⊓ E ≤ E) ▷ V ≫ F_E)
    (hF : F ≫ q = fst _ _ ≫ G) (hFD : F_D ≫ q = fst _ _ ≫ D.ι ≫ G)
    (hFE : F_E ≫ q = fst _ _ ≫ E.ι ≫ G) :
    ∃ H : C ⊗ V ⟶ Y, C ◁ j ≫ H = F ∧ D.ι ▷ V ≫ H = F_D ∧
      E.ι ▷ V ≫ H = F_E ∧ H ≫ q = fst _ _ ≫ G := by
  let M := D ⊔ E
  let d := Subcomplex.homOfLE (le_sup_left : D ≤ M)
  let e := Subcomplex.homOfLE (le_sup_right : E ≤ M)
  have hd : d ≫ M.ι = D.ι := Subcomplex.homOfLE_ι _
  have he : e ≫ M.ι = E.ι := Subcomplex.homOfLE_ι _
  have hSq : Subcomplex.BicartSq (D ⊓ E) D E M := ⟨rfl, rfl⟩
  let ho (K : SSet.{u}) := (tensorRight K).map_isPushout hSq.isPushout
  let F_M := (ho V).desc F_D F_E hDE
  have hMd : d ▷ V ≫ F_M = F_D := (ho V).inl_desc _ _ _
  have hMe : e ▷ V ≫ F_M = F_E := (ho V).inr_desc _ _ _
  have hM : (M : SSet.{u}) ◁ j ≫ F_M = M.ι ▷ U ≫ F := by
    apply (ho U).hom_ext
    · change (d ▷ U) ≫ (M : SSet.{u}) ◁ j ≫ F_M = (d ▷ U) ≫ M.ι ▷ U ≫ F
      rw [← Category.assoc, ← whisker_exchange, Category.assoc, hMd, hD,
        ← Category.assoc, ← comp_whiskerRight, hd]
    · change (e ▷ U) ≫ (M : SSet.{u}) ◁ j ≫ F_M = (e ▷ U) ≫ M.ι ▷ U ≫ F
      rw [← Category.assoc, ← whisker_exchange, Category.assoc, hMe, hE,
        ← Category.assoc, ← comp_whiskerRight, he]
  have hFM : F_M ≫ q = fst _ _ ≫ M.ι ≫ G := by
    apply (ho V).hom_ext
    · change (d ▷ V) ≫ F_M ≫ q = (d ▷ V) ≫ fst _ _ ≫ M.ι ≫ G
      rw [← Category.assoc, hMd, hFD, whiskerRight_fst_assoc, ← hd, Category.assoc]
    · change (e ▷ V) ≫ F_M ≫ q = (e ▷ V) ≫ fst _ _ ≫ M.ι ≫ G
      rw [← Category.assoc, hMe, hFE, whiskerRight_fst_assoc, ← he, Category.assoc]
  let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) M.ι j
  let H₀ := sq.isPushout.desc F F_M hM.symm
  have HH₀ : sq.inl ≫ H₀ = F := sq.isPushout.inl_desc _ _ _
  have HH₁ : sq.inr ≫ H₀ = F_M := sq.isPushout.inr_desc _ _ _
  have hs : CommSq H₀ sq.ι q (fst C V ≫ G) := ⟨by
    apply sq.isPushout.hom_ext
    · rw [← Category.assoc, HH₀, ← Category.assoc, sq.inl_ι, hF]
      exact (whiskerLeft_fst_assoc _ _ _).symm
    · rw [← Category.assoc, HH₁, ← Category.assoc, sq.inr_ι, hFM]
      exact (whiskerRight_fst_assoc _ _ _).symm⟩
  obtain ⟨l⟩ := ((hq sq.ι (categoricalAnodyneExtensions_pushoutObjObjι sq (.inr hj))).sq_hasLift hs).exists_lift
  have hinl : sq.inl ≫ sq.ι = C ◁ j := sq.inl_ι
  have hinr : sq.inr ≫ sq.ι = M.ι ▷ V := sq.inr_ι
  have hl₀ : C ◁ j ≫ l.l = F := by rw [← hinl, Category.assoc, l.fac_left, HH₀]
  have hl₁ : M.ι ▷ V ≫ l.l = F_M := by rw [← hinr, Category.assoc, l.fac_left, HH₁]
  refine ⟨l.l, hl₀, ?_, ?_, l.fac_right⟩
  · rw [← hd, comp_whiskerRight, Category.assoc, hl₁, hMd]
  · rw [← he, comp_whiskerRight, Category.assoc, hl₁, hMe]


end BoundaryFamilies


section RestrictionData

open MonoidalCategory CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
  (sectionSpace sectionSpaceHomEquiv sectionSpaceHomEquiv_comp_parameter
    sectionSpaceHomEquiv_comp_restriction sectionSpaceRestriction)
open PointwiseKanExtension (IsRelativeLeftKanExtensionAt)
open FiberwiseLeftKanExtension (point)

/-- The evaluating maps and the compatibility defining the represented restriction. -/
private structure RestrictionData {X S Y Z : SSet.{u}} (p : X ⟶ S)
    (P : ObjectProperty X.HomotopyCategory) (q : Y ⟶ Z) where
  A : SSet.{u}
  πA : A ⟶ S
  evA : pullback πA p ⟶ Y
  representsA : ∀ (K : SSet.{u}) (s : K ⟶ S),
    Function.Bijective (fun f : { f : K ⟶ A // f ≫ πA = s } ↦ evaluate p evA f.val f.property)
  B : SSet.{u}
  πB : B ⟶ S
  evB₀ : pullback πB (selectedIn P ≫ p) ⟶ Y
  evBZ : pullback πB p ⟶ Z
  evB_comm : evB₀ ≫ q = sourceChange (selectedIn P) p πB ≫ evBZ
  determinesB : ∀ (K : SSet.{u}) (s : K ⟶ S),
    Function.Injective (evaluatePair (selectedIn P) p q evB₀ evBZ evB_comm s)
  φ : A ⟶ B
  φ_base : φ ≫ πB = πA
  φ_source : evaluate (selectedIn P ≫ p) evB₀ φ φ_base = sourceChange (selectedIn P) p πA ≫ evA
  φ_target : evaluate p evBZ φ φ_base = evA ≫ q

namespace RestrictionData

variable {X S Y Z : SSet.{u}} {p : X ⟶ S}
  {P : ObjectProperty X.HomotopyCategory} {q : Y ⟶ Z} (R : RestrictionData p P q)

private abbrev A₀ : R.A.Subcomplex :=
  fullSubcategory R.A (fun a ↦ representedKanVertex p P q R.πA R.evA (HomotopyCategory.objEquiv a))

private abbrev B₀ : R.B.Subcomplex :=
  fullSubcategory R.B (fun b ↦ ∃ a : R.A _⦋0⦌, representedKanVertex p P q R.πA R.evA a ∧
    R.φ.app (op ⦋0⦌) a = HomotopyCategory.objEquiv b)

private theorem φ_range : Subcomplex.range (R.A₀.ι ≫ R.φ) ≤ R.B₀ := by
  apply range_le_fullSubcategory_of_vertices
  intro a
  exact ⟨a.val, (mem_fullSubcategory_obj_zero _ _).1 a.property, rfl⟩

private def φ₀ : (R.A₀ : SSet.{u}) ⟶ (R.B₀ : SSet.{u}) := Subcomplex.lift _ R.φ_range

@[reassoc]
private theorem φ₀_inclusion : R.φ₀ ≫ R.B₀.ι = R.A₀.ι ≫ R.φ := Subcomplex.lift_ι _ _

private abbrev base {T : SSet.{u}} (b : T ⟶ (R.B₀ : SSet.{u})) : T ⟶ S := b ≫ R.B₀.ι ≫ R.πB

private theorem representedFamilyOfSection {T K : SSet.{u}} (b : T ⟶ (R.B₀ : SSet.{u}))
    (a : K ⟶ sectionSpace R.φ₀ b) :
    let f := (sectionSpaceHomEquiv R.φ₀ b K a).val ≫ R.A₀.ι
    f ≫ R.φ = fst T K ≫ b ≫ R.B₀.ι := by
  intro f
  rw [Category.assoc, ← R.φ₀_inclusion, ← Category.assoc,
    (sectionSpaceHomEquiv R.φ₀ b K a).property, Category.assoc]

private theorem representedFamilyBase {T K : SSet.{u}} (b : T ⟶ (R.B₀ : SSet.{u}))
    (a : K ⟶ sectionSpace R.φ₀ b) :
    let f := (sectionSpaceHomEquiv R.φ₀ b K a).val ≫ R.A₀.ι
    f ≫ R.πA = fst T K ≫ R.base b := by
  intro f
  rw [← R.φ_base, ← Category.assoc, R.representedFamilyOfSection, base, Category.assoc, Category.assoc]

private abbrev sectionEvaluation {T K : SSet.{u}} (b : T ⟶ (R.B₀ : SSet.{u}))
    (a : K ⟶ sectionSpace R.φ₀ b) : pullback (R.base b) p ⊗ K ⟶ Y :=
  evaluateFamily p R.evA ((sectionSpaceHomEquiv R.φ₀ b K a).val ≫ R.A₀.ι)
    (R.representedFamilyBase b a)

set_option maxHeartbeats 1000000 in
private theorem sectionEvaluation_injective {T K : SSet.{u}} (b : T ⟶ (R.B₀ : SSet.{u})) :
    Function.Injective (R.sectionEvaluation (K := K) b) := by
  intro a₁ a₂ h
  let f (a : K ⟶ sectionSpace R.φ₀ b) :
      { f : T ⊗ K ⟶ R.A // f ≫ R.πA = fst T K ≫ R.base b } :=
    ⟨(sectionSpaceHomEquiv R.φ₀ b K a).val ≫ R.A₀.ι, R.representedFamilyBase b a⟩
  have h' : f a₁ = f a₂ :=
    evaluateFamily_injective p R.evA (R.base b) (R.representsA _ _).1 h
  apply (sectionSpaceHomEquiv R.φ₀ b K).injective
  apply Subtype.ext
  exact (cancel_mono R.A₀.ι).1 (congrArg Subtype.val h')

private theorem sectionEvaluation_parameter {T U V : SSet.{u}} (b : T ⟶ (R.B₀ : SSet.{u}))
    (a : V ⟶ sectionSpace R.φ₀ b) (j : U ⟶ V) :
    R.sectionEvaluation b (j ≫ a) = pullback (R.base b) p ◁ j ≫ R.sectionEvaluation b a := by
  have h := sectionSpaceHomEquiv_comp_parameter R.φ₀ b a j
  dsimp only [sectionEvaluation]
  simp only [h, Category.assoc]
  exact evaluateFamily_parameter p R.evA _ (R.representedFamilyBase b a) j

private theorem sectionEvaluation_shape {T U K : SSet.{u}} (b : T ⟶ (R.B₀ : SSet.{u}))
    (a : K ⟶ sectionSpace R.φ₀ b) (k : U ⟶ T) :
    R.sectionEvaluation (k ≫ b) (a ≫ sectionSpaceRestriction k R.φ₀ b) =
      shapeChange p k (σ := R.base (k ≫ b)) (by simp [base, Category.assoc]) ▷ K ≫
        R.sectionEvaluation b a := by
  have h := sectionSpaceHomEquiv_comp_restriction R.φ₀ b k a
  dsimp only [sectionEvaluation]
  simp only [h, Category.assoc]
  exact evaluateFamily_shape p R.evA _ (R.representedFamilyBase b a) k

private theorem sectionEvaluation_equations {T K : SSet.{u}} (b : T ⟶ (R.B₀ : SSet.{u}))
    (a : K ⟶ sectionSpace R.φ₀ b) :
    (sourceChange (selectedIn P) p (R.base b) ▷ K) ≫ R.sectionEvaluation b a =
      fst _ K ≫ evaluate (selectedIn P ≫ p) R.evB₀ (b ≫ R.B₀.ι) (by simp [base, Category.assoc]) ∧
    R.sectionEvaluation b a ≫ q =
      fst _ K ≫ evaluate p R.evBZ (b ≫ R.B₀.ι) (by simp [base, Category.assoc]) := by
  exact (evaluationFamilyConditionsIff (selectedIn P) p q R.φ R.φ_base R.evA R.evB₀ R.evBZ
    R.evB_comm R.φ_source R.φ_target R.determinesB (b ≫ R.B₀.ι)
    _ (R.representedFamilyBase b a)).1 (by
      simpa only [Category.assoc] using R.representedFamilyOfSection b a)

private theorem liftRepresentedSection {T K : SSet.{u}} (b : T ⟶ (R.B₀ : SSet.{u}))
    (f : T ⊗ K ⟶ R.A) (hf : f ≫ R.φ = fst T K ≫ b ≫ R.B₀.ι)
    (hKan : ∀ x, representedKanVertex p P q R.πA R.evA (f.app (op ⦋0⦌) x)) :
    ∃ a : K ⟶ sectionSpace R.φ₀ b, (sectionSpaceHomEquiv R.φ₀ b K a).val ≫ R.A₀.ι = f := by
  have hr : Subcomplex.range f ≤ R.A₀ := range_le_fullSubcategory_of_vertices _ _ hKan
  let g := Subcomplex.lift f hr
  have hg : g ≫ R.φ₀ = fst T K ≫ b := by
    apply (cancel_mono R.B₀.ι).1
    rw [Category.assoc, R.φ₀_inclusion, Subcomplex.lift_ι_assoc, hf, Category.assoc]
  let a := (sectionSpaceHomEquiv R.φ₀ b K).symm ⟨g, hg⟩
  exact ⟨a, by rw [Equiv.apply_symm_apply, Subcomplex.lift_ι]⟩


set_option maxHeartbeats 700000 in
private theorem sectionEvaluation_of_representation {T K : SSet.{u}}
    (b : T ⟶ (R.B₀ : SSet.{u})) (l : K ⟶ sectionSpace R.φ₀ b)
    (f : T ⊗ K ⟶ R.A) (hf : f ≫ R.πA = fst T K ≫ R.base b)
    (he : (sectionSpaceHomEquiv R.φ₀ b K l).val ≫ R.A₀.ι = f) :
    R.sectionEvaluation b l = evaluateFamily p R.evA f hf := by
  let s : { f : T ⊗ K ⟶ R.A // f ≫ R.πA = fst T K ≫ R.base b } :=
    ⟨(sectionSpaceHomEquiv R.φ₀ b K l).val ≫ R.A₀.ι, R.representedFamilyBase b l⟩
  let t : { f : T ⊗ K ⟶ R.A // f ≫ R.πA = fst T K ≫ R.base b } := ⟨f, hf⟩
  have h : s = t := Subtype.ext he
  let eval (g : { f : T ⊗ K ⟶ R.A // f ≫ R.πA = fst T K ≫ R.base b }) :
      pullback (R.base b) p ⊗ K ⟶ Y :=
    evaluateFamily p R.evA g.val g.property
  change eval s = eval t
  exact congrArg eval h

end RestrictionData

end RestrictionData


section SimplexSections

open MonoidalCategory MonoidalClosed CartesianMonoidalCategory MorphismProperty
open FiberwiseLeftKanExtension (point)
open PointwiseKanExtension (IsRelativeLeftKanExtensionAt)
open LeanFormalizations.Quasicategories
  (sectionSpace sectionSpaceHomEquiv sectionSpaceHomEquiv_comp_parameter)

private theorem familyFullIffPointwise {X S K A Y Z : SSet.{u}} [Y.Quasicategory] [Z.Quasicategory]
    {p : X ⟶ S} (hp : InnerFibration p) (P : ObjectProperty X.HomotopyCategory)
    (hp₀ : IsCocartesianFibration (selectedIn P ≫ p))
    (preserves : ∀ e, IsCocartesianEdge (selectedIn P ≫ p) e →
      IsCocartesianEdge p (e ≫ selectedIn P))
    {n : ℕ} (σ : Δ[n] ⟶ S) (q : Y ⟶ Z) [InnerFibration q]
    {πA : A ⟶ S} (ev : pullback πA p ⟶ Y) (f : (Δ[n] : SSet.{u}) ⊗ K ⟶ A)
    (hf : f ≫ πA = fst Δ[n] K ≫ σ) :
    (∀ x, representedKanVertex p P q πA ev (f.app (op ⦋0⦌) x)) ↔
      ∀ k : K _⦋0⦌, ∀ x,
        IsRelativeLeftKanExtensionAt (pullbackProperty P (pullback.snd σ p)) q
          (lift (𝟙 _) (SSet.const k) ≫ evaluateFamily p ev f hf) x := by
  have h (t : (Δ[n] : SSet.{u}) _⦋0⦌) (k : K _⦋0⦌) :=
    relativeKanIffRepresentedFiber hp P σ q (lift (𝟙 _) (SSet.const k) ≫ evaluateFamily p ev f hf) t
  have h' (k : K _⦋0⦌) :=
    simplexRelativeKanIffFibers hp P hp₀ preserves σ q (lift (𝟙 _) (SSet.const k) ≫ evaluateFamily p ev f hf)
  constructor
  · intro HF k
    apply (h' k).2
    intro t
    apply (h t k).2
    let v := SSet.yonedaEquiv (lift (point t) (point k))
    have ht : (fst (Δ[n] : SSet.{u}) K).app (op ⦋0⦌) v = t := by
      rw [← SSet.yonedaEquiv_comp, lift_fst, SSet.yonedaEquiv_const]
    have hk : (snd (Δ[n] : SSet.{u}) K).app (op ⦋0⦌) v = k := by
      rw [← SSet.yonedaEquiv_comp, lift_snd, SSet.yonedaEquiv_const]
    have hV := (representedKanVertex_family p P q ev f hf v).1 (HF v)
    let Q (t : (Δ[n] : SSet.{u}) _⦋0⦌) (k : K _⦋0⦌) :=
      ∀ y, IsRelativeLeftKanExtensionAt (pullbackProperty P (pullback.snd (point t ≫ σ) p)) q
        (vertexBaseChange p σ (point t) ≫ lift (𝟙 _) (SSet.const k) ≫ evaluateFamily p ev f hf) y
    change Q ((fst (Δ[n] : SSet.{u}) K).app (op ⦋0⦌) v) ((snd (Δ[n] : SSet.{u}) K).app (op ⦋0⦌) v) at hV
    rw [ht, hk] at hV
    exact hV
  · intro HF v
    apply (representedKanVertex_family p P q ev f hf v).2
    let t := (fst (Δ[n] : SSet.{u}) K).app (op ⦋0⦌) v
    let k := (snd (Δ[n] : SSet.{u}) K).app (op ⦋0⦌) v
    exact (h t k).1 ((h' k).1 (HF k) t)

namespace RestrictionData

variable {X S Y Z : SSet.{u}} [Z.Quasicategory] {p : X ⟶ S}
  {P : ObjectProperty X.HomotopyCategory} {q : Y ⟶ Z} (R : RestrictionData p P q)

set_option maxHeartbeats 850000 in
private theorem extendSimplexSection (hp : InnerFibration p)
    (hp₀ : IsCocartesianFibration (selectedIn P ≫ p))
    (preserves : ∀ e, IsCocartesianEdge (selectedIn P ≫ p) e →
      IsCocartesianEdge p (e ≫ selectedIn P))
    (hq : categoricalFibrations q) (n : ℕ) (b : Δ[n] ⟶ (R.B₀ : SSet.{u}))
    {U V : SSet.{u}} (j : U ⟶ V) [Mono j] (a : U ⟶ sectionSpace R.φ₀ b) :
    ∃ l : V ⟶ sectionSpace R.φ₀ b, j ≫ l = a := by
  let b' := b ≫ R.B₀.ι
  let σ := b' ≫ R.πB
  let C := pullback σ p
  let δ := selectedIn P
  let Pσ := pullbackProperty P (pullback.snd σ p)
  let I := selectedPullbackIso (p := p) P σ
  let G := evaluate p R.evBZ b' rfl
  let F₀ := evaluate (δ ≫ p) R.evB₀ b' rfl
  have hb' : ∀ i : (Δ[n] : SSet.{u}) _⦋0⦌, ∃ a,
      representedKanVertex p P q R.πA R.evA a ∧ R.φ.app (op ⦋0⦌) a = b'.app (op ⦋0⦌) i := by
    intro i
    exact (mem_fullSubcategory_obj_zero _ _).1 (b.app (op ⦋0⦌) i).property
  have hExists := existsPointwiseOverImageVertices hp P hp₀ preserves q hq R.φ R.φ_base R.evA
    R.evB₀ R.evBZ R.evB_comm R.φ_source R.φ_target b' hb'
  have hBase : (I.hom ≫ F₀) ≫ q = selectedIn Pσ ≫ G := by
    rw [Category.assoc, evaluate_commaBase δ p q R.evB₀ R.evBZ R.evB_comm, ← Category.assoc,
      selectedPullbackIso_inclusion]
  let : InnerFibration q :=
    ((SSet.quasicategoryIsofibrations_iff q).1 (SSet.categoricalFibrations_le_quasicategoryIsofibrations q hq)).1
  let : Y.Quasicategory := quasicategory_of_innerFibration q
  let : InnerFibration (pullback.fst σ p) :=
    ⟨innerFibrations.of_isPullback (IsPullback.of_hasPullback σ p).flip hp.mem⟩
  let : C.Quasicategory := quasicategory_of_innerFibration (pullback.fst σ p)
  let Fᵤ := R.sectionEvaluation b a
  have hEq := R.sectionEvaluation_equations b a
  have hEq₀ : (sourceChange δ p σ ▷ U) ≫ Fᵤ = fst _ U ≫ F₀ := hEq.1
  have hEqZ : Fᵤ ≫ q = fst C U ≫ G := hEq.2
  have hu₀ : (selectedIn Pσ ▷ U) ≫ Fᵤ = fst _ U ≫ I.hom ≫ F₀ := by
    rw [← selectedPullbackIso_inclusion (p := p) P σ, comp_whiskerRight, Category.assoc]
    change I.hom ▷ U ≫ (sourceChange δ p σ ▷ U) ≫ Fᵤ = _
    rw [hEq₀]
    exact whiskerRight_fst_assoc I.hom U F₀
  let fᵤ := (sectionSpaceHomEquiv R.φ₀ b U a).val ≫ R.A₀.ι
  have hfᵤ : fᵤ ≫ R.πA = fst Δ[n] U ≫ σ := R.representedFamilyBase b a
  have huKan : ∀ k : U _⦋0⦌, ∀ x, IsRelativeLeftKanExtensionAt Pσ q
      (lift (𝟙 C) (SSet.const k) ≫ Fᵤ) x :=
    (familyFullIffPointwise hp P hp₀ preserves σ q R.evA fᵤ hfᵤ).1 (fun x ↦
      (mem_fullSubcategory_obj_zero _ _).1
        (((sectionSpaceHomEquiv R.φ₀ b U a).val.app (op ⦋0⦌) x).property))
  obtain ⟨Fᵥ, hFj, hF₀, hFq, hFKan⟩ :=
    extendPointwiseFamily Pσ q hq G (I.hom ≫ F₀) hBase hExists j Fᵤ hu₀ hEqZ huKan
  have hv₀ : (sourceChange δ p σ ▷ V) ≫ Fᵥ = fst _ V ≫ F₀ := by
    apply (cancel_epi (I.hom ▷ V)).1
    rw [← Category.assoc, ← comp_whiskerRight, selectedPullbackIso_inclusion, hF₀]
    exact (whiskerRight_fst_assoc I.hom V F₀).symm
  obtain ⟨f, hf, hfφ, hFᵥ⟩ := existsRepresentedFamily δ p q R.φ R.φ_base R.evA R.evB₀ R.evBZ
    R.evB_comm R.φ_source R.φ_target (fun K s ↦ (R.representsA K s).2) R.determinesB b' Fᵥ hv₀ hFq
  have hKan : ∀ x, representedKanVertex p P q R.πA R.evA (f.app (op ⦋0⦌) x) := by
    apply (familyFullIffPointwise hp P hp₀ preserves σ q R.evA f hf).2
    change ∀ k : V _⦋0⦌, ∀ x, IsRelativeLeftKanExtensionAt Pσ q
      (lift (𝟙 C) (SSet.const k) ≫ evaluateFamily p R.evA f hf) x
    rw [hFᵥ]
    exact hFKan
  obtain ⟨l, hl⟩ := R.liftRepresentedSection b f (by simpa only [b', Category.assoc] using hfφ) hKan
  have he : R.sectionEvaluation b l = Fᵥ := (R.sectionEvaluation_of_representation b l f hf hl).trans hFᵥ
  refine ⟨l, (R.sectionEvaluation_injective (K := U) b) ?_⟩
  exact (R.sectionEvaluation_parameter b l j).trans ((congrArg (fun h ↦ (C ◁ j) ≫ h) he).trans hFj)


private theorem simplexSectionSpacesTrivial (hp : InnerFibration p)
    (hp₀ : IsCocartesianFibration (selectedIn P ≫ p))
    (preserves : ∀ e, IsCocartesianEdge (selectedIn P ≫ p) e →
      IsCocartesianEdge p (e ≫ selectedIn P))
    (hq : categoricalFibrations q) (n : ℕ) (b : Δ[n] ⟶ (R.B₀ : SSet.{u})) :
    trivialKanFibrations (stdSimplex.isTerminalObj₀.from (sectionSpace R.φ₀ b)) := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  intro U V j hj
  let : Mono j := hj
  constructor
  intro a c _
  obtain ⟨l, hl⟩ := R.extendSimplexSection hp hp₀ preserves hq n b j a
  exact CommSq.HasLift.mk' ⟨l, hl, stdSimplex.isTerminalObj₀.hom_ext _ _⟩

end RestrictionData

end SimplexSections


section BoundarySections

open MonoidalCategory CartesianMonoidalCategory MorphismProperty
open LeanFormalizations.Quasicategories
  (sectionSpace sectionSpaceHomEquiv sectionSpaceHomEquiv_comp_restriction sectionSpaceRestriction)

private theorem liftBoundaryVertices {A T K : SSet.{u}} (k : A ⟶ T)
    (hk : Function.Surjective (k.app (op ⦋0⦌))) :
    Function.Surjective ((k ▷ K).app (op ⦋0⦌)) := by
  intro x
  obtain ⟨a, ha⟩ := hk ((fst T K).app _ x)
  let b := (snd T K).app (op ⦋0⦌) x
  refine ⟨SSet.yonedaEquiv (lift (SSet.const a) (SSet.const b)), ?_⟩
  rw [← SSet.yonedaEquiv_comp]
  apply SSet.yonedaEquiv.symm.injective
  simp only [Equiv.symm_apply_apply]
  rw [SSet.yonedaEquiv_symm_zero]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, SSet.const_comp, ha, SSet.const_comp]
  · rw [Category.assoc, whiskerRight_snd, lift_snd, SSet.const_comp]

namespace RestrictionData

variable {X S Y Z : SSet.{u}} {p : X ⟶ S}
  {P : ObjectProperty X.HomotopyCategory} {q : Y ⟶ Z} (R : RestrictionData p P q)

set_option maxHeartbeats 2600000 in
/-- If the shape inclusion contains every vertex, the ambient categorical lift is still
a lift in the selected source, since all of its vertices already occur in the restriction. -/
private theorem categoricalSectionRestriction {T : SSet.{u}} (D₀ : T.Subcomplex)
    (hD₀ : Function.Surjective (D₀.ι.app (op ⦋0⦌))) (b : T ⟶ (R.B₀ : SSet.{u}))
    (hq : categoricalFibrations q) :
    categoricalFibrations (sectionSpaceRestriction D₀.ι R.φ₀ b) := by
  intro U V j hj
  let : Mono j := hj.1
  constructor
  intro a c sq
  let k := D₀.ι
  let b' := b ≫ R.B₀.ι
  let σ := b' ≫ R.πB
  let C := pullback σ p
  let r := pullback.fst σ p
  let σD := k ≫ σ
  let CD := pullback σD p
  let δ := selectedIn P
  let E := fullSubcategory C (pullbackProperty P (pullback.snd σ p))
  let D := D₀.preimage r
  let dT := D₀.fromPreimage r
  let db : IsPullback dT D.ι k r := D₀.isPullback_fromPreimage r
  let dpb := (db.flip.paste_horiz (IsPullback.of_hasPullback σ p).flip).flip
  let di := dpb.isoPullback
  let ei := selectedPullbackIso (p := p) P σ
  let G := evaluate p R.evBZ b' rfl
  let F₀ := evaluate (δ ≫ p) R.evB₀ b' rfl
  let F := R.sectionEvaluation b a
  let F_boundary := R.sectionEvaluation (k ≫ b) c
  let F_D := (di.hom ▷ V) ≫ F_boundary
  let F_E := fst (E : SSet.{u}) V ≫ ei.hom ≫ F₀
  have hk : di.hom ≫ shapeChange p k (σ := σD) rfl = D.ι := by
    apply pullback.hom_ext
    · rw [Category.assoc, shapeChange_fst, ← Category.assoc, dpb.isoPullback_hom_fst,
        db.w]
    · rw [Category.assoc, shapeChange_snd, dpb.isoPullback_hom_snd]
  have hei : ei.hom ≫ sourceChange δ p σ = E.ι := selectedPullbackIso_inclusion P σ
  have hSq := congrArg (R.sectionEvaluation (k ≫ b)) sq.w
  rw [R.sectionEvaluation_shape, R.sectionEvaluation_parameter] at hSq
  have hSq' : (shapeChange p k (σ := σD) rfl ▷ U) ≫ F = CD ◁ j ≫ F_boundary := hSq
  have hFD : (D : SSet.{u}) ◁ j ≫ F_D = D.ι ▷ U ≫ F := by
    change _ ≫ _ ≫ _ = _
    rw [← Category.assoc, whisker_exchange, Category.assoc, ← hSq',
      ← Category.assoc, ← comp_whiskerRight, hk]
  have hF := R.sectionEvaluation_equations b a
  have hF₀ : sourceChange δ p σ ▷ U ≫ F = fst _ U ≫ F₀ := hF.1
  have hBoundary := R.sectionEvaluation_equations (k ≫ b) c
  have hBoundary₀ : sourceChange δ p σD ▷ V ≫ F_boundary =
      fst _ V ≫ evaluate (δ ≫ p) R.evB₀ (k ≫ b') (Category.assoc _ _ _) := hBoundary.1
  have hBoundaryZ : F_boundary ≫ q =
      fst CD V ≫ evaluate p R.evBZ (k ≫ b') (Category.assoc _ _ _) := hBoundary.2
  have hFE : (E : SSet.{u}) ◁ j ≫ F_E = E.ι ▷ U ≫ F := by
    rw [← hei, comp_whiskerRight, Category.assoc]
    change _ = (ei.hom ▷ U) ≫ (sourceChange δ p σ ▷ U) ≫ F
    rw [hF₀, whiskerRight_fst_assoc]
    exact whiskerLeft_fst_assoc _ _ _
  have hF_D_base : F_D ≫ q = fst _ V ≫ D.ι ≫ G := by
    dsimp only [F_D]
    rw [Category.assoc, hBoundaryZ]
    rw [whiskerRight_fst_assoc di.hom V, evaluate_shape p R.evBZ b' rfl k,
      ← Category.assoc di.hom, hk]
  have hF_E_base : F_E ≫ q = fst _ V ≫ E.ι ≫ G := by
    dsimp only [F_E, F₀]
    rw [Category.assoc, Category.assoc, evaluate_commaBase δ p q _ _ R.evB_comm,
      ← Category.assoc ei.hom, hei]
  let u := Subcomplex.homOfLE (inf_le_left : D ⊓ E ≤ D)
  let v := Subcomplex.homOfLE (inf_le_right : D ⊓ E ≤ E)
  have hInc : u ≫ D.ι = v ≫ E.ι := rfl
  have hSel := selectedPullbackMap_isPullback (p := p) P σ
  have hSelw : selectedPullbackMap (p := p) P σ ≫ (δ ≫ p) = E.ι ≫ r ≫ σ :=
    hSel.w.trans (Category.assoc _ _ _)
  have hz : (u ≫ dT) ≫ σD = (v ≫ selectedPullbackMap (p := p) P σ) ≫ (δ ≫ p) := by
    calc
      _ = u ≫ (dT ≫ k) ≫ σ := by simp only [σD, Category.assoc]
      _ = (u ≫ D.ι) ≫ r ≫ σ := by rw [db.w]; simp only [Category.assoc]
      _ = v ≫ E.ι ≫ r ≫ σ := by rw [hInc, Category.assoc]
      _ = _ := by rw [Category.assoc, hSelw]
  let z : ((D ⊓ E : C.Subcomplex) : SSet.{u}) ⟶ pullback σD (δ ≫ p) :=
    pullback.lift (f := σD) (g := δ ≫ p) (u ≫ dT) (v ≫ selectedPullbackMap (p := p) P σ) hz
  have hz₀ : z ≫ sourceChange δ p σD = u ≫ di.hom := by
    apply pullback.hom_ext
    · rw [Category.assoc, sourceChange_fst, pullback.lift_fst, Category.assoc, dpb.isoPullback_hom_fst]
    · rw [Category.assoc, sourceChange_snd, ← Category.assoc, pullback.lift_snd, Category.assoc,
        selectedPullbackMap_inclusion, ← Category.assoc, ← hInc, Category.assoc, Category.assoc,
        dpb.isoPullback_hom_snd]
  have hz₁ : z ≫ shapeChange (δ ≫ p) k (σ := σD) rfl = v ≫ ei.hom := by
    have hepb := (selectedPullbackMap_isPullback (p := p) P σ).flip
    apply pullback.hom_ext
    · rw [Category.assoc, shapeChange_fst, ← Category.assoc, pullback.lift_fst, Category.assoc,
        db.w, ← Category.assoc, hInc, Category.assoc, Category.assoc]
      change _ = v ≫ hepb.isoPullback.hom ≫ _
      rw [hepb.isoPullback_hom_fst]
    · rw [Category.assoc, shapeChange_snd, pullback.lift_snd, Category.assoc]
      change _ = v ≫ hepb.isoPullback.hom ≫ _
      rw [hepb.isoPullback_hom_snd]
  have hDE : u ▷ V ≫ F_D = v ▷ V ≫ F_E := by
    calc
      _ = z ▷ V ≫ (sourceChange δ p σD ▷ V) ≫ F_boundary := by
        dsimp only [F_D]
        rw [← Category.assoc, ← comp_whiskerRight, ← hz₀, comp_whiskerRight, Category.assoc]
      _ = fst _ V ≫ z ≫ evaluate (δ ≫ p) R.evB₀ (k ≫ b') (Category.assoc _ _ _) := by
        rw [hBoundary₀, whiskerRight_fst_assoc]
      _ = _ := by
        rw [evaluate_shape (δ ≫ p) R.evB₀ b' rfl k, ← Category.assoc z, hz₁]
        simp only [F_E, whiskerRight_fst_assoc, Category.assoc, F₀]
  obtain ⟨H, hH, hHD, hHE, hHG⟩ :=
    extendFamilyOnUnion D E q hq G j hj.2 F F_D F_E hFD hFE hDE hF.2 hF_D_base hF_E_base
  have hH₀ : (sourceChange δ p σ ▷ V) ≫ H = fst _ V ≫ F₀ := by
    apply (cancel_epi (ei.hom ▷ V)).1
    rw [← Category.assoc, ← comp_whiskerRight, hei, hHE]
    exact (whiskerRight_fst_assoc ei.hom V F₀).symm
  have hHD' : (shapeChange p k (σ := σD) rfl ▷ V) ≫ H = F_boundary := by
    apply (cancel_epi (di.hom ▷ V)).1
    rw [← Category.assoc, ← comp_whiskerRight, hk, hHD]
  obtain ⟨f, hf, hfφ, hEval⟩ := existsRepresentedFamily δ p q R.φ R.φ_base R.evA R.evB₀ R.evBZ
    R.evB_comm R.φ_source R.φ_target (fun K s ↦ (R.representsA K s).2) R.determinesB b' H hH₀ hHG
  let f_D := (sectionSpaceHomEquiv R.φ₀ (k ≫ b) V c).val ≫ R.A₀.ι
  have hfD : (k ▷ V) ≫ f = f_D := by
    have hfL : ((k ▷ V) ≫ f) ≫ R.πA = fst _ V ≫ σD := by
      rw [Category.assoc, hf, whiskerRight_fst_assoc]
    let fL : { f : (D₀ : SSet.{u}) ⊗ V ⟶ R.A // f ≫ R.πA = fst _ V ≫ σD } :=
      ⟨(k ▷ V) ≫ f, hfL⟩
    let fR : { f : (D₀ : SSet.{u}) ⊗ V ⟶ R.A // f ≫ R.πA = fst _ V ≫ σD } :=
      ⟨f_D, R.representedFamilyBase (k ≫ b) c⟩
    have hh : fL = fR := by
      apply evaluateFamily_injective p R.evA σD (R.representsA _ _).1
      change evaluateFamily p R.evA ((k ▷ V) ≫ f) hfL = F_boundary
      rw [evaluateFamily_shape p R.evA f hf k, hEval]
      exact hHD'
    exact congrArg Subtype.val hh
  have hKan (x : (T ⊗ V) _⦋0⦌) :
      representedKanVertex p P q R.πA R.evA (f.app (op ⦋0⦌) x) := by
    obtain ⟨y, rfl⟩ := liftBoundaryVertices k hD₀ x
    rw [← NatTrans.comp_app_apply, hfD]
    exact (mem_fullSubcategory_obj_zero _ _).1
      (((sectionSpaceHomEquiv R.φ₀ (k ≫ b) V c).val.app (op ⦋0⦌) y).property)
  obtain ⟨l, hl⟩ := R.liftRepresentedSection b f (by simpa only [b', Category.assoc] using hfφ) hKan
  have hl' : R.sectionEvaluation b l = H :=
    (R.sectionEvaluation_of_representation b l f hf hl).trans hEval
  refine CommSq.HasLift.mk' ⟨l, ?_, ?_⟩
  · apply R.sectionEvaluation_injective b
    rw [R.sectionEvaluation_parameter, hl']
    exact hH
  · apply R.sectionEvaluation_injective (k ≫ b)
    rw [R.sectionEvaluation_shape, hl']
    exact hHD'

end RestrictionData

end BoundarySections


section Result

open MonoidalCategory MorphismProperty
open LeanFormalizations.Quasicategories (sectionSpace sectionSpaceHomEquiv sectionSpaceRestriction)

private def sectionSpaceOverInitialIsTerminal {X Y T : SSet.{u}} (p : X ⟶ Y)
    (b : T ⟶ Y) (hT : IsInitial T) : IsTerminal (sectionSpace p b) := by
  let h (K : SSet.{u}) := hT.isInitialObj (tensorRight K)
  refine IsTerminal.ofUniqueHom (fun K ↦ (sectionSpaceHomEquiv p b K).symm
    ⟨(h K).to _, (h K).hom_ext _ _⟩) (fun K g ↦ ?_)
  apply (sectionSpaceHomEquiv p b K).injective
  exact Subtype.ext ((h K).hom_ext _ _)

set_option maxHeartbeats 1000000 in
/-- The corrected relative left Kan pushforward lemma of Higher Algebra 3.4.2.2 for a quasicategory target. -/
public theorem relativeLeftKanPushforwardTrivialFibration : HASpec.relativeLeftKanPushforwardTrivialFibration.{u} := by
  intro X S Y Z hZ p P q X₀ p₀ hp hp₀ hq preserves isA isB A πA evA hA
    B πB evB₀ evBZ hB hBp φ hφπ hφ₀ hφ₁ isKanVertex A₀ B₀
  let R : RestrictionData p P q :=
    { A := A
      πA := πA
      evA := evA
      representsA := hA
      B := B
      πB := πB
      evB₀ := evB₀
      evBZ := evBZ
      evB_comm := hB
      determinesB := fun K s ↦ (hBp K s).1
      φ := φ
      φ_base := hφπ
      φ_source := hφ₀
      φ_target := hφ₁ }
  have hq' : categoricalFibrations q := by
    intro K L i hi
    let : Mono i := hi.1
    exact hq i ((HigherToposTheory.SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences i).2 hi.2)
  let hSimplex := R.simplexSectionSpacesTrivial hp hp₀ preserves hq'
  have hCategorical (n : ℕ) (b : Δ[n] ⟶ (R.B₀ : SSet.{u})) :
      categoricalFibrations (sectionSpaceRestriction (boundary n).ι R.φ₀ b) := by
    cases n with
    | zero =>
      have hInit : IsInitial (∂Δ[0] : SSet.{u}) := by
        rw [boundary_zero]
        exact Subcomplex.isInitialBot
      let r := sectionSpaceRestriction (boundary 0).ι R.φ₀ b
      let t := sectionSpaceOverInitialIsTerminal R.φ₀ ((boundary 0).ι ≫ b) hInit
      let e := t.uniqueUpToIso stdSimplex.isTerminalObj₀
      apply (categoricalFibrations.cancel_right_of_respectsIso r e.hom).1
      have h := hSimplex 0 b
      rw [trivialKanFibrations_eq_rlp_monomorphisms,
        ← categoricalFibrations_inf_categoricalEquivalences] at h
      rw [stdSimplex.isTerminalObj₀.hom_ext (r ≫ e.hom) (stdSimplex.isTerminalObj₀.from _)]
      exact h.1
    | succ n =>
      apply R.categoricalSectionRestriction (boundary (n + 1)) _ b hq'
      intro x
      exact ⟨⟨x, by rw [boundary_obj_eq_univ 0 (n + 1) (Nat.zero_lt_succ _)]; trivial⟩, rfl⟩
  exact ⟨R.φ₀, R.φ₀_inclusion, trivialKanOfSimplexSections R.φ₀ hSimplex hCategorical⟩

end Result

end

end HABook
