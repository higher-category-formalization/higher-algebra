module

public import HASpec.Ch04.S07.S03.I005
import all HABook.Ch04.S07.S03.I002
import HABook.Ch04.S07.S03.I003
import HABook.Ch04.S07.S03.I004
import all HABook.Ch04.S07.S03.I012
import all HABook.Ch04.S07.S03.I013
import HigherAlgebra.Adjunction.UniversalEquivalences
import HigherAlgebra.Module.ForgetfulFibration
import all HigherAlgebra.Module.ModuleColimits
import HigherAlgebra.Operad.BaseChange
import HigherAlgebra.Quasicategories.HomotopyExtension
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import all HigherToposTheory.Chapter5.KappaRightExactSubcategoryColimits
import all HigherToposTheory.Chapter6.InvertedArrowsSmallGeneration
import HigherToposTheory.Chapter6.PresheafToposCotensorExistence
import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms
import HigherToposTheory.Chapter7.SheafStalks

/-!
# HA 4.7.3.5, the ∞-categorical Barr–Beck theorem

We prove Lurie's three-way monadicity equivalence (pp. 685, 687–689):
- `(a) ⇒ (b)` presents `LMod_T(C)` via the endomorphism action `ActObjProj C : ActObj C ⟶ LM`.
- `(b) ⇒ (c)` derives conservativity and preserved split simplicial colimits from HA 4.2.3.2
  and HA 4.7.3.12 (`HABook.leftModuleSplitColimits`).
- `(c) ⇒ (a)` constructs an endomorphism monad (HA 4.7.3.3), obtains a fully faithful left adjoint
  to the comparison functor (HA 4.7.3.13), and concludes equivalence by conservativity.
-/

open CategoryTheory HigherToposTheory HigherAlgebra HigherAlgebra.Operad Limits
  MonoidalCategory MonoidalClosed Opposite SSet
open HigherAlgebra.BarrBeck.ComparisonLeftAdjoint
open HigherAlgebra.Quasicategory (mapsOverSubcomplex)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open HABook.EndomorphismMonad (objectFibration isOperadMap_iso isOperad_lm)
open scoped Simplicial
open HASpec.BarrBeck
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence
  isCategoricalEquivalence_iff_categoricalEquivalences isGeometricEquivalence_iff)

universe u

namespace HABook

/-- Transport a splitting through a homotopy and back along an equivalence of targets. -/
private theorem exists_split_of_areHomotopic_comp {C M : SSet.{u}}
    [C.Quasicategory] [M.Quasicategory] {e : M ⟶ C} (he : IsCategoricalEquivalence e)
    {f : (simplexCategoryNerve.{u}).op ⟶ C} {g : (simplexCategoryNerve.{u}).op ⟶ M}
    (h : AreHomotopic f (g ≫ e)) (W : negInfIndex.{u} ⟶ C)
    (hW : negInfOrdinaryIncl ≫ W = f) :
    ∃ W' : negInfIndex.{u} ⟶ M, negInfOrdinaryIncl ≫ W' = g := by
  obtain ⟨e', h₁, _⟩ := PresheafToposCotensors.exists_homotopyInverse
    ((isCategoricalEquivalence_iff_categoricalEquivalences e).1 he)
  let := HigherAlgebra.BarrBeck.ComparisonLeftAdjoint.mono_negInfOrdinaryIncl.{u}
  have h' : AreHomotopic (negInfOrdinaryIncl ≫ (W ≫ e')) g := by
    rw [← Category.assoc, hW]
    exact (h.comp_right e').trans (by simpa only [Category.assoc, Category.comp_id] using h₁.comp_left g)
  obtain ⟨W', hW', _⟩ := HigherAlgebra.Quasicategories.exists_areHomotopic_extension
    negInfOrdinaryIncl (W ≫ e') h'
  exact ⟨W', hW'⟩

/-- Transport the monad vertex along the pullback of the left action to the algebra colors. -/
private theorem associated_action_algebra {C : SSet.{u}} [C.Quasicategory]
    (T : (AlgEnd C : SSet.{u}) _⦋0⦌) :
    ∃ A : (AlgOver lmMap assocIncl (ActObjProj C) : SSet.{u}) _⦋0⦌,
      let q := ActObjProj C
      let p := EndProj C
      ((AlgOver lmMap assocIncl q).ι ≫ pullback.fst ((ihom Assoc).map q)
        (functionSpaceDiagramPoint assocIncl)).app (op ⦋0⦌) A =
      ((AlgEnd C).ι ≫ pullback.fst ((ihom Assoc).map p) (functionSpaceDiagramPoint (𝟙 Assoc)) ≫
        (ihom Assoc).map (endOpToActObj C)).app (op ⦋0⦌) T := by
  let q := ActObjProj C
  let p := EndProj C
  obtain ⟨hAct, hq⟩ := objectFibration C
  obtain ⟨hEnd, _⟩ := HABook.EndomorphismMonad.endFibration C
  let ea := OperatorModels.assocIso.{u}
  let em := OperatorModels.lmIso.{u}
  let r := associativeInclusion.{u} ≫ leftModuleOperad
  have hA : ea.hom ≫ r = assocMap := by
    exact OperatorModels.assocIso_projection
  have hM : em.inv ≫ lmMap = leftModuleOperad :=
    (Iso.inv_comp_eq em).2 OperatorModels.lmIso_projection.symm
  have hb := ((isOperadMap_iso _ _ ea hA).comp
    (HigherAlgebra.LeftModuleOperators.exists_isOperadicReflection.{u}).choose_spec.1.isOperadMap).comp
    (isOperadMap_iso _ _ em.symm hM)
  have hb' : IsOperadMap assocMap lmMap assocIncl := by
    simpa only [← OperatorModels.lmIso_inclusion, Category.assoc, em, ea, Iso.symm_hom, Iso.hom_inv_id,
      Category.comp_id] using hb
  let j : Assoc.{u} ⟶ HigherAlgebra.BarrBeck.Assoc.{u} :=
    nerveMap HABook.EndomorphismMonad.associative.{u}
  let : IsIso j := HABook.EndomorphismMonad.associative_iso.{u}
  have hr : IsInfinityOperad assocMap.{u} :=
    (HigherAlgebra.BarrBeck.isInfinityOperad_assocMap.of_isIso j rfl).choose_spec
  obtain ⟨i, hi⟩ := exists_relativeAlgebraSubcomplex_iso_of_isPullback
    (isPullback_endOpToActObj C) hr.1 isOperad_lm.1 hb' hq.1 (Category.id_comp assocIncl)
    (by simpa only [Category.id_comp] using IsOperadMap.id assocMap)
  have hEndAlg : AlgEnd C = relativeAlgebraSubcomplex assocMap (𝟙 Assoc) p := by
    change AlgOver assocMap (𝟙 Assoc) p = _
    unfold AlgOver relativeAlgebraSubcomplex mapsOverSubcomplex
    apply congrArg (fullSubcategory (FunOver (𝟙 Assoc) p))
    funext F
    rw [overMap_eq_vertexEquiv]
    rfl
  let a := LeftActionAlgebras.algIso assocIncl q
  let b := SSet.Subcomplex.eqToIso hEndAlg
  let e := b ≪≫ i.symm ≪≫ a.symm
  refine ⟨e.hom.app (op ⦋0⦌) T, ?_⟩
  have ha : a.inv ≫ (AlgOver lmMap assocIncl q).ι =
      (relativeAlgebraSubcomplex lmMap assocIncl q).ι :=
    (Iso.inv_comp_eq a).2 (LeftActionAlgebras.algIso_ι assocIncl q).symm
  have hb₀ : b.hom ≫ (relativeAlgebraSubcomplex assocMap (𝟙 Assoc) p).ι = (AlgEnd C).ι := by
    dsimp only [b]
    rw [SSet.Subcomplex.eqToIso_hom, SSet.Subcomplex.homOfLE_ι]
  have hcomm : e.hom ≫ ((AlgOver lmMap assocIncl q).ι ≫ pullback.fst ((ihom Assoc).map q)
      (functionSpaceDiagramPoint assocIncl)) =
      (AlgEnd C).ι ≫ pullback.fst ((ihom Assoc).map p) (functionSpaceDiagramPoint (𝟙 Assoc)) ≫
        (ihom Assoc).map (endOpToActObj C) := by
    simp only [e, Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [← Category.assoc a.inv, ha]
    change b.hom ≫ i.inv ≫ relativeAlgebraInclusion lmMap assocIncl q = _
    unfold relativeAlgebraInclusion
    erw [← hi, Iso.inv_hom_id_assoc]
    change b.hom ≫ ((relativeAlgebraSubcomplex assocMap (𝟙 Assoc) p).ι ≫ pullback.fst
      ((ihom Assoc).map p) (functionSpaceDiagramPoint (𝟙 Assoc))) ≫ _ = _
    simp only [← Category.assoc, hb₀]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app hcomm (op ⦋0⦌)) T

/-- The two module categories are the same strict fiber in the two restriction models. -/
private theorem action_module_iso {C : SSet.{u}} [C.Quasicategory]
    (T : (AlgEnd C : SSet.{u}) _⦋0⦌) :
    let q := ActObjProj C
    ∃ (A : (AlgOver lmMap assocIncl q : SSet.{u}) _⦋0⦌),
      let pt : (Δ[0] : SSet.{u}) ⟶ _ := SSet.const ((AlgOver lmMap assocIncl q).ι.app (op ⦋0⦌) A)
      ∃ e : LModObjOfMonad C T ≅ pullback (restrictToAlg q) pt,
        e.hom ≫ pullback.fst (restrictToAlg q) pt = pullback.fst (restrictObj C)
          (SSet.const ((AlgEnd C).ι.app (op ⦋0⦌) T) : (Δ[0] : SSet.{u}) ⟶ _) := by
  intro q
  obtain ⟨A, hA⟩ := associated_action_algebra T
  refine ⟨A, ?_⟩
  intro pt
  let p := EndProj C
  let k := endOpToActObj C
  let ip := pullback.fst ((ihom Assoc).map p) (functionSpaceDiagramPoint (𝟙 Assoc))
  let i := ip ≫ (ihom Assoc).map k
  let j := pullback.fst ((ihom Assoc).map q) (functionSpaceDiagramPoint assocIncl)
  let tp : (Δ[0] : SSet.{u}) ⟶ _ := SSet.const ((AlgEnd C).ι.app (op ⦋0⦌) T)
  let : Mono ip := ⟨fun _ _ h ↦ pullback.hom_ext h (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  let : Mono k := (isPullback_endOpToActObj C).mono_fst_of_mono HABook.EndomorphismMonad.mono_assocIncl
  let : Mono i := by dsimp only [i]; infer_instance
  let : Mono j := ⟨fun _ _ h ↦ pullback.hom_ext h (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  have hr : restrictObj C ≫ i = restrictToAlg q ≫ j := by
    apply uncurry_injective
    rw [show restrictToAlg q ≫ j = _ from LeftActionAlgebras.restrictToAlg_fst q]
    rw [show restrictObj C ≫ i = (restrictObj C ≫ ip) ≫ (ihom Assoc).map k from
      (Category.assoc _ _ _).symm, uncurry_natural_right, uncurry_natural_left]
    exact sectionSpaceHomEquiv_restrictObj_comp_endOpToActObj C
  have he : tp ≫ i = pt ≫ j := by
    dsimp only [tp, pt]
    rw [SSet.const_comp, SSet.const_comp]
    exact congrArg SSet.const hA.symm
  obtain ⟨e, he⟩ := FixedAlgebraComparison.pullbackChange (Iso.refl (LModObj C : SSet.{u}))
    (r := restrictObj C) (s := restrictToAlg q) (a := tp) (b := pt) i j
    (by rwa [Iso.refl_hom, Category.id_comp]) he
  exact ⟨e, he.trans (Category.comp_id _)⟩

/-- Identify the module color of the endomorphism action with its underlying category. -/
private theorem action_module_fiber_iso (C : SSet.{u}) :
    let q := ActObjProj C
    let m : (Δ[0] : SSet.{u}) ⟶ LM := SSet.const (nerveEquiv.symm objM)
    ∃ e : pullback q m ≅ C, forgetToFiber q ≫ e.hom = forgetObj C := by
  intro q m
  let pb := isPullback_relativeNerveFiber (FObj C) objM
  have hm : m ≫ lmNerveIso.hom = SSet.const moduleVertex := by
    exact (SSet.const_comp _ _).trans (congrArg SSet.const lmNerveIso_hom_objM)
  have pb' : IsPullback (relativeNerveFiberInclusion (FObj C) objM)
      (stdSimplex.isTerminalObj₀.from _) (actObjLeftModProj C) (SSet.const moduleVertex) := by
    rw [← hm]
    exact ⟨⟨by rw [actObjLeftModProj, ← Category.assoc, pb.w, Category.assoc]⟩,
      ⟨PullbackCone.isLimitOfCompMono _ _ lmNerveIso.hom _ pb.isLimit⟩⟩
  let e := pb.isoPullback.symm ≪≫ pb'.isoPullback ≪≫ moduleFiberIsoC C
  refine ⟨e, ?_⟩
  have he : e.hom = pb.isoPullback.inv ≫ projM (@actOnObj C) (@actOnObj_one C)
      (@actOnObj_mul C) (@actOnObj_nat C) := by
    change pb.isoPullback.inv ≫ pb'.isoPullback.hom ≫ pb'.isoPullback.inv ≫ _ = _
    rw [Iso.hom_inv_id_assoc]
  rw [he, ← Category.assoc]
  unfold forgetObj HASpec.BarrBeck.forgetModule
  congr 1
  apply pb.hom_ext
  · rw [Category.assoc, pb.isoPullback_inv_fst, IsPullback.lift_fst]
    exact pullback.lift_fst _ _ _
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- A monadic comparison gives the required module presentation using the endomorphism action. -/
private theorem action_of_monadic {C D : SSet.{u}} [C.Quasicategory]
    (G : D ⟶ C) (T : (AlgEnd C : SSet.{u}) _⦋0⦌) (U : D ⟶ LModObjOfMonad C T)
    (hU : U ≫ forgetModObj C T = G) (hEq : IsCategoricalEquivalence U) :
    ∃ (O : SSet.{u}) (_ : O.Quasicategory) (q : O ⟶ LM.{u}),
      isOperadCocartesianFibration lmMap q ∧
      ∃ (eC : pullback q (SSet.const (nerveEquiv.symm objM) : (Δ[0] : SSet.{u}) ⟶ LM.{u}) ⟶ C),
        IsCategoricalEquivalence eC ∧
        ∃ (A : (AlgOver lmMap assocIncl q : SSet.{u}) _⦋0⦌),
          let p : (Δ[0] : SSet.{u}) ⟶ _ := SSet.const ((AlgOver lmMap assocIncl q).ι.app (op ⦋0⦌) A)
          ∃ (G' : D ⟶ pullback (restrictToAlg q) p),
            IsCategoricalEquivalence G' ∧
            AreHomotopic G (G' ≫ pullback.fst (restrictToAlg q) p ≫ forgetToFiber q ≫ eC) := by
  obtain ⟨hO, hq⟩ := objectFibration C
  obtain ⟨e, he⟩ := action_module_fiber_iso C
  obtain ⟨A, k, hk⟩ := action_module_iso T
  refine ⟨ActObj C, hO, ActObjProj C, hq, e.hom, IsCategoricalEquivalence.of_isIso _, A,
    U ≫ k.hom, hEq.comp (IsCategoricalEquivalence.of_isIso _), ?_⟩
  have hforget : k.hom ≫ pullback.fst _ _ ≫ forgetToFiber (ActObjProj C) ≫ e.hom =
      forgetModObj C T := by
    rw [← Category.assoc k.hom, hk, he]
  rw [Category.assoc U, hforget, hU]
  exact AreHomotopic.refl _

private theorem equivalence_edge_iff_comp {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    {e : X ⟶ Y} (he : IsCategoricalEquivalence e) (f : (Δ[1] : SSet.{u}) ⟶ X) :
    IsEquivalenceEdge f ↔ IsEquivalenceEdge (f ≫ e) :=
  (FunctorEquivalenceTest.isEquivalenceEdge_comp_iff ((isGeometricEquivalence_iff e).1 he).1 f).symm

/-- A fixed-algebra module presentation supplies conservativity and preserved split colimits. -/
private theorem split_colimits_of_action {C D O : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    [O.Quasicategory] (q : O ⟶ LM.{u}) (hq : isOperadCocartesianFibration lmMap q)
    (A : (AlgOver lmMap assocIncl q : SSet.{u}) _⦋0⦌) :
    let p : (Δ[0] : SSet.{u}) ⟶ _ := SSet.const ((AlgOver lmMap assocIncl q).ι.app (op ⦋0⦌) A)
    let M := OperatorModels.listFiber q
    let LModA := pullback (restrictToAlg q) p
    let θ : LModA ⟶ M := pullback.fst (restrictToAlg q) p ≫ forgetToFiber q
    ∀ (G : D ⟶ C) (U : D ⟶ LModA) (eC : M ⟶ C),
      IsCategoricalEquivalence U → IsCategoricalEquivalence eC → AreHomotopic G (U ≫ θ ≫ eC) →
      (∀ f : (Δ[1] : SSet.{u}) ⟶ D, IsEquivalenceEdge f ↔ IsEquivalenceEdge (f ≫ G)) ∧
      (∀ V : (simplexCategoryNerve.{u}).op ⟶ D,
        (∃ W : negInfIndex.{u} ⟶ C, negInfOrdinaryIncl ≫ W = V ≫ G) →
        (∃ c : simplicialRightCone (simplexCategoryNerve.{u}).op ⟶ D,
          simplicialJoinInl _ (Δ[0] : SSet.{u}) ≫ c = V ∧ IsColimitDiagram c) ∧
        (∀ c : simplicialRightCone (simplexCategoryNerve.{u}).op ⟶ D,
          simplicialJoinInl _ (Δ[0] : SSet.{u}) ≫ c = V →
          IsColimitDiagram c → IsColimitDiagram (c ≫ G))) := by
  intro p M LModA θ G U eC hU heC hG
  let q' := q ≫ OperatorModels.lmIso.hom
  have hq' : IsCocartesianFibration q' := (OperatorModels.isCocartesianFibration_iff q).2 hq.1
  have hX : IsInfinityOperad (q' ≫ leftModuleOperad) := by
    unfold q'
    rw [Category.assoc, OperatorModels.lmIso_projection]
    exact hq.2.1
  obtain ⟨a, k, hk⟩ := FixedAlgebraComparison.fixedComparison q A
  let m := OperatorModels.moduleFiberIso q
  let := quasicategory_moduleFiber hq'
  let : M.Quasicategory := quasicategory_of_iso m
  let := innerFibration_forgetModule hq'
  let : (LeftModulesOver q' a).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd (HigherAlgebra.forgetModule q') (SSet.const a))
  let : LModA.Quasicategory := quasicategory_of_iso k
  have hθ (f : (Δ[1] : SSet.{u}) ⟶ LModA) : IsEquivalenceEdge f ↔ IsEquivalenceEdge (f ≫ θ) := by
    refine ⟨fun hf ↦ UniversalToposSheafMorphisms.IsEquivalenceEdge.comp_functor hf θ, fun hf ↦ ?_⟩
    apply (equivalence_edge_iff_comp (IsCategoricalEquivalence.of_isIso k.hom) f).2
    apply isEquivalenceEdge_of_underlyingModuleOver hq' hX
    rw [Category.assoc, ← hk, ← Category.assoc]
    exact UniversalToposSheafMorphisms.IsEquivalenceEdge.comp_functor hf m.hom
  constructor
  · intro f
    calc
      IsEquivalenceEdge f ↔ IsEquivalenceEdge (f ≫ U) := equivalence_edge_iff_comp hU f
      _ ↔ IsEquivalenceEdge ((f ≫ U) ≫ θ) := hθ _
      _ ↔ IsEquivalenceEdge (((f ≫ U) ≫ θ) ≫ eC) := equivalence_edge_iff_comp heC _
      _ ↔ IsEquivalenceEdge (f ≫ G) := by
        simpa only [Category.assoc] using (isEquivalenceEdge_iff_of_areHomotopic (hG.comp_left f)).symm
  · intro V hV
    obtain ⟨W, hW⟩ := hV
    have hV' : AreHomotopic (V ≫ G) (((V ≫ U) ≫ θ) ≫ eC) := by
      simpa only [Category.assoc] using hG.comp_left V
    obtain ⟨W', hW'⟩ := exists_split_of_areHomotopic_comp heC hV' W hW
    obtain ⟨⟨c, hc, hcol⟩, _, hpres⟩ := leftModuleSplitColimits O q hq A (V ≫ U) ⟨W', hW'⟩
    obtain ⟨U', h₁, h₂⟩ := PresheafToposCotensors.exists_homotopyInverse hU.categoricalEquivalences
    have hBack : IsColimitDiagram (c ≫ U') := by
      apply (isColimitDiagram_comp_iff_of_isCategoricalEquivalence hU (c ≫ U')).1
      apply (isColimitDiagram_iff_of_areHomotopic (q := c) ?_).2 hcol
      have h := h₂.comp_left c
      erw [Category.comp_id] at h
      erw [Category.assoc]
      exact h
    have hBase : AreHomotopic (simplicialJoinInl _ (Δ[0] : SSet.{u}) ≫ (c ≫ U')) V := by
      erw [← Category.assoc, hc, Category.assoc]
      simpa only [Category.comp_id] using h₁.comp_left V
    obtain ⟨d, hd, hdcol, _⟩ := exists_colimitDiagram_of_areHomotopic_base hBase (c ≫ U') rfl hBack
    refine ⟨⟨d, hd, hdcol⟩, fun b hb hbcol ↦ ?_⟩
    have hBU := (isColimitDiagram_comp_iff_of_isCategoricalEquivalence hU b).2 hbcol
    have hBθ : IsColimitDiagram ((b ≫ U) ≫ θ) :=
      hpres (b ≫ U) (by erw [← Category.assoc, hb]) hBU
    have hBC := (isColimitDiagram_comp_iff_of_isCategoricalEquivalence heC _).2 hBθ
    apply (isColimitDiagram_iff_of_areHomotopic (hG.comp_left b)).2
    erw [← Category.assoc b, ← Category.assoc (b ≫ U)]
    exact hBC

/-- Higher Algebra, Theorem 4.7.3.5. A right adjoint is monadic exactly when it has a
compatible module presentation, or equivalently when it is conservative and preserves the
colimits of its split simplicial objects, which must exist. -/
public theorem barrBeckLurie : HASpec.barrBeckLurie.{u} := by
  unfold HASpec.barrBeckLurie
  intro C D _ _ G F hF
  tfae_have 1 → 2 := by
    rintro ⟨T, Gbar, U, hGbar, hU, hEq⟩
    exact action_of_monadic G T U (((monadicFunctor C D G).1 T Gbar hGbar.1).2 U hU) hEq
  tfae_have 2 → 3 := by
    rintro ⟨O, hO, q, hq, eC, heC, A, U, hU, hG⟩
    apply split_colimits_of_action q hq A G U eC hU heC
    simpa only [Category.assoc] using hG
  tfae_have 3 → 1 := by
    rintro ⟨hG, hsplit⟩
    obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation F G).1 hF
    obtain ⟨T, Gbar, hGbar⟩ := (existsEndomorphismMonad C D G F η hη).1
    obtain ⟨⟨U, hU, _⟩, hcomp⟩ := (monadicFunctor C D G).1 T Gbar hGbar.1
    obtain ⟨L, hL, hff⟩ := monadicComparisonHasFullyFaithfulLeftAdjoint C D G F hF T Gbar
      hGbar hsplit U hU
    let := HigherAlgebra.BarrBeck.ComparisonLeftAdjoint.quasicategory_lModObjOfMonad C T
    refine ⟨T, Gbar, U, hGbar, hU,
      (HigherAlgebra.Adjunction.isCategoricalEquivalence_iff_of_fullyFaithfulLeftAdjoint hL hff).2 ?_⟩
    intro f
    refine ⟨fun hf ↦ UniversalToposSheafMorphisms.IsEquivalenceEdge.comp_functor hf U, fun hf ↦ (hG f).2 ?_⟩
    rw [← hcomp U hU, ← Category.assoc]
    exact UniversalToposSheafMorphisms.IsEquivalenceEdge.comp_functor hf (forgetModObj C T)
  tfae_finish

end HABook
