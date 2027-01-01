module

public import HASpec.Ch04.S07.S03.I004
import HABook.Ch04.S07.S03.I003
import all HABook.Ch04.S07.S03.I002
import HigherToposTheory.Chapter2.CartesianFiberSequences
import HigherToposTheory.Chapter2.FinalVertexSubcategory
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import all HigherToposTheory.Chapter3.RelativeNerve
import HigherAlgebra.BarrBeck.ComparisonLeftAdjoint.FreeResolution
import all HABook.Ch04.S07.S03.I013
import HigherAlgebra.Quasicategory.MapsOver
import HigherAlgebra.Quasicategory.MapsOverBaseChange
import HigherToposTheory.Chapter4.FullSubcategoryIsofibration
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter4.SectionSpaceGluing
import HigherToposTheory.Chapter5.LimitClosedSectionCategories
import HigherToposTheory.Chapter2.FibrationClasses
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse

open CategoryTheory Limits MonoidalCategory Opposite SSet HigherToposTheory
open HASpec.BarrBeck
open HigherAlgebra.BarrBeck.ComparisonLeftAdjoint
open scoped Simplicial

universe u

namespace HABook.Monadic

variable {C D : SSet.{u}}

/-- The comparison construction of HA 4.7.3.13 applies to every lift, before
imposing the endomorphism condition. -/
private theorem comparison [C.Quasicategory] (G : D ⟶ C)
    (T : (AlgEnd C : SSet.{u}) _⦋0⦌) (x : (LModFunOfMonad C D T) _⦋0⦌)
    (hx : (forgetFun C D).app (op ⦋0⦌)
      ((pullback.fst (restrictFun C D)
        (SSet.const ((AlgEnd C).ι.app (op ⦋0⦌) T) : (Δ[0] : SSet.{u}) ⟶ _)).app (op ⦋0⦌) x) =
      SSet.functionSpaceVertexEquiv D C G) :
    (∃! U : D ⟶ LModObjOfMonad C T, IsInducedModFunctor x U) ∧
      ∀ U : D ⟶ LModObjOfMonad C T, IsInducedModFunctor x U → U ≫ forgetModObj C T = G := by
  refine ⟨exists_inducedModFunctor x, fun U hU ↦ ?_⟩
  rw [inducedModFunctor_comp_forgetModObj x hU, hx, Equiv.symm_apply_apply]

open CartesianMonoidalCategory (fst snd lift)
open HABook.EndomorphismMonad (sectionAtVertex isOperad_lm actionFibration objectFibration)
open LeanFormalizations.Quasicategories (sectionSpaceHomEquiv sectionSpaceHomEquiv_comp_parameter)

noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {K : SSet.{u}}

private abbrev family {X B : SSet.{u}} {p : X ⟶ B} (a : K ⟶ FunOver (𝟙 B) p) :=
  (overMappingSpaceHomEquiv (Over.mk (𝟙 B)) (Over.mk p) K a).val

/-- Evaluate a varying action at a varying object over the same parameter. -/
private def raw (y : K ⟶ D) (a : K ⟶ (LModFun C D : SSet.{u})) :
    K ⟶ FunOver (𝟙 LM.{u}) (ActObjProj C) :=
  (overMappingSpaceHomEquiv (Over.mk (𝟙 LM.{u})) (Over.mk (ActObjProj C)) K).symm
    ⟨lift (snd LM K ≫ y) (family (a ≫ (LModFun C D).ι)) ≫ evalActFun C D, by
      change (_ ≫ evalActFun C D) ≫ ActObjProj C = fst LM K ≫ 𝟙 LM
      erw [Category.assoc, evalActFun_proj, CartesianMonoidalCategory.lift_snd_assoc]
      exact (overMappingSpaceHomEquiv (Over.mk (𝟙 LM.{u})) (Over.mk (ActFunProj C D))
        K (a ≫ (LModFun C D).ι)).property⟩

private theorem raw_family (y : K ⟶ D) (a : K ⟶ (LModFun C D : SSet.{u})) :
    family (raw y a) = lift (snd LM K ≫ y) (family (a ≫ (LModFun C D).ι)) ≫ evalActFun C D := by
  exact congrArg Subtype.val (Equiv.apply_symm_apply _ _)

private theorem raw_range [C.Quasicategory] (y : K ⟶ D)
    (a : K ⟶ (LModFun C D : SSet.{u})) :
    Subcomplex.range (raw y a) ≤ LModObj C := by
  apply range_le_fullSubcategory_of_vertices
  intro k
  change HigherAlgebra.Operad.IsOperadMap (𝟙 LM ≫ lmMap) (ActObjProj C ≫ lmMap)
    (overMap ((raw y a).app _ k))
  rw [Category.id_comp]
  refine ⟨by rw [← Category.assoc, overMap_over, Category.id_comp], fun e he ↦ ?_⟩
  obtain ⟨_, hf, _⟩ := actionFibration C D
  obtain ⟨_, ho, _⟩ := objectFibration C
  have hg : HigherAlgebra.Operad.IsOperadMap (𝟙 LM ≫ lmMap) (ActFunProj C D ≫ lmMap)
      (overMap (a.app _ k).1) := (mem_fullSubcategory_obj_zero _ _).1 (a.app _ k).2
  rw [Category.id_comp] at hg
  have hc := (isOperad_lm.1.isInertEdge_comp_iff hf).1 (hg.2 _ he)
  apply (isOperad_lm.1.isInertEdge_comp_iff ho).2
  refine ⟨by rw [Category.assoc, overMap_over, Category.comp_id]; exact he, ?_⟩
  have hv : overMap ((raw y a).app _ k) =
      lift (SSet.const (y.app _ k)) (overMap (a.app _ k).1) ≫ evalActFun C D := by
    rw [overMap_eq_vertexEquiv, sectionAtVertex]
    change lift (𝟙 LM) (SSet.const k) ≫ family (raw y a) =
      lift _ (overMap ((a ≫ (LModFun C D).ι).app _ k)) ≫ _
    rw [raw_family, overMap_eq_vertexEquiv, sectionAtVertex, ← Category.assoc,
      CartesianMonoidalCategory.comp_lift, CartesianMonoidalCategory.lift_snd_assoc,
      SSet.const_comp]
    rfl
  rw [hv, evalActFun_at_vertex_eq_relativeNerveMap, ← Category.assoc]
  exact isCocartesianEdge_relativeNerveMap (quasicategory_fFun C D) (quasicategory_fObj C)
    _ _ hc.2

private def evaluated [C.Quasicategory] (y : K ⟶ D) (a : K ⟶ (LModFun C D : SSet.{u})) :
    K ⟶ (LModObj C : SSet.{u}) :=
  Subcomplex.lift _ (raw_range y a)

private theorem family_comp {X B L : SSet.{u}} {p : X ⟶ B}
    (b : K ⟶ L) (a : L ⟶ FunOver (𝟙 B) p) :
    family (b ≫ a) = B ◁ b ≫ family a := by
  exact sectionSpaceHomEquiv_comp_parameter p (𝟙 B) a b

private theorem family_inj {X B : SSet.{u}} {p : X ⟶ B}
    {a b : K ⟶ FunOver (𝟙 B) p} (h : family a = family b) : a = b :=
  (overMappingSpaceHomEquiv (Over.mk (𝟙 B)) (Over.mk p) K).injective (Subtype.ext h)

private theorem family_const {X B : SSet.{u}} {p : X ⟶ B} (x : FunOver (𝟙 B) p _⦋0⦌) :
    family (SSet.const x : K ⟶ _) = fst B K ≫ overMap x := by
  have h : (SSet.const x : K ⟶ _) =
      stdSimplex.isTerminalObj₀.from K ≫ SSet.yonedaEquiv.symm x := by
    rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  rw [h, family_comp]
  change _ ≫ (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p (𝟙 B) Δ[0]
    (SSet.yonedaEquiv.symm x)).val = _
  rw [← fst_comp_overMap, CartesianMonoidalCategory.whiskerLeft_fst_assoc]

private theorem evaluated_const [C.Quasicategory] (x : (LModFun C D : SSet.{u}) _⦋0⦌) :
    evaluated (𝟙 D) (SSet.const x) ≫ (LModObj C).ι = inducedRaw x := by
  apply family_inj
  change family (raw (𝟙 D) (SSet.const x)) = _
  rw [raw_family, SSet.const_comp, family_const, Category.comp_id]
  have h : family (inducedRaw x) = (β_ LM D).hom ≫
      (D ◁ overMap x.1) ≫ evalActFun C D := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  rw [h, ← Category.assoc]
  apply congrArg (· ≫ evalActFun C D)
  apply CartesianMonoidalCategory.hom_ext <;> simp
  rfl

private theorem evaluated_natural [C.Quasicategory] {L : SSet.{u}} (b : L ⟶ K)
    (y : K ⟶ D) (a : K ⟶ (LModFun C D : SSet.{u})) :
    b ≫ evaluated y a = evaluated (b ≫ y) (b ≫ a) := by
  apply (cancel_mono (LModObj C).ι).1
  rw [Category.assoc]
  change b ≫ raw y a = raw (b ≫ y) (b ≫ a)
  apply family_inj
  rw [family_comp, raw_family, raw_family, Category.assoc b a,
    ← Category.assoc, CartesianMonoidalCategory.comp_lift,
    CartesianMonoidalCategory.whiskerLeft_snd_assoc]
  exact congrArg (fun z ↦ lift (snd LM L ≫ b ≫ y) z ≫ evalActFun C D)
    (family_comp b (a ≫ (LModFun C D).ι)).symm

open CartesianMonoidalCategory (whiskerRight_fst whiskerRight_snd)

-- As in the fixed-action calculation in I013, all coordinates over Assoc
-- are algebra coordinates. Evaluation leaves each of them unchanged.
set_option maxHeartbeats 600000 in
private theorem evaluated_restrict [C.Quasicategory] (y : K ⟶ D)
    (a : K ⟶ (LModFun C D : SSet.{u})) :
    evaluated y a ≫ restrictObj C = a ≫ restrictFun C D := by
  apply (sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) K).injective
  apply Subtype.ext
  apply (isPullback_endOpToActObj C).hom_ext
  · rw [sectionSpaceHomEquiv_comp_parameter, sectionSpaceHomEquiv_comp_parameter,
      Category.assoc, sectionSpaceHomEquiv_restrictObj_comp_endOpToActObj, ← Category.assoc,
      whisker_exchange, Category.assoc, ← sectionSpaceHomEquiv_comp_parameter]
    have hEval : (sectionSpaceHomEquiv (ActObjProj C) (𝟙 LM.{u}) K
        (evaluated y a ≫ (LModObj C).ι)).val =
        lift (snd LM K ≫ y) (family (a ≫ (LModFun C D).ι)) ≫ evalActFun C D :=
      raw_family y a
    rw [hEval, ← Category.assoc, CartesianMonoidalCategory.comp_lift, CartesianMonoidalCategory.whiskerRight_snd_assoc]
    have hcondFun : ((assocIncl ▷ (LModFun C D : SSet.{u})) ≫
          (sectionSpaceHomEquiv (ActFunProj C D) (𝟙 LM.{u}) _ (LModFun C D).ι).val) ≫
          relativeNerveProjection (FFun C D) =
        fst Assoc (LModFun C D : SSet.{u}) ≫ nerveMap assocToLM := by
      have hfam : (sectionSpaceHomEquiv (ActFunProj C D) (𝟙 LM.{u}) _ (LModFun C D).ι).val ≫
            ActFunProj C D = fst LM (LModFun C D : SSet.{u}) := by
        simpa using (sectionSpaceHomEquiv (ActFunProj C D) (𝟙 LM.{u}) _
          (LModFun C D).ι).property
      rw [Category.assoc, hfam, whiskerRight_fst]; rfl
    let reindFun := (isPullback_relativeNerveReindex assocToLM (FFun C D)).lift
      ((assocIncl ▷ _) ≫ (sectionSpaceHomEquiv (ActFunProj C D) (𝟙 LM.{u}) _
        (LModFun C D).ι).val)
      (fst Assoc _) hcondFun
    have hFunVal : (sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) (LModFun C D : SSet.{u})
          (restrictFun C D)).val = reindFun ≫ relativeNerveMap _ :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have hR : (Assoc ◁ a ≫ reindFun) ≫ relativeNerveReindex assocToLM (FFun C D) =
        assocIncl ▷ K ≫ family (a ≫ (LModFun C D).ι) := by
      dsimp only [reindFun]
      rw [Category.assoc, IsPullback.lift_fst, ← Category.assoc, whisker_exchange,
        Category.assoc, family_comp]
      rfl
    rw [Category.assoc, hFunVal, ← Category.assoc (Assoc ◁ _)]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro p
    let s := (Assoc ◁ a ≫ reindFun).app d p
    have hp : (relativeNerveReindex assocToLM (FFun C D)).app d s =
        (assocIncl ▷ K ≫ family (a ≫ (LModFun C D).ι)).app d p :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hR d) p
    change evalActFunSimplex C D ((snd Assoc K ≫ y).app d p)
      ((assocIncl ▷ K ≫ family (a ≫ (LModFun C D).ι)).app d p) = _
    rw [← hp]
    refine RelativeNerve.Simplex.ext_value rfl fun j ↦ heq_of_eq ?_
    apply SSet.hom_ext
    intro e
    apply ConcreteCategory.hom_ext
    intro t
    apply Subtype.ext
    funext i
    have hgl : ∀ (z : D.obj e) (v : ((ihom C).obj C).obj e ⊕ ((ihom D).obj C).obj e)
        (hv : v.isRight = false),
        Sum.map id (evalFunObj z) v =
          (Sum.inl (getLeft (Sum.inl (getLeft v hv) :
            ((ihom C).obj C).obj e ⊕ PEmpty.{u + 1}) rfl) : ((ihom C).obj C).obj e ⊕ C.obj e) := by
      rintro _ (_ | _) hv
      · rfl
      · cases hv
    exact hgl _ ((s.value j).app e t |>.1 i) ((s.value j).app e t |>.2 i)
  · exact (sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) K
      (evaluated y a ≫ restrictObj C)).property.trans
      (sectionSpaceHomEquiv (EndProj C) (𝟙 Assoc.{u}) K (a ≫ restrictFun C D)).property.symm

open LeanFormalizations.Quasicategories (finalVertices mem_finalVertices_obj_zero
  finalVertices_trivialFibration finalVertices_kanComplex IsFinal)

/-- The final vertices themselves supply the contractible parameter space.
The two given actions are recovered strictly, including the chosen lift of G. -/
private theorem action_family [C.Quasicategory] [D.Quasicategory] (G : D ⟶ C)
    (x₁ x₂ : (LModFun C D : SSet.{u}) _⦋0⦌)
    (h₁ : IsEndomorphismMonad G x₁) (h₂ : IsEndomorphismMonad G x₂) :
    ∃ (J : SSet.{u}) (_ : J.Quasicategory) (a : J ⟶ (LModFun C D : SSet.{u}))
      (i j : J _⦋0⦌), categoricalEquivalences (terminal.from J) ∧
        a.app _ i = x₁ ∧ a.app _ j = x₂ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hf⟩ := HABook.endomorphismMonad C D G
  let X := LModFunOverG C D G
  let p : X ⟶ (LModFun C D : SSet.{u}) :=
    pullback.fst (forgetFun C D) (SSet.const (SSet.functionSpaceVertexEquiv D C G) :
      (Δ[0] : SSet.{u}) ⟶ _)
  have point (x : (LModFun C D : SSet.{u}) _⦋0⦌) (h : IsEndomorphismMonad G x) :
      ∃ z : X _⦋0⦌, IsFinal X z ∧ p.app _ z = x := by
    let z : X _⦋0⦌ := strictFiberVertex (forgetFun C D) x h.1
    have hz : p.app _ z = x := strictFiberVertex_fst _ _ _
    refine ⟨z, hf z ?_, hz⟩
    change IsEndomorphismMonad G (p.app _ z)
    rwa [hz]
  obtain ⟨z, hz, ez⟩ := point x₁ h₁
  obtain ⟨w, hw, ew⟩ := point x₂ h₂
  have hn : ∃ v, IsFinal X v := ⟨z, hz⟩
  let J := (finalVertices X : SSet.{u})
  let : J.KanComplex := finalVertices_kanComplex hn
  exact ⟨J, inferInstance, (finalVertices X).ι ≫ p,
    ⟨z, (mem_finalVertices_obj_zero _).2 hz⟩, ⟨w, (mem_finalVertices_obj_zero _).2 hw⟩,
    SSet.categoricalEquivalence_of_rlp_monomorphisms (finalVertices_trivialFibration hn), ez, ew⟩

private theorem evaluated_endpoint [C.Quasicategory]
    (a : K ⟶ (LModFun C D : SSet.{u})) (i : K _⦋0⦌)
    {T : (AlgEnd C : SSet.{u}) _⦋0⦌} {x : (LModFunOfMonad C D T) _⦋0⦌}
    {U : D ⟶ LModObjOfMonad C T} (hU : IsInducedModFunctor x U)
    (hi : a.app _ i = (pullback.fst (restrictFun C D)
      (SSet.const T.1 : (Δ[0] : SSet.{u}) ⟶ _)).app _ x) :
    lift (𝟙 D) (SSet.const i) ≫ evaluated (fst D K) (snd D K ≫ a) =
      U ≫ pullback.fst (restrictObj C) (SSet.const T.1 : (Δ[0] : SSet.{u}) ⟶ _) := by
  rw [evaluated_natural, CartesianMonoidalCategory.lift_fst,
    CartesianMonoidalCategory.lift_snd_assoc, SSet.const_comp, hi]
  apply (cancel_mono (LModObj C).ι).1
  rw [evaluated_const, Category.assoc]
  exact Eq.symm hU

open HigherAlgebra.Quasicategory (exists_homotopy_of_iso isCocartesianEdge_comp_iff_of_homotopy
  exists_overMappingSpace_iso_of_isPullback)
open MonoidalClosed

/-- Inert preservation is invariant under equivalence of sections. -/
private theorem module_inclusion [C.Quasicategory] :
    categoricalFibrations (LModObj C).ι := by
  obtain ⟨hX, hq, _⟩ := objectFibration C
  let q := ActObjProj C
  let : InnerFibration q := ((isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  let : (FunOver (𝟙 LM.{u}) q).Quasicategory :=
    PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration q (𝟙 LM.{u})
  let P : ObjectProperty (FunOver (𝟙 LM.{u}) q).HomotopyCategory := fun F ↦
    isOperadMap (𝟙 LM ≫ lmMap) (q ≫ lmMap) (overMap (HomotopyCategory.objEquiv F))
  let : P.IsClosedUnderIsomorphisms := by
    constructor
    intro A B i h
    let : (Over.mk q).left.Quasicategory := hX
    obtain ⟨H, -, hH⟩ := exists_homotopy_of_iso (X := Over.mk (𝟙 LM.{u})) (Y := Over.mk q)
      (F := HomotopyCategory.objEquiv A) (G := HomotopyCategory.objEquiv B) i
    change HigherAlgebra.Operad.IsOperadMap (𝟙 LM ≫ lmMap) (q ≫ lmMap)
      (overMap (HomotopyCategory.objEquiv A)) at h
    change HigherAlgebra.Operad.IsOperadMap (𝟙 LM ≫ lmMap) (q ≫ lmMap)
      (overMap (HomotopyCategory.objEquiv B))
    rw [Category.id_comp] at h ⊢
    refine ⟨by rw [← Category.assoc, overMap_over, Category.id_comp], fun e he ↦ ?_⟩
    have hc := (isOperad_lm.1.isInertEdge_comp_iff hq).1 (h.2 _ he)
    apply (isOperad_lm.1.isInertEdge_comp_iff hq).2
    refine ⟨by rw [Category.assoc, overMap_over, Category.comp_id]; exact he, ?_⟩
    rw [overMap_eq_vertexEquiv]
    apply (isCocartesianEdge_comp_iff_of_homotopy (q := q) H hH e).1
    rw [← overMap_eq_vertexEquiv]
    exact hc.2
  exact categoricalFibrations_fullSubcategory_ι P

/-- Restrict sections along Assoc ⟶ LM and identify the restricted action
with the endomorphism operad using its pullback square. -/
private theorem restriction_fibration [C.Quasicategory] :
    categoricalFibrations (restrictObj C) := by
  obtain ⟨_, hq, _⟩ := objectFibration C
  obtain ⟨e, he⟩ := exists_overMappingSpace_iso_of_isPullback (isPullback_endOpToActObj C)
    (Category.id_comp assocIncl)
  let R := sectionSpaceRestrictTo (ActObjProj C) assocIncl (Category.comp_id assocIncl)
  have := HABook.EndomorphismMonad.mono_assocIncl.{u}
  have hR : categoricalFibrations R :=
    categoricalFibrations_sectionSpaceRestrictTo hq.categoricalFibrations_of_arbitrary_base
      assocIncl (Category.comp_id assocIncl)
  have h : restrictObj C ≫ e.hom = (LModObj C).ι ≫ R := by
    apply (sectionSpaceHomEquiv (ActObjProj C) assocIncl _).injective
    apply Subtype.ext
    unfold R
    rw [sectionSpaceHomEquiv_restrictTo]
    change uncurry ((restrictObj C ≫ e.hom) ≫ pullback.fst _ _) = _
    erw [Category.assoc, he, ← Category.assoc, uncurry_natural_right]
    exact sectionSpaceHomEquiv_restrictObj_comp_endOpToActObj C
  rw [← Iso.eq_comp_inv] at h
  rw [h]
  exact categoricalFibrations.comp_mem _ _
    (categoricalFibrations.comp_mem _ _ module_inclusion hR) (categoricalFibrations.of_isIso _)

private theorem endpoint_equivalence (D : SSet.{u}) (i : K _⦋0⦌)
    (hK : categoricalEquivalences (terminal.from K)) :
    categoricalEquivalences (lift (𝟙 D) (SSet.const i)) := by
  let e : (⊤_ SSet.{u}) ≅ 𝟙_ SSet.{u} :=
    terminalIsTerminal.uniqueUpToIso CartesianMonoidalCategory.isTerminalTensorUnit
  have hp : categoricalEquivalences (fst D K) := by
    have h := categoricalEquivalences.comp_mem _ _
      ((categoricalEquivalences.comp_mem _ _ hK (categoricalEquivalences.of_isIso e.hom)).whiskerLeft D)
      (categoricalEquivalences.of_isIso (ρ_ D).hom)
    have he : (D ◁ (terminal.from K ≫ e.hom)) ≫ (ρ_ D).hom = fst D K := by
      change _ ≫ fst D (𝟙_ SSet.{u}) = _
      rw [CartesianMonoidalCategory.whiskerLeft_fst]
    rwa [he] at h
  apply categoricalEquivalences.of_postcomp _ _ hp
  rw [CartesianMonoidalCategory.lift_fst]
  exact categoricalEquivalences.id_mem _

/-- Compare the map into the total pullback with its restriction at one point
of a contractible parameter space. -/
private theorem compare_endpoint {X B : SSet.{u}} [B.Quasicategory] [K.Quasicategory]
    (p : X ⟶ B) (hp : categoricalFibrations p) (b : K ⟶ B)
    (hK : categoricalEquivalences (terminal.from K))
    (H : D ⊗ K ⟶ pullback p b) (hH : H ≫ pullback.snd p b = snd D K)
    (i : K _⦋0⦌) (t : B _⦋0⦌) (hi : b.app _ i = t)
    (U : D ⟶ pullback p (SSet.const t : (Δ[0] : SSet.{u}) ⟶ B))
    (hU : lift (𝟙 D) (SSet.const i) ≫ H ≫ pullback.fst p b =
      U ≫ pullback.fst p (SSet.const t : (Δ[0] : SSet.{u}) ⟶ B)) :
    SimplicialMap.IsCategoricalEquivalence U ↔ categoricalEquivalences H := by
  let r : (Δ[0] : SSet.{u}) ⟶ K := SSet.const i
  let c : (Δ[0] : SSet.{u}) ⟶ B := SSet.const t
  have hr : categoricalEquivalences r := by
    apply categoricalEquivalences.of_postcomp _ _ hK
    let e : (Δ[0] : SSet.{u}) ≅ ⊤_ SSet.{u} :=
      stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal
    rw [terminalIsTerminal.hom_ext (r ≫ terminal.from K) e.hom]
    exact categoricalEquivalences.of_isIso _
  have h : c = r ≫ b := by rw [show r = SSet.const i from rfl, SSet.const_comp, hi]
  let m := pullback.lift (pullback.fst p c) (pullback.snd p c ≫ r)
    (by rw [pullback.condition, Category.assoc, ← h] :
      pullback.fst p c ≫ p = (pullback.snd p c ≫ r) ≫ b)
  have hp' := categoricalFibrations_le_quasicategoryIsofibrations p hp
  have hm : categoricalEquivalences m := by
    refine categoricalEquivalences_of_pullbackMap (IsPullback.of_hasPullback p c).flip
      (IsPullback.of_hasPullback p b).flip hp' hp' (p := 𝟙 B) (q := 𝟙 X) (r := r)
      ?_ ?_ hr (categoricalEquivalences.id_mem _) (categoricalEquivalences.id_mem _) ?_ ?_
    · exact (Category.comp_id _).trans h
    · simp
    · exact pullback.lift_snd _ _ _
    · rw [Category.comp_id]
      exact pullback.lift_fst _ _ _
  let j := lift (𝟙 D) (SSet.const i)
  have hj : categoricalEquivalences j := endpoint_equivalence D i hK
  have he : U ≫ m = j ≫ H := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, hU]
      exact congrArg (U ≫ ·) (pullback.lift_fst _ _ _)
    · rw [Category.assoc, Category.assoc, hH, show j = _ from rfl,
        CartesianMonoidalCategory.lift_snd]
      dsimp only [m, r]
      rw [pullback.lift_snd, SSet.comp_const, SSet.comp_const]
  rw [SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences]
  constructor
  · intro hu
    apply categoricalEquivalences.of_precomp _ _ hj
    rw [← he]
    exact categoricalEquivalences.comp_mem _ _ hu hm
  · intro hh
    apply categoricalEquivalences.of_postcomp _ _ hm
    rw [he]
    exact categoricalEquivalences.comp_mem _ _ hj hh

private theorem restricted_point {T : (AlgEnd C : SSet.{u}) _⦋0⦌}
    (x : (LModFunOfMonad C D T) _⦋0⦌) :
    (restrictFun C D).app (op ⦋0⦌) ((pullback.fst (restrictFun C D)
      (SSet.const T.1 : (Δ[0] : SSet.{u}) ⟶ _)).app _ x) = T.1 := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (pullback.condition (f := restrictFun C D)
      (g := (SSet.const T.1 : (Δ[0] : SSet.{u}) ⟶ _))) (op ⦋0⦌)) x
  rw [SSet.comp_const] at h
  simpa [SSet.const_app] using h

end

end HABook.Monadic

namespace HABook

open Monadic
open CartesianMonoidalCategory (fst snd)

/-- HA 4.7.3.4. Evaluation determines the comparison functor uniquely.
For a right adjoint its being an equivalence is independent of the
endomorphism monad chosen. -/
public theorem monadicFunctor : HASpec.monadicFunctor.{u} := by
  intro C D _ _ G
  refine ⟨comparison G, ?_⟩
  rintro ⟨F, hF⟩
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation F G).1 hF
  refine ⟨(existsEndomorphismMonad C D G F η hη).1, ?_⟩
  intro T₁ T₂ x₁ x₂ U₁ U₂ h₁ h₂ u₁ u₂
  obtain ⟨J, hJ, a, i, j, hc, hi, hj⟩ := action_family G _ _ h₁ h₂
  let b := a ≫ restrictFun C D
  let p := restrictObj C
  let H := pullback.lift (evaluated (fst D J) (snd D J ≫ a)) (snd D J)
    ((evaluated_restrict _ _).trans (Category.assoc _ _ _) :
      evaluated (fst D J) (snd D J ≫ a) ≫ p = snd D J ≫ b)
  obtain ⟨_, hq, _⟩ := HABook.EndomorphismMonad.endFibration C
  let : InnerFibration (EndProj C) :=
    ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hq).1
  let : (FunOver (𝟙 Assoc.{u}) (EndProj C)).Quasicategory :=
    PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration (EndProj C) (𝟙 Assoc.{u})
  have hH : H ≫ pullback.snd p b = snd D J := pullback.lift_snd _ _ _
  have h₁' : b.app _ i = T₁.1 :=
    (congrArg ((restrictFun C D).app (op ⦋0⦌)) hi).trans (restricted_point x₁)
  have h₂' : b.app _ j = T₂.1 :=
    (congrArg ((restrictFun C D).app (op ⦋0⦌)) hj).trans (restricted_point x₂)
  refine (compare_endpoint p restriction_fibration b hc H hH i _ h₁' U₁ ?_).trans
    (compare_endpoint p restriction_fibration b hc H hH j _ h₂' U₂ ?_).symm
  · rw [show H ≫ pullback.fst p b = _ from pullback.lift_fst _ _ _]
    exact evaluated_endpoint a i u₁ hi
  · rw [show H ≫ pullback.fst p b = _ from pullback.lift_fst _ _ _]
    exact evaluated_endpoint a j u₂ hj

end HABook
