module

public import HASpec.Ch04.S05.S01.I006
import all HASpec.Ch04.S02.S02.I012
import all HASpec.Ch04.S05.S01.I001
import all HASpec.Ch04.S05.S01.I003
import all HASpec.Ch04.S05.S01.I006
import all HABook.Ch04.S01.S03.I019
import all HABook.Ch04.S02.S02.I012
import all HABook.Ch04.S02.S02.I016
import all HABook.Ch04.S02.S02.I020
import HABook.Ch04.S05.S01.I003
import all HABook.Ch04.S05.S01.I004
import all HABook.Ch04.S05.S01.I005
import HigherAlgebra.Operad.Product
import HigherAlgebra.Quasicategory.HomotopyPullbackLifts
import HigherAlgebra.Quasicategory.MapsOverBaseChange

open CategoryTheory Limits HigherAlgebra HigherToposTheory Opposite SSet MonoidalCategory
open MonoidalClosed
open HASpec.Ch04S05S01
open HASpec.WeaklyEnriched (IsAInfAlgebra IsAInfModule IsOperadFibration)
open HigherAlgebra.Quasicategory
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence IsCategoricalFibration
  isCategoricalEquivalence_iff_categoricalEquivalences
  isCategoricalFibration_iff_categoricalFibrations)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open scoped Simplicial

universe u

namespace HABook.ModuleComparison

/-- Let `O` be the base change of `p` along `b`. If restriction along `g` is an equivalence on
sections of `O`, then it is an equivalence on the corresponding maps to `C` over `S`. -/
private theorem transport {A C O S T : SSet.{u}} {k : O ⟶ C} {t : O ⟶ T} {p : C ⟶ S} {b : T ⟶ S}
    (sq : IsPullback k t p b) {g : A ⟶ T} {g' : A ⟶ S} (hg : g ≫ b = g')
    {Q₀ : (T ⟶ O) → Prop} {Q₀' : (T ⟶ C) → Prop} {Q₁ : (A ⟶ O) → Prop} {Q₁' : (A ⟶ C) → Prop}
    (h₀ : ∀ F, F ≫ t = 𝟙 T → (Q₀ F ↔ Q₀' (F ≫ k))) (h₁ : ∀ F, F ≫ t = g → (Q₁ F ↔ Q₁' (F ≫ k)))
    {θ : (mapsOverSubcomplex (𝟙 T) t Q₀ : SSet.{u}) ⟶ (mapsOverSubcomplex g t Q₁ : SSet.{u})}
    (hθ : θ ≫ mapsOverInclusion g t Q₁ = mapsOverInclusion (𝟙 T) t Q₀ ≫ (pre g).app O)
    (eθ : IsCategoricalEquivalence θ)
    {Θ : (mapsOverSubcomplex b p Q₀' : SSet.{u}) ⟶ (mapsOverSubcomplex g' p Q₁' : SSet.{u})}
    (hΘ : Θ ≫ mapsOverInclusion g' p Q₁' = mapsOverInclusion b p Q₀' ≫ (pre g).app C) :
    IsCategoricalEquivalence Θ := by
  obtain ⟨e₀, he₀⟩ := exists_mapsOverSubcomplex_iso_of_isPullback sq (Category.id_comp b) h₀
  obtain ⟨e₁, he₁⟩ := exists_mapsOverSubcomplex_iso_of_isPullback sq hg h₁
  have h : Θ = e₀.inv ≫ θ ≫ e₁.hom := by
    have := mono_mapsOverInclusion g' p Q₁'
    apply (cancel_mono (mapsOverInclusion g' p Q₁')).1
    rw [hΘ, Category.assoc, Category.assoc, he₁, reassoc_of% hθ, ← (pre g).naturality k,
      ← Category.assoc _ ((ihom T).map k), ← he₀, Category.assoc e₀.hom, Iso.inv_hom_id_assoc]
  rw [h]
  exact (IsCategoricalEquivalence.of_isIso e₀.inv).comp
    (eθ.comp (IsCategoricalEquivalence.of_isIso e₁.hom))

variable {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u})

private theorem precomp_fst {A B : SSet.{u}} (f : A ⟶ B) {q : B ⟶ FinitePointed.nerve.{u}}
    {r : A ⟶ FinitePointed.nerve.{u}} (w : f ≫ q = r) :
    overMappingSpacePrecomp r q f w p ≫
        pullback.fst ((ihom A).map p) (functionSpaceDiagramPoint r) =
      pullback.fst ((ihom B).map p) (functionSpaceDiagramPoint q) ≫ (pre f).app C := by
  rw [precomp_eq_sectionSpaceRestrictTo]
  exact sectionSpaceRestrictTo_fst _ _ _

private theorem isInertEdge_assoc_iff (e : (Δ[1] : SSet.{u}) ⟶ assocNerve) :
    isInertEdge assocProj e ↔ isInertAssocEdge e := by
  constructor
  · intro he
    obtain ⟨x, y, f, rfl⟩ := NerveSimplices.edge_exists e
    obtain ⟨⟨M, N, g, hg, hi⟩, _⟩ := he
    have eq := NerveSimplices.arrow_eq_of_edge_eq
      ((NerveSimplices.edge_map assocForget f).symm.trans hg)
    obtain rfl : M = assocForget.obj x := (congrArg Arrow.left eq).symm
    obtain rfl : N = assocForget.obj y := (congrArg Arrow.right eq).symm
    obtain rfl := (Arrow.mk_inj _ _).1 eq
    exact ⟨x, y, f, rfl, hi⟩
  · rintro ⟨M, N, f, rfl, hf⟩
    apply ModuleFiber.reflectInert
    rw [show assocToLMMap.{u} = nerveMap assocToLM by rfl,
      Quasicategory.nerveEdge_comp_nerveMap assocToLM]
    exact ModuleFamilyProof.inertOperator _ hf

private theorem isInertEdge_lm_iff (e : (Δ[1] : SSet.{u}) ⟶ lmNerve) :
    isInertEdge lmProj e ↔ isInertLMEdge e := by
  constructor
  · intro he
    obtain ⟨x, y, f, rfl⟩ := NerveSimplices.edge_exists e
    obtain ⟨⟨M, N, g, hg, hi⟩, _⟩ := he
    have eq := NerveSimplices.arrow_eq_of_edge_eq
      ((NerveSimplices.edge_map (lmToAssoc ⋙ assocForget) f).symm.trans hg)
    obtain rfl : M = (lmToAssoc ⋙ assocForget).obj x := (congrArg Arrow.left eq).symm
    obtain rfl : N = (lmToAssoc ⋙ assocForget).obj y := (congrArg Arrow.right eq).symm
    obtain rfl := (Arrow.mk_inj _ _).1 eq
    exact ⟨x, y, f, rfl, hi⟩
  · rintro ⟨M, N, f, rfl, hf⟩
    exact ModuleFamilyProof.inertOperator f hf

private theorem cut_isAInfAlgebra : IsAInfAlgebra assocProj.{u} cutMap := by
  have h := ModuleFiber.cutAlgebra (𝟙 assocNerve.{u}) (𝟙 _)
    ⟨by rw [Category.id_comp, Category.id_comp], fun e he ↦ by
      simpa only [Category.id_comp, Category.comp_id] using he⟩
  simpa only [Category.id_comp, Category.comp_id] using h

private theorem gamma_isAInfModule : IsAInfModule (𝟙 lmNerve.{u}) γMap := by
  have h := (GammaRestriction.restrictSection (𝟙 lmNerve.{u}) (𝟙 lmNerve.{u}) (Category.id_comp _)
    ⟨by rw [Category.id_comp, Category.id_comp], fun e he ↦ by
      simpa only [Category.id_comp, Category.comp_id] using he⟩).2
  rwa [Category.comp_id] at h

variable [C.Quasicategory]

/-- Restriction along `Cut` is an equivalence from associative algebras to `A∞`-algebras. -/
private theorem algToAlgAInf_equivalence (hp : isInfinityOperad C p) :
    IsCategoricalEquivalence (algToAlgAInf p) := by
  have hr : Operad.IsInfinityOperad assocProj.{u} := AssociativeRestriction.assocOperad
  obtain ⟨_, hO, hF, hi⟩ := Operad.IsInfinityOperad.of_isPullback_nerve
    (IsPullback.of_hasPullback p assocProj) hp hr
  have hq : IsOperadFibration assocProj (pullback.snd p assocProj) := ⟨hO, hF⟩
  obtain ⟨θ, hθ, eθ⟩ := HABook.algebrasAInfinityComparison _ _ hq
  refine transport (IsPullback.of_hasPullback p assocProj) (g := cutMap) cutMap_comp_assocProj
    (Q₀' := fun F ↦ ∀ e, isInertAssocEdge e → isInertEdge p (e ≫ F))
    (Q₁' := fun F ↦ ∀ e, isInertDeltaOpEdge e → isInertEdge p (e ≫ F)) ?_ ?_ hθ eθ ?_
  · intro F hF'
    constructor
    · intro h e he
      rw [← Category.assoc]
      exact ((hi _).1 (h.2 e ((isInertEdge_assoc_iff e).2 he))).1
    · refine fun h ↦ ⟨by rw [← Category.assoc, hF', Category.id_comp], fun e he ↦ (hi _).2 ⟨?_, ?_⟩⟩
      · rw [Category.assoc]
        exact h e ((isInertEdge_assoc_iff e).1 he)
      · rw [Category.assoc, hF', Category.comp_id]
        exact he
  · intro F hF'
    constructor
    · intro h e he
      rw [← Category.assoc]
      exact ((hi _).1 (h e he)).1
    · refine fun h e he ↦ (hi _).2 ⟨?_, ?_⟩
      · rw [Category.assoc]
        exact h e he
      · rw [Category.assoc, hF']
        exact cut_isAInfAlgebra e he
  · have hι : algToAlgAInf p ≫ (aInfAlgebras p).ι =
        (assocAlgebras p).ι ≫ overMappingSpacePrecomp cutProj.{u} assocProj.{u} cutMap.{u}
          cutMap_comp_assocProj p := by
      unfold algToAlgAInf overMappingSpacePrecompLift
      exact Subcomplex.lift_ι _ _
    change (algToAlgAInf p ≫ (aInfAlgebras p).ι) ≫ _ = ((assocAlgebras p).ι ≫ _) ≫ _
    rw [hι, Category.assoc, Category.assoc, precomp_fst]

/-- The conditions on a map in the definition of `A∞`-left modules. -/
private def ModuleCondition (p : C ⟶ FinitePointed.nerve.{u})
    (f : deltaOpNerve.{u} ⊗ (Δ[1] : SSet.{u}) ⟶ C) : Prop :=
  (∀ e : (Δ[1] : SSet.{u}) ⟶ deltaOpNerve.{u},
    isInertDeltaOpEdge e → isInertEdge p (e ≫ deltaOpInclOne.{u} ≫ f)) ∧
  (∀ (m n : ℕ) (α : ⦋m⦌ ⟶ ⦋n⦌),
    isInertSimplexHom α → α.toOrderHom (Fin.last m) = Fin.last n →
      isInertEdge p (CartesianMonoidalCategory.lift
        (nerveEdge (𝒜 := AsSmall.{u} SimplexCategoryᵒᵖ)
          (A := AsSmall.up.obj (op ⦋n⦌)) (B := AsSmall.up.obj (op ⦋m⦌)) (AsSmall.up.map α.op))
        (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫
          SSet.const delta1VertexZero.{u}) ≫ f)) ∧
  ∀ n : ℕ, isInertEdge p (CartesianMonoidalCategory.lift
    (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫
      SSet.const (ComposableArrows.mk₀ (AsSmall.up.obj (op ⦋n⦌)) : deltaOpNerve.{u} _⦋0⦌))
    (𝟙 (Δ[1] : SSet.{u})) ≫ f)

/-- Restriction along `γ` is an equivalence from left modules to `A∞`-left modules. -/
private theorem lmodToLModAInf_equivalence (hp : isInfinityOperad C p) :
    IsCategoricalEquivalence (lmodToLModAInf p) := by
  obtain ⟨_, hO, hF, hi⟩ := Operad.IsInfinityOperad.of_isPullback_nerve
    (IsPullback.of_hasPullback p lmProj) hp ModuleFamilyProof.lmOperad
  have hq : IsOperadFibration lmProj (pullback.snd p lmProj) := ⟨hO, hF⟩
  obtain ⟨θ, hθ, eθ⟩ := HABook.leftModulesAInfinityComparison _ _ hq
  obtain ⟨g₁, g₂, g₃⟩ := gamma_isAInfModule.{u}
  rw [Category.id_comp] at g₁ g₂ g₃
  have key : ∀ {F : deltaOpNerve.{u} ⊗ (Δ[1] : SSet.{u}) ⟶ pullback p lmProj},
      F ≫ pullback.snd p lmProj = γMap → ∀ e : (Δ[1] : SSet.{u}) ⟶ _,
        isInertEdge lmProj (e ≫ γMap) →
        (isInertEdge (pullback.snd p lmProj ≫ lmProj) (e ≫ F) ↔
          isInertEdge p (e ≫ F ≫ pullback.fst p lmProj)) := by
    intro F hF' e he
    refine (hi _).trans ?_
    rw [Category.assoc, Category.assoc, hF']
    exact and_iff_left he
  refine transport (IsPullback.of_hasPullback p lmProj) (g := γMap) γMap_comp_lmProj
    (Q₀' := fun F ↦ ∀ e, isInertLMEdge e → isInertEdge p (e ≫ F))
    (Q₁ := IsAInfModule (pullback.snd p lmProj)) (Q₁' := ModuleCondition p)
    (Θ := lmodToLModAInf p) ?_ ?_ hθ eθ ?_
  · intro F hF'
    constructor
    · intro h e he
      rw [← Category.assoc]
      exact ((hi _).1 (h.2 e ((isInertEdge_lm_iff e).2 he))).1
    · refine fun h ↦ ⟨by rw [← Category.assoc, hF', Category.id_comp], fun e he ↦ (hi _).2 ⟨?_, ?_⟩⟩
      · rw [Category.assoc]
        exact h e ((isInertEdge_lm_iff e).1 he)
      · rw [Category.assoc, hF', Category.comp_id]
        exact he
  · intro F hF'
    refine and_congr (forall₂_congr fun e he ↦ ?_) (and_congr
      (forall₅_congr fun m n α hα hl ↦ key hF' _ (g₂ m n α hα hl)) (forall_congr' fun n ↦
        key hF' _ (g₃ n)))
    have := key hF' (e ≫ deltaOpInclOne) (by rw [Category.assoc]; exact g₁ e he)
    simpa only [Category.assoc] using this
  · have hι : lmodToLModAInf p ≫ (aInfLeftModules p).ι =
        (leftModules p).ι ≫ overMappingSpacePrecomp γProj.{u} lmProj.{u} γMap.{u}
          γMap_comp_lmProj p := by
      unfold lmodToLModAInf overMappingSpacePrecompLift
      exact Subcomplex.lift_ι _ _
    change (lmodToLModAInf p ≫ (aInfLeftModules p).ι) ≫ _ = ((leftModules p).ι ≫ _) ≫ _
    rw [hι, Category.assoc, Category.assoc, precomp_fst]

private theorem leftModules_inclusion_fibration [InnerFibration p] :
    categoricalFibrations (leftModules p).ι := by
  let A := overMappingSpace (Over.mk lmProj.{u}) (Over.mk p)
  have : A.Quasicategory :=
    PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration p lmProj
  let P : ObjectProperty A.HomotopyCategory := fun F ↦ ∀ e : (Δ[1] : SSet.{u}) ⟶ lmNerve.{u},
    isInertLMEdge e → isInertEdge p (e ≫ overVertexMap lmProj.{u} p (HomotopyCategory.objEquiv F))
  have : P.IsClosedUnderIsomorphisms := by
    refine ⟨fun {a b} i ha e he ↦ ?_⟩
    have : (Over.mk p).left.Quasicategory := ‹C.Quasicategory›
    obtain ⟨H, _, hH⟩ := exists_homotopy_of_iso
      (X := Over.mk lmProj.{u}) (Y := Over.mk p) (F := HomotopyCategory.objEquiv a)
      (G := HomotopyCategory.objEquiv b) i
    have h := ha e he
    refine ⟨?_, (isCocartesianEdge_comp_iff_of_homotopy (q := p) H hH e).1 h.2⟩
    have h₁ := h.1
    rw [Category.assoc, overVertexMap_comp] at h₁ ⊢
    exact h₁
  exact categoricalFibrations_fullSubcategory_ι P

/-- The algebra that acts on a left module depends on the module by a categorical fibration. -/
private theorem lmodToAlg_fibration [InnerFibration p] (hp : categoricalFibrations p) :
    categoricalFibrations (lmodToAlg p) := by
  have : Mono assocToLMMap.{u} := mono_of_mono_fac ModuleFiber.retractAssoc
  have h := categoricalFibrations_sectionSpaceRestrictTo hp assocToLMMap.{u}
    assocToLMMap_comp_lmProj
  rw [← precomp_eq_sectionSpaceRestrictTo p] at h
  have hcomp := categoricalFibrations.comp_mem _ _ (leftModules_inclusion_fibration p) h
  have hw : lmodToAlg p ≫ (assocAlgebras p).ι =
      (leftModules p).ι ≫ overMappingSpacePrecomp assocProj lmProj assocToLMMap
        assocToLMMap_comp_lmProj p := by
    unfold lmodToAlg overMappingSpacePrecompLift
    exact Subcomplex.lift_ι _ _
  rw [← hw] at hcomp
  intro X Y i hi
  have := hcomp i hi
  refine ⟨fun {f g} sq ↦ ?_⟩
  let ambient : CommSq f i (lmodToAlg p ≫ (assocAlgebras p).ι) (g ≫ (assocAlgebras p).ι) :=
    ⟨by rw [← Category.assoc, sq.w, Category.assoc]⟩
  refine CommSq.HasLift.mk' ⟨ambient.lift, ambient.fac_left, ?_⟩
  apply (cancel_mono (assocAlgebras p).ι).1
  exact (Category.assoc ..).trans ambient.fac_right

end HABook.ModuleComparison

open HABook.ModuleComparison in
/-- Higher Algebra, Corollary 4.5.1.6. Modules over commutative algebras are the left modules over
the underlying associative algebras. The functor to left modules is the strict lift of the functor
of 4.5.1.4 along the equivalence of left modules with `A∞`-left modules. -/
public theorem HABook.commModulesLeftModulesComparison :
    HASpec.commModulesLeftModulesComparison.{u} := by
  intro C _ p hp
  obtain ⟨⟨_⟩, _, _, ⟨_⟩, ⟨_⟩, ⟨_⟩, h⟩ := commModuleToAInfLeftModule C p hp
  have hb := (isCategoricalFibration_iff_categoricalFibrations _).1 h.1
  have hq := (isCategoricalFibration_iff_categoricalFibrations _).1 h.2.1
  have hC : categoricalFibrations p := Operad.HasInertLifts.categoricalFibrations hp.1
  have : InnerFibration p := (innerFibration_nerve_iff_quasicategory p).2 inferInstance
  have : (assocAlgebras p : SSet.{u}).Quasicategory :=
    quasicategory_mapsOverSubcomplex assocProj p
      fun F ↦ ∀ e, isInertAssocEdge e → isInertEdge p (e ≫ F)
  have : (leftModules p : SSet.{u}).Quasicategory :=
    quasicategory_mapsOverSubcomplex lmProj p fun F ↦ ∀ e, isInertLMEdge e → isInertEdge p (e ≫ F)
  have hl := lmodToAlg_fibration p hC
  have sq : CommSq (commModToLModAInf p) (commModulesToCAlg p) (lmodAInfToAlgAInf p)
    (calgToAlg p ≫ algToAlgAInf p) := commModSquare p
  have hsq : IsJoyalHomotopyPullback sq := commModulesHomotopyPullback C p hp
  obtain ⟨Ψ, sq', hsq', hΨ, hfib⟩ := exists_isJoyalHomotopyPullback_strictLift
    (lmodToLModAInf_comp_lmodAInfToAlgAInf p) hl hq
    ((isCategoricalEquivalence_iff_categoricalEquivalences _).1 (lmodToLModAInf_equivalence p hp))
    ((isCategoricalEquivalence_iff_categoricalEquivalences _).1 (algToAlgAInf_equivalence p hp))
    hsq
  refine ⟨Ψ, sq', hsq', hΨ, fun A ↦ ⟨?_, ?_⟩⟩
  · exact (isCategoricalEquivalence_iff_categoricalEquivalences _).2
      (categoricalEquivalences_of_joyalHomotopyPullback hsq' hb hl (T := Δ[0]) (t := SSet.const A)
        (t' := SSet.const ((calgToAlg p).app (op ⦋0⦌) A)) (SSet.const_comp _ _)
        (commModulesOver_isPullback p A) (strictPullback_isPullback _ _)
        (m := commModToLModOver p Ψ sq' A) rfl (stdSimplex.isTerminalObj₀.hom_ext _ _))
  · exact hfib (T := Δ[0]) (t := SSet.const A) (t₁ := SSet.const ((calgToAlg p).app (op ⦋0⦌) A))
      (t₂ := SSet.const ((algToAlgAInf p).app (op ⦋0⦌) ((calgToAlg p).app (op ⦋0⦌) A)))
      (SSet.const_comp _ _) (SSet.const_comp _ _) (j := commModulesOverToCommModules p A)
      (strictPullback_isPullback _ _) (strictPullback_isPullback _ _)
      (m := commModToLModOver p Ψ sq' A)
      (n := lmodToLModAInfOver p ((calgToAlg p).app (op ⦋0⦌) A))
      (m' := commModToLModAInfOver p A) rfl rfl (stdSimplex.isTerminalObj₀.hom_ext _ _) rfl
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
      ((congrArg (· ≫ SSet.const A) (stdSimplex.isTerminalObj₀.hom_ext _ _)).trans
        (commModulesOver_isPullback p A).w.symm)
