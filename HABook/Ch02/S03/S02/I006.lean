module

public import HASpec.Ch02.S03.S02.I006
import HABook.AppB.S00.I020
import HABook.Ch02.S01.S04.I006
import HABook.Ch02.S03.S02.I005
import HigherAlgebra.MarkedSimplicialSet.LocalMappingSpaces
import HigherAlgebra.Operad.Generalized.Basic
import all HigherAlgebra.Operad.Generalized.PullbackFibers
import all HigherAlgebra.Operad.InertCones
import HigherAlgebra.Operad.Generalized.SectionRestriction
import HigherAlgebra.MarkedSimplicialSet.CorrespondenceLeftQuillen
import all HigherAlgebra.MarkedSimplicialSet.CorrespondenceLeftQuillen.IntermediatePattern
import HigherToposTheory.Chapter5.CocartesianClassifyingFunctors
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.MarkedSimplicialSet.CategoricalPattern
import HigherToposTheory.Chapter2.Bifibrations
import HigherAlgebra.Operad.NaturalPreoperad
import HigherToposTheory.Chapter1.BousfieldQuillenTransfer
import HigherToposTheory.Chapter1.SimplicialQuillenAdjunctionCriterion

public section

open CategoryTheory HigherAlgebra HigherAlgebra.Operad HomotopicalAlgebra Limits MorphismProperty Opposite SSet
open HigherToposTheory (IsSimplicialModelCategory LeftBousfieldLocalization
  rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration
  simplicialGeometricWeakEquivalences simplicialGeometricWeakEquivalences_of_trivialKanFibrations
  trivialKanFibrations)
open scoped SSet.modelCategoryQuillen

attribute [local instance] HigherToposTheory.kanQuillenModelCategory

universe u

namespace HABook

private abbrev Preoperads := MarkedOver inertEdges.{u}
open MonoidalCategory
open HigherToposTheory (horn22LeftConeIsoSquare simplicialLeftCone)
open scoped Simplicial

/-- The small family of Remark 2.3.2.4. The two subsets retained by the outgoing
inert maps cover the source and intersect in the subset retained by the diagonal. -/
private abbrev InertSquare : Type u :=
  { σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ FinitePointed.nerve.{u} //
    ∃ (M N M' N' : FinitePointed.{u}) (f : M ⟶ N) (g : M ⟶ M') (h : N ⟶ N') (k : M' ⟶ N'),
      FinitePointed.IsInertPushoutSquare f g h k ∧ IsSquareOf f g h k σ }

private noncomputable def inertSquareCone (a : InertSquare.{u}) :
    simplicialLeftCone (Λ[2, 2] : SSet.{u}) ⟶ FinitePointed.nerve.{u} :=
  horn22LeftConeIsoSquare.hom ≫ a.val

private theorem inertSquarePattern :
    IsCategoricalPattern FinitePointed.nerve.{u} inertEdges Set.univ
      (fun _ : InertSquare.{u} ↦ Λ[2, 2]) inertSquareCone := by
  refine ⟨fun e he ↦ ?_, fun _ _ ↦ trivial, fun a ↦ ⟨fun e ↦ ?_, fun _ ↦ trivial⟩⟩
  · obtain ⟨x, rfl⟩ := (HigherToposTheory.isDegenerateEdge_iff_mem_degenerate e).2 he
    exact const_mem_inertEdges x
  · obtain ⟨_, _, _, _, _, _, _, _, H, hσ⟩ := a.property
    obtain ⟨L, L', m, hm, he⟩ := hσ.exists_isInert H (e ≫ horn22LeftConeIsoSquare.hom)
    exact ⟨L, L', m, (Category.assoc _ _ _).symm.trans he, hm⟩


/-- Apply B.0.20 in the sharp enrichment of the preoperad category. -/
private theorem inertSquareModel :
    ∃ M : ModelCategory Preoperads.{u}, letI := M
      (∀ ⦃X Y : Preoperads.{u}⦄ (f : X ⟶ Y), Cofibration f ↔ Mono f.hom.left.hom) ∧
      IsSimplicialModelCategory.{u} Preoperads.{u} ∧
      ∀ X : Preoperads.{u}, IsFibrant X ↔
        IsPatternFibered inertEdges Set.univ inertSquareCone X.obj := by
  have h := categoricalPatternModelStructure.{u}
  unfold HASpec.categoricalPatternModelStructure at h
  dsimp only at h
  obtain ⟨M, ⟨_, _, hs⟩, ⟨hc, hf⟩, _⟩ :=
    h _ inertEdges Set.univ InertSquare (fun _ ↦ Λ[2, 2]) inertSquareCone inertSquarePattern
  exact ⟨M, hc, hs, hf⟩

open HigherAlgebra.Quasicategory
open HigherAlgebra.MarkedOver.CorrespondenceLeftQuillen
open HigherToposTheory (IsCocartesianEdge ClassifiesCocartesianFibration catInfinity
  uliftLeftConeIso)

/-- The classifier of a square, written on the lifted cone on the horn. -/
private theorem coneClassifier {O : SSet.{u}} (q : O ⟶ FinitePointed.nerve.{u})
    (a : InertSquare.{u})
    {χ : (SSet.uliftFunctor.{u + 1, u}).obj ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶ catInfinity.{u}}
    (hχ : ClassifiesCocartesianFibration (pullback.snd q a.val) χ) :
    IsClassifiedByLimitDiagram (pullback.snd q (inertSquareCone a)) ↔
      HigherToposTheory.IsPullbackSquare
        (HigherToposTheory.RelativeHomotopyBoundary.uliftSquareIso.{u, u + 1}.hom ≫ χ) := by
  have P := isPullback_pullbackPrecompIso q (p := inertSquareCone a) (p' := a.val)
    horn22LeftConeIsoSquare rfl
  rw [isPullbackSquare_uliftSquareIso_iff]
  apply isClassifiedByLimitDiagram_iff
  unfold coneLift
  erw [Category.assoc, Iso.hom_inv_id_assoc]
  exact hχ.of_isPullback P

private theorem generalizedOfFibered (Z : Preoperads.{u})
    (hz : IsPatternFibered inertEdges Set.univ inertSquareCone Z.obj) :
    ∃ (O : SSet.{u}) (_ : O.Quasicategory) (q : O ⟶ FinitePointed.nerve.{u}),
      IsGeneralizedOperad q ∧ Nonempty (Z ≅ naturalPreoperad q) := by
  let q : Z.obj.left.obj ⟶ FinitePointed.nerve.{u} := Z.obj.hom.hom
  let B : HigherToposTheory.MarkedSSet.{u} :=
    ⟨FinitePointed.nerve, inertEdges, const_mem_inertEdges⟩
  let π : Z.obj.left ⟶ B := ⟨q, fun {_} he ↦ Z.property _ he⟩
  obtain ⟨hi, hm, hl⟩ := (leftMarkedAnodyne_rlp_iff π).1
    (leftMarkedAnodyne_rlp_of_hasCocartesianMarking π hz.1)
  have hO : Z.obj.left.obj.Quasicategory :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).1 hi
  have hmark : Z.obj.left.marked = {e | IsInertEdge q e} := Set.ext hm
  have hq : HasInertLifts q := by
    apply (hasInertLifts_iff q).2
    intro x e he hx
    obtain ⟨d, hd, h₁, h₂⟩ := hl x e he hx
    exact ⟨d, (hm d).1 hd, h₁, h₂⟩
  refine ⟨_, hO, q, ⟨hq, ?_, ?_⟩, ?_⟩
  · intro M N M' N' f g h k H σ hσ
    let a : InertSquare := ⟨σ, M, N, M', N', f, g, h, k, H, hσ⟩
    obtain ⟨χ, hχ⟩ := HigherToposTheory.exists_classifiesCocartesianFibration
      (isCocartesianFibration_snd hq H hσ)
    exact ⟨χ, hχ, (coneClassifier q a hχ).1 (hz.2.1 a)⟩
  · intro M N M' N' f g h k H σ τ hσ w ht hl' hr hb
    let a : InertSquare := ⟨σ, M, N, M', N', f, g, h, k, H, hσ⟩
    apply hz.2.2 a (horn22LeftConeIsoSquare.hom ≫ τ) (by erw [Category.assoc, w]; rfl)
    intro e
    refine ⟨by erw [Category.assoc, Category.assoc, w]; rfl,
      HigherToposTheory.isCocartesianEdge_of_isPullback (.of_hasPullback _ _) _ ?_⟩
    rw [pullback.lift_fst]
    erw [← Category.assoc]
    exact isCocartesianEdge_comp_square (q := q) (σ := τ)
      (fun i ↦ by fin_cases i; exact ht; exact hb)
      (fun i ↦ by fin_cases i; exact hl'; exact hr) _
  · have h := (marked_naturalPreoperad q).trans hmark.symm
    have key (Y : Preoperads.{u})
        (hy : (naturalPreoperad Y.obj.hom.hom).obj.left.marked = Y.obj.left.marked) :
        Y = naturalPreoperad Y.obj.hom.hom := by
      obtain ⟨⟨⟨X, m, hc⟩, ⟨⟨⟩⟩, ⟨p, hp⟩⟩, hY⟩ := Y
      have aux : ∀ m' hc' hp' hY', (naturalPreoperad p).obj.left.marked = m' →
          (⟨⟨⟨X, m', hc'⟩, ⟨⟨⟩⟩, ⟨p, hp'⟩⟩, hY'⟩ : Preoperads) = naturalPreoperad p := by
        rintro _ _ _ _ rfl
        rfl
      exact aux m hc hp hY hy
    exact ⟨eqToIso (key Z h)⟩

/-- A locally coCartesian lift over an inert edge is coCartesian, since a
coCartesian lift with the same source exists. -/
private theorem cocartesianOverInert {O : SSet.{u}} [O.Quasicategory]
    {q : O ⟶ FinitePointed.nerve.{u}} (hq : HasInertLifts q)
    {e : (Δ[1] : SSet.{u}) ⟶ O} (he : e ≫ q ∈ inertEdges)
    (hc : IsCocartesianEdgeOver q (e ≫ q) e (𝟙 _)) : IsCocartesianEdge q e := by
  have : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  obtain ⟨M, N, f, hf, hi⟩ := he
  obtain ⟨w, h⟩ := hc
  let t := pullback.lift e (𝟙 _) w
  let a := pullback.fst q (e ≫ q)
  let d := Edge.mk' (SSet.yonedaEquiv t)
  have hd : SSet.yonedaEquiv.symm d.edge = t := Equiv.symm_apply_apply _ _
  have ha : SSet.yonedaEquiv.symm (d.map a).edge = e := by
    change SSet.yonedaEquiv.symm (a.app _ d.edge) = _
    rw [← SSet.yonedaEquiv_symm_comp, hd, show t ≫ a = e from pullback.lift_fst _ _ _]
  have ho := (symm_edge_comp_eq_nerveEdge_iff (p := q) (d.map a) f).1 (by rw [ha, hf])
  obtain ⟨_, c, h₁, h₂⟩ := hq M N f hi _ ho.source
  have sq := IsPullback.of_hasPullback q (e ≫ q)
  have H := isCocartesianEdge_map_of_isPullback sq d (by rw [hd]; exact h) c h₂
    (h₁.trans (ho.symm.trans (ConcreteCategory.congr_hom (congr_app sq.w (op ⦋1⦌)) d.edge)))
  rwa [ha] at H

private theorem fiberedOfGeneralized {O : SSet.{u}} [O.Quasicategory]
    {q : O ⟶ FinitePointed.nerve.{u}} (hq : IsGeneralizedOperad q) :
    IsPatternFibered inertEdges Set.univ inertSquareCone (naturalPreoperad q).obj := by
  have hi : InnerFibration q :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  refine ⟨⟨hi, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro e he
    apply (isCocartesianFibration_pullback_snd_iff q e).2
    intro x hx
    obtain ⟨d, hd, h₁, h₂⟩ := (hasInertLifts_iff q).1 hq.1 x e he hx.symm
    exact ⟨d, h₁, h₂, hd.2.isLocallyCocartesianEdge⟩
  · intro e
    rw [marked_naturalPreoperad]
    exact ⟨fun h ↦ ⟨h.1, (isCocartesianEdgeOver_id_iff q e).2 h.2.isLocallyCocartesianEdge⟩,
      fun h ↦ ⟨h.1, cocartesianOverInert hq.1 h.1 h.2⟩⟩
  · intro e he σ _ w
    rw [marked_naturalPreoperad] at he
    refine ⟨w, HigherToposTheory.isCocartesianEdge_of_isPullback
      (IsPullback.of_hasPullback q σ) _ ?_⟩
    erw [pullback.lift_fst]
    exact he.2
  · intro a
    obtain ⟨_, _, _, _, _, _, _, _, H, hσ⟩ := a.property
    obtain ⟨χ, hχ, hl⟩ := hq.2.1 _ _ _ _ _ _ _ _ H a.val hσ
    exact (coneClassifier q a hχ).2 hl
  · intro a
    change CocartesianSectionsAreLimits q (inertSquareCone a)
    intro s hs hc
    change s ≫ q = horn22LeftConeIsoSquare.hom ≫ a.val at hs
    obtain ⟨_, _, _, _, _, _, _, _, H, hσ⟩ := a.property
    let τ := horn22LeftConeIsoSquare.inv ≫ s
    have w : τ ≫ q = a.val := by
      dsimp only [τ]
      erw [Category.assoc, hs, Iso.inv_hom_id_assoc]
    have ht (t : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) : IsCocartesianEdge q (t ≫ τ) := by
      dsimp only [τ]
      erw [← Category.assoc]
      apply cocartesianOverInert hq.1
      · erw [Category.assoc, hs]
        exact (inertSquarePattern.2.2 a).1 _
      · exact (isCocartesianEdgeOver_id_iff _ _).2
          (hc (t ≫ horn22LeftConeIsoSquare.inv)).isLocallyCocartesianEdge
    have h := hq.2.2 _ _ _ _ _ _ _ _ H a.val τ hσ w (ht _) (ht _) (ht _) (ht _)
    dsimp only [τ] at h
    erw [Iso.hom_inv_id_assoc] at h
    exact h

/-- Test a map by precomposition into naturally marked operads of the chosen kind. -/
private def passesOperadTests
    (P : ∀ ⦃O : SSet.{u}⦄ [O.Quasicategory], (O ⟶ FinitePointed.nerve.{u}) → Prop)
    {X Y : Preoperads.{u}} (f : X ⟶ Y) : Prop :=
  ∀ (O : SSet.{u}) [O.Quasicategory] (p : O ⟶ FinitePointed.nerve.{u}), P p →
    simplicialGeometricWeakEquivalences (eHomWhiskerRight SSet.{u} f (naturalPreoperad p))

private theorem passesOrdinaryTests_of_passesGeneralizedTests {X Y : Preoperads.{u}} (f : X ⟶ Y)
    (h : passesOperadTests (fun {_} [_] p ↦ IsGeneralizedOperad p) f) :
    passesOperadTests (fun {_} [_] p ↦ IsInfinityOperad p) f := by
  intro O inst p hp
  have hGen : IsGeneralizedOperad p :=
    ((operadIffGeneralizedContractibleZero.{u} O p).2 ⟨inst, hp⟩).1.choose_spec
  exact h O p hGen

/-- In a simplicial model of generalized operads, the printed mapping-space test follows from
the cofibrations and the fibrant objects. -/
private theorem generalizedWeakEquivalence_iff [ModelCategory Preoperads.{u}]
    (hS : IsSimplicialModelCategory.{u} Preoperads.{u})
    (hC : ∀ ⦃X Y : Preoperads.{u}⦄ (f : X ⟶ Y), Cofibration f ↔ Mono f.hom.left.hom)
    (hF : ∀ X : Preoperads.{u}, IsFibrant X ↔ ∃ (O : SSet.{u}) (_ : O.Quasicategory)
      (p : O ⟶ FinitePointed.nerve.{u}), IsGeneralizedOperad p ∧
        Nonempty (X ≅ naturalPreoperad p))
    {X Y : Preoperads.{u}} (f : X ⟶ Y) :
    WeakEquivalence f ↔ passesOperadTests (fun {_} [_] p ↦ IsGeneralizedOperad p) f := by
  obtain ⟨T, hT⟩ := hS
  let (A : Preoperads.{u}) : IsCofibrant A :=
    (hC (initial.to A)).2 (MarkedOver.cofibrations_initial const_mem_inertEdges A)
  obtain ⟨d⟩ := (inferInstance : Nonempty (CofibrantBrownFactorization f))
  have mapTrivial {A B Z : Preoperads.{u}} (i : A ⟶ B)
      [Cofibration i] [WeakEquivalence i] [IsFibrant Z] :
      WeakEquivalence (eHomWhiskerRight SSet.{u} i Z) := by
    apply (weakEquivalence_iff _).2
    apply simplicialGeometricWeakEquivalences_of_trivialKanFibrations
    rw [trivialKanFibrations, ← SSet.rlp_monomorphisms]
    exact T.precomp_rlp_monomorphisms_of_trivialCofibration hT i (mem_trivialCofibrations i)
  have mapProjection (Z : Preoperads.{u}) [IsFibrant Z] :
      WeakEquivalence (eHomWhiskerRight SSet.{u} d.p Z) := by
    let := mapTrivial (Z := Z) d.s
    apply weakEquivalence_of_postcomp_of_fac
      (g := eHomWhiskerRight SSet.{u} d.s Z) (fg := 𝟙 _)
    rw [← eHomWhiskerRight_comp, d.s_p, eHomWhiskerRight_id]
  constructor
  · intro h O inst p hp
    let : IsFibrant (naturalPreoperad p) :=
      (hF _).2 ⟨O, inst, p, hp, ⟨Iso.refl _⟩⟩
    let := mapProjection (naturalPreoperad p)
    let := mapTrivial (Z := naturalPreoperad p) d.i
    rw [← d.fac, eHomWhiskerRight_comp]
    exact (weakEquivalence_iff
      (eHomWhiskerRight SSet.{u} d.p (naturalPreoperad p) ≫
        eHomWhiskerRight SSet.{u} d.i (naturalPreoperad p))).1 inferInstance
  · intro h
    suffices WeakEquivalence d.i by
      rw [← d.fac]
      infer_instance
    apply T.weakEquivalence_of_precomp_rlp_monomorphisms hT d.i
    intro Z hZ
    obtain ⟨O, inst, p, hp, ⟨e⟩⟩ := (hF Z).1 hZ
    let hNatural : IsFibrant (naturalPreoperad p) :=
      (hF _).2 ⟨O, inst, p, hp, ⟨Iso.refl _⟩⟩
    have hLocal := (isLocal_leftMarkedAnodyneOver_iff_hasInertLifts
      (Z := naturalPreoperad p)).2
      ⟨(HigherToposTheory.innerFibration_nerve_iff_quasicategory p).2 inst,
        marked_naturalPreoperad p, hp.1⟩
    let : Fibration (eHomWhiskerRight SSet.{u} d.i (naturalPreoperad p)) :=
      MarkedOver.fibration_precomp const_mem_inertEdges hLocal d.i ((hC d.i).1 inferInstance)
    have hMap := (weakEquivalence_iff _).1 (mapProjection (naturalPreoperad p))
    have hComp := h O p hp
    rw [← d.fac, eHomWhiskerRight_comp] at hComp
    have hRestrict := (weakEquivalences SSet.{u}).of_precomp _ _ hMap hComp
    let mapIso (A : Preoperads.{u}) :=
      ((eHomFunctor SSet.{u} Preoperads.{u}).obj (op A)).mapIso e
    let restrictionIso :
        CategoryTheory.Arrow.mk (eHomWhiskerRight SSet.{u} d.i Z) ≅
          CategoryTheory.Arrow.mk (eHomWhiskerRight SSet.{u} d.i (naturalPreoperad p)) :=
      CategoryTheory.Arrow.isoMk (mapIso d.Z) (mapIso X)
        (eHom_whisker_exchange SSet.{u} d.i e.hom)
    exact ((monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff restrictionIso).2
      ((rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration _).2 hRestrict)

/-- The simplicial model and its two characterizing properties in Remark 2.3.2.4. -/
private def HasGeneralizedOperadModel : Prop :=
  ∃ M : ModelCategory Preoperads.{u}, letI := M
    (∀ ⦃X Y : Preoperads.{u}⦄ (f : X ⟶ Y), Cofibration f ↔ Mono f.hom.left.hom) ∧
    IsSimplicialModelCategory.{u} Preoperads.{u} ∧
    ∀ X : Preoperads.{u}, IsFibrant X ↔ ∃ (O : SSet.{u}) (_ : O.Quasicategory)
      (p : O ⟶ FinitePointed.nerve.{u}), IsGeneralizedOperad p ∧
        Nonempty (X ≅ naturalPreoperad p)

private theorem generalizedModel : HasGeneralizedOperadModel.{u} := by
  obtain ⟨M, hc, hs, hf⟩ := inertSquareModel.{u}
  let := M
  refine ⟨M, hc, hs, fun Z ↦ ⟨fun hz ↦ generalizedOfFibered Z ((hf Z).1 hz), ?_⟩⟩
  rintro ⟨O, hO, q, hq, ⟨e⟩⟩
  have : IsFibrant (naturalPreoperad q) := (hf _).2 (fiberedOfGeneralized hq)
  exact isFibrant_of_fibration e.hom

/-- Higher Algebra, Corollary 2.3.2.6. The ordinary operadic model structure
is a localization of the generalized operadic model structure. -/
theorem operadicModelStructureLocalization : HASpec.operadicModelStructureLocalization.{u} := by
  obtain ⟨MGen, hCGen, hSGen, hFGen⟩ := generalizedModel.{u}
  have hWGen ⦃X Y : Preoperads.{u}⦄ (f : X ⟶ Y) :=
    @generalizedWeakEquivalence_iff.{u} MGen hSGen hCGen hFGen X Y f
  obtain ⟨MOp, ⟨hCOp, hWOp, _⟩, _⟩ := preoperadModelStructure.{u}
  let loc : @LeftBousfieldLocalization Preoperads.{u} _ MGen :=
    { model := MOp
      cofibrations_eq := by
        ext X Y f
        exact ⟨fun hf ↦ ((hCGen f).2 ((hCOp f).1 ⟨hf⟩)).mem,
          fun hf ↦ ((hCOp f).2 ((hCGen f).1 ⟨hf⟩)).mem⟩
      weakEquivalences_le := fun _ _ f hf ↦
        ((hWOp f).2 (passesOrdinaryTests_of_passesGeneralizedTests f ((hWGen f).1 ⟨hf⟩))).mem }
  exact ⟨MGen, MOp, ⟨hCGen, hWGen, hFGen⟩, ⟨hCOp, hWOp⟩, loc.identityQuillen,
    fun _ _ f ↦ passesOrdinaryTests_of_passesGeneralizedTests f⟩

end HABook
