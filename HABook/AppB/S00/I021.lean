module

public import HASpec.AppB.S00.I021

import HigherAlgebra.MarkedSimplicialSet.CategoricalPattern
import HigherAlgebra.MarkedSimplicialSet.LocalFibrations
import HigherAlgebra.MarkedSimplicialSet.LocalMappingSpaces
import HigherAlgebra.SimplicialCategory.Recognition
import HigherToposTheory.Appendix.TerminalExtension
import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
import Mathlib.AlgebraicTopology.ModelCategory.FundamentalLemma
import Mathlib.AlgebraicTopology.ModelCategory.Transport

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty SSet
open HigherAlgebra HigherAlgebra.MarkedOver HigherAlgebra.Quasicategory
open HigherAlgebra.SimplicialCategory
open HigherToposTheory HigherToposTheory.MarkedSSet
open scoped Simplicial

universe u v

namespace HABook

private abbrev allEdges (S : SSet.{u}) : Set ((Δ[1] : SSet.{u}) ⟶ S) := Set.univ

private theorem canonicalMarking_iff {S : SSet.{u}} (X : MarkedSSetOver S) :
    HasCocartesianMarking (allEdges S) Set.univ X ↔
      IsCocartesianFibration X.hom.hom ∧
        ∀ e, e ∈ X.left.marked ↔ IsCocartesianEdge X.hom.hom e := by
  constructor
  · intro h
    have := h.1
    have hf := isCocartesianFibration_of_triangles X.hom.hom (fun e ↦ h.2.1 e trivial)
      (fun e σ he w ↦ h.2.2.2 e ((h.2.2.1 e).2
        ⟨trivial, (isCocartesianEdgeOver_id_iff _ _).2 he⟩) σ trivial w)
    refine ⟨hf, fun e ↦ (h.2.2.1 e).trans ?_⟩
    rw [and_iff_right (Set.mem_univ _), isCocartesianEdgeOver_id_iff]
    exact ⟨isCocartesianEdge_of_isLocallyCocartesianEdge hf,
      IsCocartesianEdge.isLocallyCocartesianEdge⟩
  · rintro ⟨hf, hm⟩
    have baseChange {B : SSet.{u}} (b : B ⟶ S) :
        IsCocartesianFibration (pullback.snd X.hom.hom b) :=
      isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback X.hom.hom b) hf
    refine ⟨((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hf).1, fun b _ ↦ baseChange b, fun e ↦ ?_,
      fun e he σ _ w ↦ IsCocartesianEdgeOver.of_isLocallyCocartesianEdge (baseChange σ) w
        ((hm e).1 he).isLocallyCocartesianEdge⟩
    rw [and_iff_right (Set.mem_univ _), isCocartesianEdgeOver_id_iff, hm]
    exact ⟨IsCocartesianEdge.isLocallyCocartesianEdge,
      isCocartesianEdge_of_isLocallyCocartesianEdge hf⟩

private theorem canonicalMarking_iff_opposite_lifts {S : SSet.{u}} (X : MarkedSSetOver S) :
    HasCocartesianMarking (allEdges S) Set.univ X ↔
      markedAnodyne.rlp (oppositeFunctor.map X.hom) := by
  rw [canonicalMarking_iff, ← leftMarkedAnodyne_rlp_iff_oppositeFunctor,
    leftMarkedAnodyne_rlp_iff, isCocartesianFibration_iff_exists_isCocartesianEdge]
  constructor
  · rintro ⟨⟨hi, hl⟩, hm⟩
    refine ⟨hi, fun e ↦ (hm e).trans (and_iff_right (Set.mem_univ _)).symm, ?_⟩
    intro x e _ h
    obtain ⟨a, ha, hw, hc⟩ := hl e x h.symm
    exact ⟨a, (hm a).2 hc, ha, hw⟩
  · rintro ⟨hi, hm, hl⟩
    refine ⟨⟨hi, ?_⟩, fun e ↦ (hm e).trans (and_iff_right (Set.mem_univ _))⟩
    intro e x h
    obtain ⟨a, ha, hs, hw⟩ := hl x e trivial h.symm
    exact ⟨a, hs, hw, ((hm a).1 ha).2⟩

-- A cylinder for the second model still has a cofibration as its pair of inclusions.
-- It therefore maps to a very good cylinder for the first model.
private theorem leftHomotopyRel_of_same_cofibrations {C : Type u} [Category.{v} C]
    {M N : ModelCategory C}
    (hc : @cofibrations C _ M.categoryWithCofibrations = @cofibrations C _ N.categoryWithCofibrations)
    {X Y : C} {f g : X ⟶ Y} (hY : letI := M; IsFibrant Y)
    (h : @LeftHomotopyRel C _ M.categoryWithWeakEquivalences X Y f g) :
    @LeftHomotopyRel C _ N.categoryWithWeakEquivalences X Y f g := by
  let := M
  let : IsFibrant Y := hY
  obtain ⟨P, hPg, ⟨hP⟩⟩ := h.exists_very_good_cylinder
  obtain ⟨Q, hQ⟩ := (show letI := N; ∃ Q : Cylinder X, Q.IsVeryGood from
    letI := N; Cylinder.exists_very_good X)
  have hQc : (letI := N; cofibrations C Q.i) := by
    let := N
    let : Q.IsVeryGood := hQ
    exact mem_cofibrations _
  have : Cofibration Q.i := (cofibration_iff _).2 (hc.symm ▸ hQc)
  let : P.IsVeryGood := hPg
  have sq : CommSq (coprod.desc P.i₀ P.i₁) Q.i P.π Q.π := ⟨by
    apply coprod.hom_ext <;> simp⟩
  refine ⟨Q, ⟨{ h := sq.lift ≫ hP.h, h₀ := ?_, h₁ := ?_ }⟩⟩
  · have h₀ := coprod.inl ≫= sq.fac_left
    simpa only [Category.assoc, Q.inl_i_assoc, coprod.inl_desc, hP.h₀] using
      congrArg (· ≫ hP.h) h₀
  · have h₁ := coprod.inr ≫= sq.fac_left
    simpa only [Category.assoc, Q.inr_i_assoc, coprod.inr_desc, hP.h₁] using
      congrArg (· ≫ hP.h) h₁

-- Test the localized arrow against fibrant objects, where both localizations compute
-- morphisms by the same left homotopy relation.
private theorem weakEquivalences_le_of_same_cofibrations_fibrant {C : Type u} [Category.{v} C]
    {M N : ModelCategory C}
    (hc : @cofibrations C _ M.categoryWithCofibrations = @cofibrations C _ N.categoryWithCofibrations)
    (hcof : ∀ Z : C, letI := M; IsCofibrant Z)
    (hf : ∀ Z : C, (letI := M; IsFibrant Z) ↔ (letI := N; IsFibrant Z)) :
    @weakEquivalences C _ M.categoryWithWeakEquivalences ≤
      @weakEquivalences C _ N.categoryWithWeakEquivalences := by
  intro X Y f h
  let P := @MorphismProperty.Q C _ (@weakEquivalences C _ M.categoryWithWeakEquivalences)
  let Q := @MorphismProperty.Q C _ (@weakEquivalences C _ N.categoryWithWeakEquivalences)
  have hcofN (Z : C) : letI := N; IsCofibrant Z := by
    let := M
    have hZ := (cofibration_iff (initial.to Z)).1 (inferInstanceAs (Cofibration (initial.to Z)))
    let := N
    exact (cofibration_iff (initial.to Z)).2 (hc ▸ hZ)
  have hP : IsIso (P.map f) := Localization.inverts P _ f h
  have map_surj (Z : C) (hz : letI := N; IsFibrant Z) (A : C) :
      Function.Surjective (Q.map : (A ⟶ Z) → _) := by
    let := N
    let : IsFibrant Z := hz
    let : IsCofibrant A := hcofN A
    exact map_surjective_of_isLocalization Q A Z
  have map_eq (Z : C) (hz : letI := N; IsFibrant Z) {A : C} (a b : A ⟶ Z) :
      Q.map a = Q.map b ↔ P.map a = P.map b := by
    have P_eq : (letI := M; LeftHomotopyRel a b) ↔ P.map a = P.map b := by
      let := M
      let : IsFibrant Z := (hf Z).2 hz
      let : IsCofibrant A := hcof A
      exact LeftHomotopyRel.iff_map_eq P A Z
    have Q_eq : (letI := N; LeftHomotopyRel a b) ↔ Q.map a = Q.map b := by
      let := N
      let : IsFibrant Z := hz
      let : IsCofibrant A := hcofN A
      exact LeftHomotopyRel.iff_map_eq Q A Z
    exact Q_eq.symm.trans ((⟨leftHomotopyRel_of_same_cofibrations hc.symm hz,
      leftHomotopyRel_of_same_cofibrations hc ((hf Z).2 hz)⟩ : _ ↔ _).trans P_eq)
  have precomp_bijective (Z : C) (hz : letI := N; IsFibrant Z) :
      Function.Bijective (fun g : Q.obj Y ⟶ Q.obj Z ↦ Q.map f ≫ g) := by
    constructor
    · intro g g' he
      obtain ⟨a, rfl⟩ := map_surj Z hz Y g
      obtain ⟨b, rfl⟩ := map_surj Z hz Y g'
      change Q.map f ≫ Q.map a = Q.map f ≫ Q.map b at he
      rw [← Q.map_comp, ← Q.map_comp, map_eq Z hz, P.map_comp, P.map_comp] at he
      exact (map_eq Z hz a b).2 ((cancel_epi (P.map f)).1 he)
    · intro g
      obtain ⟨a, rfl⟩ := map_surj Z hz X g
      have hsurj : ∃ b : Y ⟶ Z, P.map b = inv (P.map f) ≫ P.map a := by
        let := M
        let : IsFibrant Z := (hf Z).2 hz
        let : IsCofibrant Y := hcof Y
        exact map_surjective_of_isLocalization P Y Z _
      obtain ⟨b, hb⟩ := hsurj
      refine ⟨Q.map b, ?_⟩
      change Q.map f ≫ Q.map b = Q.map a
      rw [← Q.map_comp, map_eq Z hz, P.map_comp, hb, IsIso.hom_inv_id_assoc]
  let := N
  have : IsIso (Q.map f) := by
    apply isIso_of_coyoneda_map_bijective
    intro Z
    let A := Q.objPreimage Z
    let e := Q.objObjPreimageIso Z
    let B := FibrantObject.HoCat.resolutionObj A
    let r := FibrantObject.HoCat.iResolutionObj A
    have hQr : IsIso (Q.map r) := Localization.inverts Q _ r (mem_weakEquivalences _)
    let z : Z ≅ Q.obj B := e.symm ≪≫ asIso (Q.map r)
    have hb := (Iso.homCongr (Iso.refl (Q.obj X)) z.symm).bijective.comp
      ((precomp_bijective B inferInstance).comp
        (Iso.homCongr (Iso.refl (Q.obj Y)) z).bijective)
    convert hb using 1
    funext g
    change Q.map f ≫ g = (𝟙 _ ≫ (Q.map f ≫ 𝟙 _ ≫ g ≫ z.hom) ≫ z.inv)
    simp
  exact (weakEquivalence_iff _).1
    ((HigherToposTheory.weakEquivalence_iff_localization_isIso f).2 inferInstance)

private theorem modelCategory_eq_of_cofibrations_fibrant {C : Type u} [Category.{v} C]
    {M N : ModelCategory C}
    (hc : @cofibrations C _ M.categoryWithCofibrations = @cofibrations C _ N.categoryWithCofibrations)
    (hcof : ∀ Z : C, letI := M; IsCofibrant Z)
    (hf : ∀ Z : C, (letI := M; IsFibrant Z) ↔ (letI := N; IsFibrant Z)) : M = N := by
  apply HigherAlgebra.SimplicialCategory.modelCategory_eq_of_cofibrations_weakEquivalences hc
  apply le_antisymm (weakEquivalences_le_of_same_cofibrations_fibrant hc hcof hf)
  refine weakEquivalences_le_of_same_cofibrations_fibrant hc.symm (fun Z ↦ ?_) (fun Z ↦ (hf Z).symm)
  let := M
  let : IsCofibrant Z := hcof Z
  have hZ := mem_cofibrations (initial.to Z)
  let := N
  exact (cofibration_iff _).2 (hc ▸ hZ)

private theorem const_mem_allEdges {S : SSet.{u}} (s : S _⦋0⦌) :
    SSet.const s ∈ allEdges S := trivial

private abbrev allMarkedOver (S : SSet.{u}) := MarkedOver (allEdges S)

-- The left marked anodyne generators give the sharp simplicial model on the full subcategory.
private theorem exists_canonicalSimplicialModel (S : SSet.{u}) :
    ∃ M : ModelCategory (allMarkedOver S), letI := M
      IsLeftProper (allMarkedOver S) ∧ IsCombinatorialModelCategory.{u} (allMarkedOver S) ∧
      IsSimplicialModelCategory.{u} (allMarkedOver S) ∧
      HomotopicalAlgebra.cofibrations (allMarkedOver S) = MarkedOver.cofibrations (allEdges S) ∧
      ∀ X : allMarkedOver S, IsFibrant X ↔ markedAnodyne.rlp (oppositeFunctor.map X.obj.hom) := by
  have := MarkedOver.isLocallyPresentable (S := S) const_mem_allEdges
  have := hasLimitsOfSize_of_isLocallyPresentable.{u} (C := allMarkedOver S)
  have : HasFiniteLimits (allMarkedOver S) := hasFiniteLimits_of_hasLimitsOfSize.{u, u} _
  have : HasFiniteColimits (allMarkedOver S) := hasFiniteColimits_of_hasColimitsOfSize.{u, u} _
  obtain ⟨I, _, hI⟩ := MarkedOver.exists_cofibrations_eq_weakSaturation (S := S) const_mem_allEdges
  obtain ⟨J, _, hJle, hJ⟩ := exists_generators_leftMarkedAnodyneOver (allEdges S)
  have local_iff (Z : allMarkedOver S) :
      IsLocal J Z ↔ IsLocal (leftMarkedAnodyneOver (allEdges S)) Z := by
    unfold IsLocal
    rw [hJ]
  let T := MarkedOver.tensorCotensor (S := S) const_mem_allEdges
  have data : LocalizationData T (MarkedOver.cofibrations (allEdges S)) J := {
    le := le_inf (hJle.trans leftMarkedAnodyneOver_le_cofibrations) fun A B i hi Z hZ ↦ by
      refine simplicialGeometricWeakEquivalences_of_trivialKanFibrations ?_
      rintro _ _ _ ⟨n⟩
      rw [← pushoutTensor_hasLift_iff_precomp T]
      exact (local_iff Z).1 hZ _ (leftMarkedAnodyneOver_pushoutObjObj const_mem_allEdges (hJle _ hi) _)
    fibration_precomp i hi Z hZ := MarkedOver.fibration_precomp const_mem_allEdges
      ((local_iff Z).1 hZ) i hi
    pushoutTensor_mem i j hi _ := cofibrations_pushoutObjObj const_mem_allEdges hi _
    initial_mem := cofibrations_initial const_mem_allEdges
    eq_rlp_llp := by
      rw [hI, rlp_weakSaturation, weakSaturation_eq_llp_rlp_of_isLocallyPresentable]
  }
  obtain ⟨M, hp, hc, -, -, hcomb, hT, hf⟩ := data.exists_modelCategory I hI
  let := M
  refine ⟨M, hp, hcomb, ⟨T, hT⟩, hc, fun X ↦ (hf X).trans ((local_iff X).trans ?_)⟩
  let hB := isTerminalBase (S := S) const_mem_allEdges
  have hterm : IsLocal (leftMarkedAnodyneOver (allEdges S)) X ↔
      (leftMarkedAnodyneOver (allEdges S)).rlp (hB.from X) := by
    constructor <;> intro h A B i hi
    · exact (TerminalExtension.hasLiftingProperty_iff_of_isTerminal i _ _ terminalIsTerminal hB).1 (h i hi)
    · exact (TerminalExtension.hasLiftingProperty_iff_of_isTerminal i _ _ terminalIsTerminal hB).2 (h i hi)
  rw [hterm, leftMarkedAnodyneOver_rlp_iff, leftMarkedAnodyne_rlp_iff_oppositeFunctor]
  have heq : (hB.from X).hom.left = X.obj.hom :=
    MarkedSSet.hom_ext (hom_base const_mem_allEdges _)
  exact iff_of_eq (congrArg (fun f ↦ markedAnodyne.rlp (oppositeFunctor.map f)) heq)

private theorem exists_transportedCocartesianModel (S : SSet.{u})
    (M : ModelCategory (MarkedSSetOver S))
    (hC : letI := M; HomotopicalAlgebra.cofibrations (MarkedSSetOver S) = cofibrationsOver S)
    (hW : letI := M; weakEquivalences (MarkedSSetOver S) = cocartesianEquivalences S)
    (hF : letI := M; ∀ X : MarkedSSetOver S,
      IsFibrant X ↔ markedAnodyne.rlp (oppositeFunctor.map X.hom)) :
    ∃ M' : ModelCategory (allMarkedOver S), letI := M'
      HomotopicalAlgebra.cofibrations (allMarkedOver S) = MarkedOver.cofibrations (allEdges S) ∧
      (∀ X : allMarkedOver S, IsFibrant X ↔ markedAnodyne.rlp (oppositeFunctor.map X.obj.hom)) ∧
      ∀ ⦃X Y : allMarkedOver S⦄ (g : X ⟶ Y),
        @WeakEquivalence _ _ X Y g M'.categoryWithWeakEquivalences ↔
          cocartesianEquivalences S g.hom := by
  let F := (markedEdgesIn (allEdges S)).ι
  let : F.IsEquivalence :=
    { essSurj := F.essSurj_of_surj (fun X ↦ ⟨⟨X, fun _ _ ↦ trivial⟩, rfl⟩) }
  let := M
  let : CategoryWithCofibrations (allMarkedOver S) :=
    ⟨(HomotopicalAlgebra.cofibrations (MarkedSSetOver S)).inverseImage F⟩
  let : CategoryWithFibrations (allMarkedOver S) :=
    ⟨(fibrations (MarkedSSetOver S)).inverseImage F⟩
  let : CategoryWithWeakEquivalences (allMarkedOver S) :=
    ⟨(weakEquivalences (MarkedSSetOver S)).inverseImage F⟩
  let M' := ModelCategory.transport F.asEquivalence rfl rfl rfl
  let := M'
  refine ⟨M', ?_, fun X ↦ ?_, fun {X Y} g ↦ ?_⟩
  · change (HomotopicalAlgebra.cofibrations (MarkedSSetOver S)).inverseImage F = _
    rw [hC]
    ext X Y f
    exact MarkedSSet.cofibrations_iff _
  · rw [isFibrant_iff, fibration_iff]
    change fibrations (MarkedSSetOver S) (F.map (terminal.from X)) ↔ _
    rw [← fibration_iff]
    exact (isFibrant_iff_of_isTerminal _ (terminalIsTerminal.isTerminalObj F _)).symm.trans (hF X.obj)
  · rw [weakEquivalence_iff]
    change weakEquivalences (MarkedSSetOver S) g.hom ↔ _
    rw [hW]

public section

/-- Higher Algebra, Example B.0.21. The canonical pattern gives the coCartesian model
structure, with all edges, all 2-simplices and an empty family of diagrams. -/
theorem canonicalCategoricalPattern : HASpec.canonicalCategoricalPattern.{u} := by
  unfold HASpec.canonicalCategoricalPattern
  dsimp only
  intro S
  refine ⟨⟨fun _ _ ↦ trivial, fun _ _ ↦ trivial, fun a ↦ a.elim⟩, ?_⟩
  obtain ⟨M, hp, hcomb, hsimp, hc, hf⟩ := exists_canonicalSimplicialModel S
  obtain ⟨N, hNC, hNW, -, hNF⟩ := exists_cocartesianModelCategory S
  obtain ⟨M', hc', hf', hw'⟩ := exists_transportedCocartesianModel S N hNC hNW hNF
  let := M
  have allCofibrant (X : allMarkedOver S) : IsCofibrant X := by
    apply (cofibration_iff (initial.to X)).2
    rw [hc]
    exact cofibrations_initial const_mem_allEdges X
  have model_eq : M' = M :=
    (modelCategory_eq_of_cofibrations_fibrant (hc.trans hc'.symm) allCofibrant
      (fun X ↦ (hf X).trans (hf' X).symm)).symm
  have cof_iff {X Y : allMarkedOver S} (g : X ⟶ Y) :
      Cofibration g ↔ Mono g.hom.left.hom := by
    rw [cofibration_iff, hc]
    rfl
  have fib_iff (X : allMarkedOver S) :
      IsFibrant X ↔ HasCocartesianMarking (allEdges S) Set.univ X.obj :=
    (hf X).trans (canonicalMarking_iff_opposite_lifts X.obj).symm
  refine ⟨M, ⟨hp, hcomb, hsimp⟩, ⟨fun {_ _} g ↦ cof_iff g, fun X ↦ ?_⟩, ?_, ?_⟩
  · exact (fib_iff X).trans
      ⟨fun h ↦ ⟨h, fun a ↦ a.elim, fun a ↦ a.elim⟩, fun h ↦ h.1⟩
  · intro M'' h
    symm
    refine modelCategory_eq_of_cofibrations_fibrant (M := M) (N := M'') ?_ allCofibrant
      (fun X ↦ (fib_iff X).trans ⟨fun hx ↦ (h.2 X).2 ⟨hx, fun a ↦ a.elim, fun a ↦ a.elim⟩,
        fun hx ↦ ((h.2 X).1 hx).1⟩)
    ext X Y g
    have hM : @HomotopicalAlgebra.cofibrations (allMarkedOver S) _
        M.categoryWithCofibrations X Y g ↔ Mono g.hom.left.hom := by
      rw [hc]
      rfl
    have hOther : (letI := M''; HomotopicalAlgebra.cofibrations (allMarkedOver S) g) ↔
        Mono g.hom.left.hom := by
      let := M''
      exact (cofibration_iff g).symm.trans (h.1 g)
    exact hM.trans hOther.symm
  · subst M'
    exact hw'

end

end HABook
