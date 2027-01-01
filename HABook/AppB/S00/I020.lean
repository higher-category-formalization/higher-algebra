module

public import HASpec.AppB.S00.I020
public import HigherAlgebra.MarkedSimplicialSet.CategoricalPattern

import HABook.AppB.S01.I006
import all HABook.AppB.S01.I014
import HABook.AppB.S02.I002
import HABook.AppB.S02.I004
import HigherAlgebra.MarkedSimplicialSet.PatternAnodyne
import HigherAlgebra.MarkedSimplicialSet.PatternLifting
import HigherAlgebra.MarkedSimplicialSet.Cofibrations
import HigherAlgebra.MarkedSimplicialSet.TensorCotensor
import HigherAlgebra.SimplicialCategory.LocalEquivalencesAccessible
import HigherAlgebra.SimplicialCategory.Recognition
import HigherToposTheory.Chapter1.PerfectModelRecognition
import HigherToposTheory.Chapter1.PerfectMorphismClassInverseImage
import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import HigherToposTheory.Chapter2.JoyalModelCategory
import HigherToposTheory.Chapter3.SharpCategoricalEquivalences
import HigherToposTheory.Chapter1.RealizedKanComparison
import HigherToposTheory.Chapter4.WeaklyContractibleRightAnodyneJoins
import HigherToposTheory.Chapter1.BousfieldLocalizationExistence
import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
import HigherToposTheory.Chapter3.FiniteMarkedPresentability
import LeanFormalizations.CategoryTheory.FilteredColimitTerminalCellReplacement
import LeanFormalizations.Quasicategories.CategoricalEquivalenceCoproducts
import LeanFormalizations.Quasicategories.SimplicialDependentProduct
import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.AlgebraicTopology.ModelCategory.FundamentalLemma

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty
open HigherAlgebra HigherToposTheory
open scoped Simplicial

universe u v w

namespace HABook

-- A very good cylinder has projection right orthogonal to the cofibrations.
-- Its projection is therefore a trivial fibration in both models.
private theorem leftHomotopyRel_of_same_cofibrations {C : Type u} [Category.{v} C]
    {M N : ModelCategory C}
    (hc : @cofibrations C _ M.categoryWithCofibrations = @cofibrations C _ N.categoryWithCofibrations)
    {X Y : C} {f g : X ⟶ Y} (hY : letI := M; IsFibrant Y)
    (h : @LeftHomotopyRel C _ M.categoryWithWeakEquivalences X Y f g) :
    @LeftHomotopyRel C _ N.categoryWithWeakEquivalences X Y f g := by
  let := M
  let : IsFibrant Y := hY
  obtain ⟨P, hP, ⟨H⟩⟩ := h.exists_very_good_cylinder
  let : P.IsVeryGood := hP
  let P₀ : Precylinder X := P.toPrecylinder
  have left := H.h₀
  have right := H.h₁
  have lifts : (cofibrations C).rlp P.π := by
    rw [cofibrations_rlp]
    exact mem_trivialFibrations P.π
  let := N
  have lifts' : (cofibrations C).rlp P.π := hc ▸ lifts
  rw [cofibrations_rlp, mem_trivialFibrations_iff] at lifts'
  let Q : Cylinder X := { toPrecylinder := P₀, weakEquivalence_π := lifts'.2 }
  exact ⟨Q, ⟨{ h := _, h₀ := left, h₁ := right }⟩⟩

-- Compare the localizations by testing maps into the common fibrant objects,
-- as in the model comparison for the canonical pattern in Example B.0.21.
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

/-- The uniqueness clause of Higher Algebra, Theorem B.0.20. Under the reviewed cofibration
and fibrancy characterizations, the two model structures on marked objects over the pattern agree.
-/
private theorem categoricalPatternModelStructure_unique {S : SSet.{u}}
    {MS : Set ((Δ[1] : SSet.{u}) ⟶ S)} {T : Set ((Δ[2] : SSet.{u}) ⟶ S)}
    {A : Type u} {K : A → SSet.{u}} {p : ∀ α, simplicialLeftCone (K α) ⟶ S}
    (hp : IsCategoricalPattern S MS T K p) (M N : ModelCategory (MarkedOver MS))
    (hM : letI := M
      (∀ ⦃X Y : MarkedOver MS⦄ (g : X ⟶ Y), Cofibration g ↔ Mono g.hom.left.hom) ∧
        ∀ X : MarkedOver MS, IsFibrant X ↔ IsPatternFibered MS T p X.obj)
    (hN : letI := N
      (∀ ⦃X Y : MarkedOver MS⦄ (g : X ⟶ Y), Cofibration g ↔ Mono g.hom.left.hom) ∧
        ∀ X : MarkedOver MS, IsFibrant X ↔ IsPatternFibered MS T p X.obj) : M = N := by
  have hMS (s : S _⦋0⦌) : SSet.const s ∈ MS :=
    hp.1 _ ((isDegenerateEdge_iff_mem_degenerate _).1 ⟨s, rfl⟩)
  have hc : @cofibrations _ _ M.categoryWithCofibrations =
      @cofibrations _ _ N.categoryWithCofibrations := by
    ext X Y g
    exact ((letI := M; (cofibration_iff g).symm.trans (hM.1 g))).trans
      (letI := N; (hN.1 g).symm.trans (cofibration_iff g))
  have hf (X : MarkedOver MS) : (letI := M; IsFibrant X) ↔ (letI := N; IsFibrant X) :=
    (hM.2 X).trans (hN.2 X).symm
  have allCofibrant (P : ModelCategory (MarkedOver MS))
      (hP : letI := P
        ∀ ⦃X Y : MarkedOver MS⦄ (g : X ⟶ Y), Cofibration g ↔ Mono g.hom.left.hom)
      (X : MarkedOver MS) : letI := P; IsCofibrant X := by
    let := P
    exact (hP (initial.to X)).2 (MarkedOver.cofibrations_initial hMS X)
  apply HigherAlgebra.SimplicialCategory.modelCategory_eq_of_cofibrations_weakEquivalences hc
  exact le_antisymm (weakEquivalences_le_of_same_cofibrations_fibrant hc (allCofibrant M hM.1) hf)
    (weakEquivalences_le_of_same_cofibrations_fibrant hc.symm (allCofibrant N hN.1)
      (fun X ↦ (hf X).symm))

open HigherAlgebra.SimplicialCategory SSet

open scoped SSet.modelCategoryQuillen

private theorem lifts_of_trivialRestriction {S : SSet.{u}}
    {MS : Set ((Δ[1] : SSet.{u}) ⟶ S)} [HasTerminal (MarkedOver MS)]
    {U V X : MarkedOver MS} {i : U ⟶ V}
    (ht : (monomorphisms SSet.{u}).rlp (precomp i X)) :
    HasLiftingProperty i (terminal.from X) := by
  have := ht (initial.to (Δ[0] : SSet.{u})) (inferInstanceAs (Mono _))
  refine ⟨fun {a b} _ ↦ ?_⟩
  have sq : CommSq (initial.to _) (initial.to (Δ[0] : SSet.{u})) (precomp i X)
      (mappingVertexEquiv _ _ a) := ⟨initialIsInitial.hom_ext _ _⟩
  refine ⟨⟨⟨(mappingVertexEquiv _ _).symm sq.lift, (mappingVertexEquiv _ _).injective ?_,
    terminal.hom_ext _ _⟩⟩⟩
  rw [mappingVertexEquiv_pre, Equiv.apply_symm_apply, sq.fac_right]

-- The finite stage at the empty diagram family (pp. 1485–1486).
private theorem modelWithoutDiagrams {S : SSet.{u}}
    {MS : Set ((Δ[1] : SSet.{u}) ⟶ S)} {T : Set ((Δ[2] : SSet.{u}) ⟶ S)}
    (hMS : ∀ s : S _⦋0⦌, SSet.const s ∈ MS)
    [HasFiniteColimits (MarkedOver MS)] [HasFiniteLimits (MarkedOver MS)]
    (G : MorphismProperty (MarkedOver MS))
    (hLocal : ∀ X : MarkedOver MS, IsLocal G X ↔ HasCocartesianMarking MS T X.obj)
    (hPerfect : IsPerfectMorphismClass.{u} (localEquivalences G))
    (hGenerators : G ≤ MarkedOver.cofibrations MS)
    (hProduct : ∀ ⦃U V : MarkedOver MS⦄ (i : U ⟶ V), G i →
      ∀ ⦃L L' : SSet.{u}⦄ (j : L ⟶ L'), Mono j →
        weakSaturation.{u} G (pushoutTensor (MarkedOver.tensorCotensor hMS) i j))
    (hMap : ∀ ⦃U V : MarkedOver MS⦄ (i : U ⟶ V), MarkedOver.cofibrations MS i →
      ∀ X : MarkedOver MS, HasCocartesianMarking MS T X.obj → Fibration (precomp i X)) :
    ∃ M : ModelCategory (MarkedOver MS), letI := M
      IsLeftProper (MarkedOver MS) ∧ IsCombinatorialModelCategory.{u} (MarkedOver MS) ∧
      cofibrations (MarkedOver MS) = MarkedOver.cofibrations MS ∧
      (MarkedOver.tensorCotensor hMS).IsModelCompatible ∧
      ∀ X : MarkedOver MS, IsFibrant X ↔ HasCocartesianMarking MS T X.obj := by
  have := MarkedOver.isLocallyPresentable hMS
  obtain ⟨I, _, hI⟩ := MarkedOver.exists_cofibrations_eq_weakSaturation hMS
  let tensor := MarkedOver.tensorCotensor hMS
  have data : LocalizationData tensor (MarkedOver.cofibrations MS) G := {
    le := le_inf hGenerators (by
      intro U V i hi Z hZ
      refine simplicialGeometricWeakEquivalences_of_trivialKanFibrations ?_
      rintro _ _ _ ⟨n⟩
      rw [← pushoutTensor_hasLift_iff_precomp tensor]
      have h : (weakSaturation.{u} G).rlp (Limits.terminal.from Z) := by
        rw [rlp_weakSaturation]
        exact hZ
      exact h _ (hProduct i hi _ inferInstance))
    fibration_precomp i hi X hX := hMap i hi X ((hLocal X).1 hX)
    pushoutTensor_mem i j hi _ := MarkedOver.cofibrations_pushoutObjObj hMS hi _
    initial_mem := MarkedOver.cofibrations_initial hMS
    eq_rlp_llp := by
      rw [hI, rlp_weakSaturation, weakSaturation_eq_llp_rlp_of_isLocallyPresentable]
  }
  have hPush : I ≤ preservesWeakEquivalencesAfterPushout (localEquivalences G) := by
    intro U V i hi _ _ _ _ _ _ k _ _ _ sq sq' hg
    have hk : weakSaturation.{u} I k :=
      (weakSaturation.{u} I).of_isPushout sq.flip (le_weakSaturation I i hi)
    exact data.localEquivalences_of_isPushout sq' (hI ▸ hk) hg
  have hRight : I.rlp ≤ localEquivalences G := by
    have h := data.rlp_le_localEquivalences
    rwa [hI, rlp_weakSaturation] at h
  obtain ⟨M, hLeft, hc, hw, hf, J, _, hJ⟩ :=
    exists_leftProper_combinatorialModelCategory_of_perfect _ I hPerfect hPush hRight
  let := M
  have hCof := hc.trans hI.symm
  refine ⟨M, hLeft, ⟨inferInstance, ⟨I, inferInstance, hc⟩, ⟨J, inferInstance, hJ⟩⟩, hCof, ?_, ?_⟩
  · have : (weakEquivalences (MarkedOver MS)).IsStableUnderFilteredColimits.{0, 0} := by
      rw [hw]
      have := hPerfect.isStableUnderFilteredColimits
      constructor
      intro K _ _
      let : IsFiltered (AsSmall.{u} K) := IsFiltered.of_equivalence AsSmall.equiv
      rw [isStableUnderColimitsOfShape_iff_colimitsOfShape_le,
        (localEquivalences G).colimitsOfShape_eq_of_equivalence (AsSmall.equiv : K ≌ AsSmall.{u} K)]
      exact colimitsOfShape_le
    have allCofibrant (X : MarkedOver MS) : IsCofibrant X := by
      apply (cofibration_iff _).2
      rw [hCof]
      exact data.initial_mem X
    apply (tensor.isModelCompatible_iff allCofibrant).2
    constructor
    · intro U V K L i j hi hj
      exact (cofibration_iff _).2 (hCof ▸ data.pushoutTensor_mem i j (hCof ▸ hi.mem) hj)
    · intro X n
      let v : (Δ[0] : SSet.{u}) ⟶ Δ[n] := SSet.const (stdSimplex.obj₀Equiv.symm 0)
      have hv := anodyneExtensions_vertex_of_isWeaklyContractible v
        (isWeaklyContractible_stdSimplex _)
      rw [weakEquivalence_iff, hw]
      apply (localEquivalences G).of_precomp _ _ (data.localEquivalences_tensor_map X v hv)
      change localEquivalences G ((tensor.tensor.obj X).map v ≫
        (tensor.tensor.obj X).map (stdSimplex.isTerminalObj₀.from _))
      rw [← Functor.map_comp, stdSimplex.isTerminalObj₀.hom_ext (v ≫ _) (𝟙 _),
        CategoryTheory.Functor.map_id]
      exact localEquivalences_id _
  · intro X
    rw [isFibrant_iff, fibration_iff, hf, ← hI, ← hLocal X]
    constructor
    · exact fun h _ _ i hi ↦ h i (data.le i hi)
    · intro hX U V i hi
      exact lifts_of_trivialRestriction ((data.localEquivalences_iff_rlp i hi.1).1 hi.2 X hX)

-- Apply B.1.6 to the seven families of B.1.1, including the two cone families.
private theorem patternGeneratorLifting {S : SSet.{u}}
    {MS : Set ((Δ[1] : SSet.{u}) ⟶ S)} {T : Set ((Δ[2] : SSet.{u}) ⟶ S)}
    {A : Type u} {K : A → SSet.{u}} {p : ∀ α, simplicialLeftCone (K α) ⟶ S}
    (hp : IsCategoricalPattern S MS T K p) [HasTerminal (MarkedOver MS)]
    (X : MarkedOver MS) :
    (patternAnodyne MS T p).rlp (terminal.from X) ↔ IsPatternFibered MS T p X.obj := by
  refine categoricalPatternLifting S MS T A K p hp (patternAnodyneGenerators MS T p) ?_ X
  intro U V i
  exact (patternAnodyneGenerators_iff i).trans <|
    or_congr .rfl <| or_congr .rfl <| or_congr .rfl <| or_congr .rfl <|
      or_congr (exists_congr fun n ↦ by rw [stdSimplexInitialEdge_eq]; rfl) .rfl

section FilteredReplacement

open HigherAlgebra.MarkedOver HigherToposTheory.MarkedSSet LeanFormalizations.CategoryTheory

noncomputable section

variable {S : SSet.{u}} {MS : Set ((Δ[1] : SSet.{u}) ⟶ S)}
  {T : Set ((Δ[2] : SSet.{u}) ⟶ S)} {A : Type u} {K : A → SSet.{u}}
  {p : ∀ α, simplicialLeftCone (K α) ⟶ S}

private theorem finite_collapsedTetrahedron : collapsedTetrahedron.{u}.Finite := by
  let collapse : (Δ[1] : SSet.{u}) ⟶ Δ[0] := stdSimplex.σ 0
  let e₀₂ := yonedaEquiv.symm (stdSimplex.edge.{u} 3 0 2 (by decide))
  let e₁₃ := yonedaEquiv.symm (stdSimplex.edge.{u} 3 1 3 (by decide))
  let v : (Δ[0] : SSet.{u}) ⟶ Δ[1] := stdSimplex.δ (1 : Fin 2)
  have : Epi collapse := epi_of_epi_fac
    (stdSimplex.isTerminalObj₀.hom_ext (v ≫ collapse) (𝟙 _))
  exact SSet.finite_of_epi
    (pushout.inr collapse e₀₂ ≫ pushout.inl (e₁₃ ≫ pushout.inr collapse e₀₂) collapse)

private theorem finite_patternGenerator_domain [IsEmpty A]
    {X Y : MarkedOver MS} {i : X ⟶ Y} (hi : patternAnodyneGenerators MS T p i) :
    X.obj.left.obj.Finite := by
  cases hi with
  | triangle => exact inferInstanceAs (Δ[2] : SSet.{u}).Finite
  | tetrahedron => exact finite_collapsedTetrahedron
  | edge => exact inferInstanceAs (Δ[0] : SSet.{u}).Finite
  | cone α => exact False.elim (IsEmpty.false α)
  | outerHorn n => exact inferInstanceAs (Λ[n + 2, 0] : SSet.{u}).Finite
  | innerHorn n k => exact inferInstanceAs (Λ[n, k] : SSet.{u}).Finite
  | join _ α => exact False.elim (IsEmpty.false α)

private theorem finitelyPresentable_in_pattern
    (hMS : ∀ s : S _⦋0⦌, SSet.const s ∈ MS)
    (X : MarkedOver MS) [X.obj.left.obj.Finite] : IsFinitelyPresentable.{u} X := by
  let F := (markedEdgesIn MS).ι
  let hF := (markedEdgesIn MS).fullyFaithfulι
  have := (restrictMarkingAdjunction hMS).isLeftAdjoint
  let : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  let : IsFinitelyPresentable.{u} (F.obj X) :=
    isFinitelyPresentableOver_of_left X.obj
  refine IsCardinalPresentable.mk fun J _ _ D c hc ↦ ⟨?_, ?_⟩
  · intro g
    obtain ⟨j, f, hf⟩ := IsCardinalPresentable.exists_hom_of_isColimit Cardinal.aleph0
      (isColimitOfPreserves F hc) (F.map g)
    refine ⟨j, hF.preimage f, hF.map_injective ?_⟩
    rw [Functor.map_comp, hF.map_preimage]
    exact hf
  · intro j f g h
    have hh := congrArg F.map h
    rw [Functor.map_comp, Functor.map_comp] at hh
    obtain ⟨k, a, ha⟩ := IsCardinalPresentable.exists_eq_of_isColimit' Cardinal.aleph0
      (isColimitOfPreserves F hc) (F.map f) (F.map g) hh
    refine ⟨k, a, hF.map_injective ?_⟩
    rw [Functor.map_comp, Functor.map_comp]
    exact ha

private theorem exists_filtered_patternReplacement [IsEmpty A]
    (hp : IsCategoricalPattern S MS T K p) [HasTerminal (MarkedOver MS)]
    [HasColimitsOfSize.{u,u} (MarkedOver MS)] :
    ∃ (E : MarkedOver MS ⥤ MarkedOver MS) (η : 𝟭 _ ⟶ E),
      PreservesFilteredColimitsOfSize.{u,u} E ∧
      (∀ X, patternAnodyne MS T p (η.app X)) ∧
      (∀ X, (patternAnodyne MS T p).rlp (terminal.from (E.obj X))) := by
  let G := patternAnodyneGenerators MS T p
  let I := Shrink.{u} G.toSet
  let arrow (i : I) : Arrow (MarkedOver MS) := ((equivShrink G.toSet).symm i).1
  let cell (i : I) := (arrow i).hom
  have hcell (i : I) : G (cell i) := ((equivShrink G.toSet).symm i).2
  let : ∀ i : I, IsFinitelyPresentable.{u} (arrow i).left := fun i ↦
    let := finite_patternGenerator_domain (hcell i)
    finitelyPresentable_in_pattern hp.const_mem _
  refine ⟨terminalCellReplacement cell, terminalCellReplacementUnit cell, ⟨?_⟩, ?_, ?_⟩
  · intro J _ _
    exact preservesColimitsOfShape_terminalCellReplacement cell
  · intro X
    let W := patternAnodyne MS T p
    let : IsStableUnderTransfiniteComposition.{0} W := IsStableUnderTransfiniteComposition.shrink₀ W
    have h : ofHoms cell ≤ W := by
      rintro _ _ _ ⟨j⟩
      exact patternAnodyneGenerators_le _ (hcell j)
    have h' : (coproducts.{u} (ofHoms cell)).pushouts ≤ W :=
      pushouts_le_iff.2 (coproducts_le_iff.2 h)
    exact W.transfiniteCompositionsOfShape_le ℕ _
      (transfiniteCompositionsOfShape_monotone ℕ h' _
        ⟨(terminalCellReplacementUnitCells cell X).transfiniteCompositionOfShape cell⟩)
  · intro X
    rw [patternAnodyne_rlp]
    intro U V i hi
    let j := equivShrink G.toSet ⟨Arrow.mk i, hi⟩
    have h : arrow j = Arrow.mk i :=
      congrArg Subtype.val ((equivShrink G.toSet).symm_apply_apply _)
    have hLift := hasLiftingProperty_terminalCellReplacement cell X j
    change HasLiftingProperty (arrow j).hom _ at hLift
    rwa [h] at hLift

end

end FilteredReplacement

section EquivalenceComparison

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty SSet
open HigherAlgebra HigherAlgebra.SimplicialCategory HigherToposTheory HigherToposTheory.MarkedSSet
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse
  isIso_toKanHomotopyCategory_map_iff_of_kan)
open scoped Simplicial SSet.modelCategoryQuillen

variable {S : SSet.{u}} {MS : Set ((Δ[1] : SSet.{u}) ⟶ S)}
  {T : Set ((Δ[2] : SSet.{u}) ⟶ S)} {A : Type w} {K : A → SSet.{u}}
  {p : ∀ α, simplicialLeftCone (K α) ⟶ S}

private theorem patternPrecomp_eq {X Y : MarkedOver MS} (f : X ⟶ Y) (Z : MarkedOver MS) :
    precomp f Z = sharpMapOverPrecomp f.hom Z.obj :=
  sharpSliceEnrichment_whiskerRight f.hom Z.obj

private theorem patternPrecomp_fibration (hp : IsCategoricalPattern S MS T K p)
    {X Y : MarkedOver MS} (i : X ⟶ Y) (hi : MarkedOver.cofibrations MS i)
    (Z : MarkedOver MS) (hZ : IsPatternFibered MS T p Z.obj) : Fibration (precomp i Z) := by
  rw [patternPrecomp_eq]
  exact (categoricalPatternMappingFibration S MS T A K p hp X Y i hi Z hZ).1

private theorem patternEquivalence_iff [HasTerminal (MarkedOver MS)]
    (hp : IsCategoricalPattern S MS T K p)
    (hLocal : ∀ X : MarkedOver MS, IsLocal (patternAnodyneGenerators MS T p) X ↔
      IsPatternFibered MS T p X.obj)
    {X Y : MarkedOver MS} (f : X ⟶ Y) :
    localEquivalences (patternAnodyneGenerators MS T p) f ↔
      ∀ Z : MarkedOver MS, IsPatternFibered MS T p Z.obj →
        HasSimplicialHomotopyInverse (sharpMapOverPrecomp f.hom Z.obj) := by
  have := MarkedOver.isLocallyPresentable hp.const_mem
  have := (MarkedOver.restrictMarkingAdjunction hp.const_mem).isLeftAdjoint
  refine forall_congr' fun Z ↦ (imp_congr_left (hLocal Z)).trans ?_
  apply imp_congr_right
  intro hZ
  rw [patternPrecomp_eq]
  have kan (W : MarkedOver MS) : (sharpMapOver W.obj Z.obj : SSet.{u}).KanComplex :=
    (categoricalPatternMappingFibration S MS T A K p hp _ W (initial.to W)
      (MarkedOver.cofibrations_initial hp.const_mem W) Z hZ).2.1
  let := kan X
  let := kan Y
  exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).trans
    (isIso_toKanHomotopyCategory_map_iff_of_kan _)

private theorem patternReplacement_edgeTest {A : Type u} {K : A → SSet.{u}}
    {p : ∀ α, simplicialLeftCone (K α) ⟶ S} [HasTerminal (MarkedOver MS)]
    (hp : IsCategoricalPattern S MS T K p)
    (hLocal : ∀ X : MarkedOver MS, IsLocal (patternAnodyneGenerators MS T p) X ↔
      IsPatternFibered MS T p X.obj)
    (E : MarkedOver MS ⥤ MarkedOver MS) (η : 𝟭 _ ⟶ E)
    (hη : ∀ X, patternAnodyne MS T p (η.app X))
    (hE : ∀ X, IsPatternFibered MS T p (E.obj X).obj)
    {X Y : MarkedOver MS} (f : X ⟶ Y) :
    localEquivalences (patternAnodyneGenerators MS T p) f ↔
      ∀ e : (Δ[1] : SSet.{u}) ⟶ S, IsCategoricalEquivalence
        (baseChangeMap (congrArg MarkedSSet.Hom.hom (Over.w (E.map f).hom)) e) := by
  let G := patternAnodyneGenerators MS T p
  let W := localEquivalences G
  have unit (Z : MarkedOver MS) : W (η.app Z) := by
    apply (patternEquivalence_iff hp hLocal _).2
    refine patternAnodyneIsEquivalence S MS T A K p hp G ?_ _ _ (η.app Z) (hη Z)
    intro U V i
    exact (patternAnodyneGenerators_iff i).trans <|
      or_congr .rfl <| or_congr .rfl <| or_congr .rfl <| or_congr .rfl <|
        or_congr (exists_congr fun n ↦ by rw [stdSimplexInitialEdge_eq]; rfl) .rfl
  have e := η.naturality f
  change f ≫ η.app Y = η.app X ≫ E.map f at e
  have hWE : W f ↔ W (E.map f) :=
    ⟨fun hf ↦ W.of_precomp _ _ (unit X) (e ▸ W.comp_mem _ _ hf (unit Y)),
      fun hf ↦ W.of_postcomp _ _ (unit Y) (e.symm ▸ W.comp_mem _ _ (unit X) hf)⟩
  exact hWE.trans ((patternEquivalence_iff hp hLocal _).trans
    (patternEquivalenceHomotopyInverse S MS T A K p hp (E.obj X) (E.obj Y)
      (E.map f) (hE X) (hE Y)).2.1)

end EquivalenceComparison

section PushoutTensorComparison

open HigherAlgebra.MarkedOver HigherToposTheory.MarkedSSet
open scoped MonoidalCategory

noncomputable section

/-- The right tensor used by recognition is the left sharp pushout-product
used in the B.1.9 specialization of B.1.14, up to the braiding and the choice of pushout. -/
private theorem patternAnodyne_pushoutTensor {S : SSet.{u}}
    {MS : Set ((Δ[1] : SSet.{u}) ⟶ S)} {T : Set ((Δ[2] : SSet.{u}) ⟶ S)}
    {A : Type u} {K : A → SSet.{u}} {p : ∀ α, simplicialLeftCone (K α) ⟶ S}
    (hp : IsCategoricalPattern S MS T K p) [HasFiniteColimits (MarkedOver MS)]
    {X Y : MarkedOver MS} (i : X ⟶ Y) (hi : patternAnodyne MS T p i)
    {L L' : SSet.{u}} (j : L ⟶ L') (hj : Mono j) :
    patternAnodyne MS T p (pushoutTensor (MarkedOver.tensorCotensor hp.const_mem) i j) := by
  let W := patternAnodyne MS T p
  have hq := patternAnodyne_sharpTensorPushoutProduct patternPushoutProductAnodyne hp i
    (patternAnodyne_le_cofibrations hp.const_mem i hi) j hj (.inr hi)
  let F := (markedEdgesIn MS).ι
  let hF := (markedEdgesIn MS).fullyFaithfulι
  let : F.IsLeftAdjoint := (restrictMarkingAdjunction hp.const_mem).isLeftAdjoint
  let P := Functor.PushoutObjObj.ofHasPushout (MarkedOver.tensor MS) i j
  let Q := sharpTensorPushoutProduct j i.hom
  let e (Z : MarkedOver MS) (U : SSet.{u}) := (MarkedOver.tensorIso U).app Z
  have hleft (Z : MarkedOver MS) : F.map ((MarkedOver.tensor MS).obj Z |>.map j) ≫ (e Z L').hom =
      (e Z L).hom ≫ ((sharpTensorBifunctor S).map j).app Z.obj := by
    apply Over.OverMorphism.ext
    exact BraidedCategory.braiding_naturality_right Z.obj.left (sharp.map j)
  have hright (U : SSet.{u}) : F.map (((MarkedOver.tensor MS).map i).app U) ≫ (e Y U).hom =
      (e X U).hom ≫ ((sharpTensorBifunctor S).obj U).map i.hom :=
    ((MarkedOver.tensorIso U).hom.naturality i)
  let R : (sharpTensorBifunctor S).PushoutObjObj j i.hom :=
    { pt := F.obj P.pt
      inl := (e X L').inv ≫ F.map P.inr
      inr := (e Y L).inv ≫ F.map P.inl
      isPushout := by
        apply ((P.isPushout.map F).flip).of_iso (e X L) (e X L') (e Y L) (Iso.refl _)
        · exact hleft X
        · exact hright L
        · rw [Iso.refl_hom, Category.comp_id, Iso.hom_inv_id_assoc]
        · rw [Iso.refl_hom, Category.comp_id, Iso.hom_inv_id_assoc]
      ι := F.map P.ι ≫ (e Y L').hom
      inl_ι := by
        rw [Category.assoc, ← F.map_comp_assoc, P.inr_ι, hright, Iso.inv_hom_id_assoc]
      inr_ι := by
        rw [Category.assoc, ← F.map_comp_assoc, P.inl_ι, hleft, Iso.inv_hom_id_assoc] }
  let a : Arrow.mk R.ι ≅ Arrow.mk Q.ι :=
    Functor.PushoutObjObj.ι_iso_of_iso_left (f₁ := Arrow.mk j) (f₁' := Arrow.mk j)
      (f₂ := Arrow.mk i.hom) R Q (Iso.refl _)
  let b : Arrow.mk P.ι ≅ Arrow.mk (sharpTensorCornerMap i j) :=
    Arrow.isoMk (hF.preimageIso (asIso a.hom.left)) (hF.preimageIso (e Y L'))
      (hF.map_injective (by
        rw [F.map_comp, F.map_comp]
        change F.map (hF.preimage (X := P.pt) (Y := sharpTensorCorner i j) a.hom.left) ≫ Q.ι =
          F.map P.ι ≫ F.map (hF.preimage
            (Y := ⟨((sharpTensorBifunctor S).obj L').obj Y.obj, sharpTensor_marked_mem L'⟩)
            (e Y L').hom)
        rw [hF.map_preimage, hF.map_preimage]
        have ha := Arrow.w a.hom
        change a.hom.left ≫ Q.ι = R.ι ≫ ((sharpTensorBifunctor S).map (𝟙 L')).app Y.obj at ha
        rw [(sharpTensorBifunctor S).map_id, NatTrans.id_app, Category.comp_id] at ha
        exact ha))
  exact (W.arrow_mk_iso_iff b).2 hq

end

end PushoutTensorComparison

section PatternPerfection

open Opposite HigherToposTheory.MarkedSSet
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence)
open LeanFormalizations.Quasicategories (simplicialSlicePullback_isLeftAdjoint)

noncomputable section

/-- A labelled coproduct detects the componentwise categorical equivalence test.
A nonempty source component is an arrow retract of the coproduct map. For an
empty source component, surjectivity on connected components forces its target
component to be empty as well. -/
private theorem categoricalEquivalences_sigmaMap_iff {I : Type u} {A B : I → SSet.{u}}
    (f : ∀ i, A i ⟶ B i) :
    categoricalEquivalences (Limits.Sigma.map f) ↔ ∀ i, categoricalEquivalences (f i) := by
  classical
  refine ⟨fun h i ↦ ?_, categoricalEquivalences_sigmaMap f⟩
  by_cases hA : (A i).Nonempty
  · let a : (A i) _⦋0⦌ := Classical.choice hA
    let rA (j : I) : A j ⟶ A i :=
      if e : j = i then eqToHom (congrArg A e) else SSet.const a
    let rB (j : I) : B j ⟶ B i :=
      if e : j = i then eqToHom (congrArg B e) else SSet.const ((f i).app _ a)
    have hcomm (j : I) : f j ≫ rB j = rA j ≫ f i := by
      by_cases hj : j = i
      · subst j
        dsimp only [rA, rB]
        rw [dite_eq_left rfl, dite_eq_left rfl, eqToHom_refl, eqToHom_refl,
          Category.id_comp, Category.comp_id]
      · dsimp only [rA, rB]
        rw [dite_eq_right hj, dite_eq_right hj, SSet.comp_const, SSet.const_comp]
    refine categoricalEquivalences.of_retract
      ⟨Arrow.homMk (Limits.Sigma.ι A i) (Limits.Sigma.ι B i) (Limits.Sigma.ι_map f i),
        Arrow.homMk (Limits.Sigma.desc rA) (Limits.Sigma.desc rB) ?_, ?_⟩ h
    · apply Limits.Sigma.hom_ext
      intro j
      change Limits.Sigma.ι A j ≫ Limits.Sigma.desc rA ≫ f i =
        Limits.Sigma.ι A j ≫ Limits.Sigma.map f ≫ Limits.Sigma.desc rB
      rw [Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_comp_desc_assoc, Limits.Sigma.ι_comp_desc]
      exact (hcomm j).symm
    · apply Arrow.hom_ext
      · change Limits.Sigma.ι A i ≫ Limits.Sigma.desc rA = 𝟙 (A i)
        rw [Limits.Sigma.ι_comp_desc]
        dsimp only [rA]
        rw [dite_eq_left rfl, eqToHom_refl]
      · change Limits.Sigma.ι B i ≫ Limits.Sigma.desc rB = 𝟙 (B i)
        rw [Limits.Sigma.ι_comp_desc]
        dsimp only [rB]
        rw [dite_eq_left rfl, eqToHom_refl]
  · have hB : ¬ (B i).Nonempty := by
      rintro ⟨b⟩
      let label (j : I) : B j ⟶ (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Bool) :=
        { app _ := ↾fun _ ↦ ⟨decide (j = i)⟩
          naturality _ _ _ := rfl }
      let l := Limits.Sigma.desc label
      let l₀ : (∐ B) ⟶ (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Bool) :=
        { app _ := ↾fun _ ↦ ⟨false⟩
          naturality _ _ _ := rfl }
      have he : Limits.Sigma.map f ≫ l = Limits.Sigma.map f ≫ l₀ := by
        apply Limits.Sigma.hom_ext
        intro j
        by_cases hj : j = i
        · subst j
          exact (isInitialOfNotNonempty hA).hom_ext _ _
        · rw [Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_map_assoc]
          congr 1
          change Limits.Sigma.ι B j ≫ Limits.Sigma.desc label = Limits.Sigma.ι B j ≫ l₀
          rw [Limits.Sigma.ι_comp_desc]
          ext n x
          change ULift.up (decide (j = i)) = ULift.up false
          rw [decide_eq_false hj]
      let labelOnComponents
          (m : (∐ B) ⟶ (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Bool)) :
          π₀ (∐ B) → ULift.{u} Bool :=
        π₀.lift (m.app _) (fun _ _ e ↦ by
          have e' := e.map m
          exact e'.src_eq.symm.trans e'.tgt_eq)
      have hs := ((isIso_iff_bijective (π₀Functor.map (Limits.Sigma.map f))).1
        (simplicialGeometricWeakEquivalences_invertedBy_components _
          (simplicialGeometricWeakEquivalences_of_categoricalEquivalences h))).2
      obtain ⟨s, hs⟩ := hs (π₀.mk ((Limits.Sigma.ι B i).app _ b))
      have hm : labelOnComponents l (mapπ₀ (Limits.Sigma.map f) s) =
          labelOnComponents l₀ (mapπ₀ (Limits.Sigma.map f) s) := by
        induction s using π₀.rec with
        | mk x => exact congrArg (fun m : (∐ A) ⟶ _ ↦ m.app (op ⦋0⦌) x) he
      change mapπ₀ (Limits.Sigma.map f) s = _ at hs
      rw [hs] at hm
      change l.app _ ((Limits.Sigma.ι B i).app _ b) = ULift.up false at hm
      change (Limits.Sigma.ι B i ≫ Limits.Sigma.desc label).app _ b = ULift.up false at hm
      rw [Limits.Sigma.ι_comp_desc] at hm
      change ULift.up (decide (i = i)) = ULift.up false at hm
      rw [decide_eq_true (show i = i from rfl)] at hm
      exact Bool.noConfusion (congrArg ULift.down hm)
    have : IsIso (f i) := isIso_of_isInitial
      (isInitialOfNotNonempty hA) (isInitialOfNotNonempty hB) _
    exact categoricalEquivalences.of_isIso _

variable {S : SSet.{u}} {MS : Set ((Δ[1] : SSet.{u}) ⟶ S)}

private def edgePullback (e : (Δ[1] : SSet.{u}) ⟶ S) : MarkedOver MS ⥤ SSet.{u} :=
  (markedEdgesIn MS).ι ⋙ Over.post (X := sharp.obj S) MarkedSSet.forget ⋙
    Over.pullback e ⋙ Over.forget Δ[1]

private theorem edgePullback_map (e : (Δ[1] : SSet.{u}) ⟶ S) {X Y : MarkedOver MS}
    (f : X ⟶ Y) :
    (edgePullback (MS := MS) e).map f =
      baseChangeMap (congrArg MarkedSSet.Hom.hom (Over.w f.hom)) e := by
  rfl

private def edgeFamily :
    MarkedOver MS ⥤ (Discrete ((Δ[1] : SSet.{u}) ⟶ S) ⥤ SSet.{u}) where
  obj X := Discrete.functor fun e ↦ (edgePullback e).obj X
  map f := Discrete.natTrans fun e ↦ (edgePullback e.as).map f
  map_id X := by
    apply NatTrans.ext
    funext e
    exact (edgePullback e.as).map_id X
  map_comp f g := by
    apply NatTrans.ext
    funext e
    exact (edgePullback e.as).map_comp f g

private theorem edgeFamily_preservesColimits
    (hMS : ∀ s : S _⦋0⦌, SSet.const s ∈ MS) :
    PreservesColimitsOfSize.{u,u} (edgeFamily (MS := MS) ⋙ colim) := by
  let : PreservesColimitsOfSize.{u,u} (edgeFamily (MS := MS)) := by
    constructor
    intro J _
    apply preservesColimitsOfShape_of_evaluation
    intro e
    change PreservesColimitsOfShape J (edgePullback (MS := MS) e.as)
    let : (Over.pullback e.as).IsLeftAdjoint := simplicialSlicePullback_isLeftAdjoint e.as
    let adj := (MarkedOver.restrictMarkingAdjunction hMS).comp
      ((Over.postAdjunctionLeft (X := sharp.obj S) sharpAdjunction).comp
        ((Adjunction.ofIsLeftAdjoint (Over.pullback e.as)).comp
          (Over.forgetAdjStar (Δ[1] : SSet.{u}))))
    let : (edgePullback (MS := MS) e.as).IsLeftAdjoint := adj.isLeftAdjoint
    infer_instance
  infer_instance

/-- Take the inverse image of Joyal equivalences after collecting the edge
pullbacks. The coproduct test expresses the simultaneous tests on these
pullbacks as a single perfect-class inverse image. -/
private theorem isPerfectMorphismClass_patternEdgeTest
    (hMS : ∀ s : S _⦋0⦌, SSet.const s ∈ MS)
    (E : MarkedOver MS ⥤ MarkedOver MS) [PreservesFilteredColimitsOfSize.{u,u} E]
    (W : MorphismProperty (MarkedOver MS))
    (hW : ∀ {X Y} (f : X ⟶ Y), W f ↔
      ∀ e : (Δ[1] : SSet.{u}) ⟶ S, IsCategoricalEquivalence
        (baseChangeMap (congrArg MarkedSSet.Hom.hom (Over.w (E.map f).hom)) e)) :
    IsPerfectMorphismClass.{u} W := by
  let := MarkedOver.isLocallyPresentable hMS
  let : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  let : IsLocallyPresentable.{u} SSet.{u} := ⟨Cardinal.aleph0, inferInstance, inferInstance⟩
  let := edgeFamily_preservesColimits hMS
  let F := E ⋙ edgeFamily (MS := MS) ⋙ colim
  have h : W = categoricalEquivalences.inverseImage F := by
    ext X Y f
    refine (hW f).trans ?_
    change (∀ e, IsCategoricalEquivalence
      (baseChangeMap (congrArg MarkedSSet.Hom.hom (Over.w (E.map f).hom)) e)) ↔
      categoricalEquivalences (Limits.Sigma.map fun e ↦ (edgePullback (MS := MS) e).map (E.map f))
    refine (forall_congr' fun e ↦ ?_).trans (categoricalEquivalences_sigmaMap_iff _).symm
    rw [edgePullback_map]
    exact SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _
  rw [h]
  exact isPerfectMorphismClass_categoricalEquivalences.inverseImage F

variable {T : Set ((Δ[2] : SSet.{u}) ⟶ S)}

/-- The equivalences of the empty-diagram pattern are perfect (pp. 1485–1486). -/
private theorem isPerfectMorphismClass_patternEquivalences
    {A : Type u} {K : A → SSet.{u}} {p : ∀ α, simplicialLeftCone (K α) ⟶ S}
    [IsEmpty A] (hp : IsCategoricalPattern S MS T K p)
    [HasTerminal (MarkedOver MS)] [HasColimitsOfSize.{u,u} (MarkedOver MS)] :
    IsPerfectMorphismClass.{u} (localEquivalences (patternAnodyneGenerators MS T p)) := by
  obtain ⟨E, η, hPres, hη, hE⟩ := exists_filtered_patternReplacement hp
  let := hPres
  have hLocal (X : MarkedOver MS) : IsLocal (patternAnodyneGenerators MS T p) X ↔
      IsPatternFibered MS T p X.obj := by
    rw [IsLocal, ← patternAnodyne_rlp]
    exact patternGeneratorLifting hp X
  apply isPerfectMorphismClass_patternEdgeTest hp.const_mem E
  intro X Y f
  exact patternReplacement_edgeTest hp hLocal E η hη
    (fun Z ↦ (patternGeneratorLifting hp (E.obj Z)).1 (hE Z)) f

end

end PatternPerfection

/-- Higher Algebra, Theorem B.0.20. Recognize the model of the empty diagram family
and localize it at the generators of the given pattern. -/
public theorem categoricalPatternModelStructure : HASpec.categoricalPatternModelStructure.{u} := by
  unfold HASpec.categoricalPatternModelStructure
  dsimp only
  intro S MS T A K p hp
  have hMS (s : S _⦋0⦌) : SSet.const s ∈ MS :=
    hp.1 _ ((isDegenerateEdge_iff_mem_degenerate _).1 ⟨s, rfl⟩)
  have := MarkedOver.isLocallyPresentable hMS
  have := hasLimitsOfSize_of_isLocallyPresentable.{u} (C := MarkedOver MS)
  have : HasFiniteLimits (MarkedOver MS) := hasFiniteLimits_of_hasLimitsOfSize.{u, u} _
  have : HasFiniteColimits (MarkedOver MS) := hasFiniteColimits_of_hasColimitsOfSize.{u, u} _
  let K₀ (a : PEmpty.{u + 1}) : SSet.{u} := a.elim
  let p₀ (a : PEmpty.{u + 1}) : simplicialLeftCone (K₀ a) ⟶ S := a.elim
  have hp₀ : IsCategoricalPattern S MS T K₀ p₀ := ⟨hp.1, hp.2.1, fun a ↦ a.elim⟩
  let G₀ := patternAnodyneGenerators MS T p₀
  have hG₀ : G₀ ≤ MarkedOver.cofibrations MS :=
    patternAnodyneGenerators_le.trans (patternAnodyne_le_cofibrations hMS)
  have hLocal₀ (X : MarkedOver MS) : IsLocal G₀ X ↔ HasCocartesianMarking MS T X.obj := by
    unfold IsLocal
    rw [← rlp_weakSaturation.{u}]
    refine (patternGeneratorLifting hp₀ X).trans ?_
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun a ↦ a.elim, fun a ↦ a.elim⟩⟩
  have hPerfect : IsPerfectMorphismClass.{u} (localEquivalences G₀) :=
    isPerfectMorphismClass_patternEquivalences hp₀
  obtain ⟨original, hLeft, hComb, hCof, hTensor, hBase⟩ :=
    modelWithoutDiagrams hMS G₀ hLocal₀ hPerfect hG₀
      (fun {_ _} i hi {_ _} j hj ↦
        patternAnodyne_pushoutTensor hp₀ i (patternAnodyneGenerators_le i hi) j hj)
      (fun {_ _} i hi X hX ↦ patternPrecomp_fibration hp₀ i hi X
        ⟨hX, fun a ↦ a.elim, fun a ↦ a.elim⟩)
  let := original
  let G := patternAnodyneGenerators MS T p
  have hGenerators : G ≤ MarkedOver.cofibrations MS :=
    patternAnodyneGenerators_le.trans (patternAnodyne_le_cofibrations hMS)
  -- Extension of vertices follows from trivial Kan fibrancy. Conversely,
  -- tensoring a generator with a monomorphism reduces each lift to B.1.6.
  have hSharp (X : MarkedOver MS) :
      (∀ ⦃U V : MarkedOver MS⦄ (i : U ⟶ V), G i →
        (monomorphisms SSet.{u}).rlp (precomp i X)) ↔ IsPatternFibered MS T p X.obj := by
    refine Iff.trans ?_ (patternGeneratorLifting hp X)
    constructor
    · intro h
      rw [patternAnodyne_rlp]
      intro U V i hi
      exact lifts_of_trivialRestriction (h i hi)
    · intro h U V i hi L L' j hj
      exact (pushoutTensor_hasLift_iff_precomp (MarkedOver.tensorCotensor hMS) i j).1
        (h _ (patternAnodyne_pushoutTensor hp i (patternAnodyneGenerators_le i hi) j hj))
  -- Every object is cofibrant, so derived locality can be checked on the
  -- actual sharp mapping spaces of an originally fibrant object.
  have hLocal (X : MarkedOver MS) : IsFibrant X ∧
      bousfieldLocalObjects (MarkedOver.tensorCotensor hMS) hTensor G
        ((weakEquivalences (MarkedOver MS)).Q.obj X) ↔ IsPatternFibered MS T p X.obj := by
    have hCompare (hX : IsFibrant X) :
        bousfieldLocalObjects (MarkedOver.tensorCotensor hMS) hTensor G
          ((weakEquivalences (MarkedOver MS)).Q.obj X) ↔ IsPatternFibered MS T p X.obj := by
      let := hX
      rw [bousfieldLocalObjects_obj_iff, isFibrantMappingLocal_bousfieldGenerators_iff]
      refine Iff.trans ?_ (hSharp X)
      refine forall₂_congr fun U V ↦ forall_congr' fun i ↦ forall_congr' fun hi ↦ ?_
      have allCofibrant (W : MarkedOver MS) : IsCofibrant W := by
        apply (cofibration_iff _).2
        rw [hCof]
        exact MarkedOver.cofibrations_initial hMS W
      let := allCofibrant U
      let := allCofibrant V
      let : Cofibration i := (cofibration_iff _).2 (hCof ▸ hGenerators i hi)
      exact isIso_derivedMappingInto_map_iff_rlp _ hTensor X i
    exact ⟨fun ⟨hX, h⟩ ↦ (hCompare hX).1 h, fun h ↦
      let hX := (hBase X).2 h.1
      ⟨hX, (hCompare hX).2 h⟩⟩
  obtain ⟨I, J, _, _, hI, hJ, -⟩ := hComb.exists_generators
  obtain ⟨M, hc, _, hi, hj, hs, hl, hf⟩ :=
    HigherToposTheory.exists_bousfieldLocalization (MarkedOver.tensorCotensor hMS)
      hTensor hLeft I J hI hJ G
  have hM : letI := M
      (∀ ⦃X Y : MarkedOver MS⦄ (g : X ⟶ Y), Cofibration g ↔ Mono g.hom.left.hom) ∧
        ∀ X : MarkedOver MS, IsFibrant X ↔ IsPatternFibered MS T p X.obj := by
    let := M
    refine ⟨fun {_ _} g ↦ ?_, fun X ↦ (hf X).trans (hLocal X)⟩
    rw [cofibration_iff, show cofibrations (MarkedOver MS) = MarkedOver.cofibrations MS from
      hc.trans hCof]
    rfl
  refine ⟨M, ⟨hl, ⟨inferInstance, hi, hj⟩, ⟨MarkedOver.tensorCotensor hMS, hs⟩⟩, hM, ?_⟩
  intro N hN
  exact categoricalPatternModelStructure_unique (p := p) hp N M hN hM

end HABook
