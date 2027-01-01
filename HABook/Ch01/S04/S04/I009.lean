module

public import HASpec.Ch01.S04.S04.I009
import HABook.Ch01.S04.S02.I022
import HABook.Ch01.S04.S04.I004
import HABook.Ch01.S04.S04.I008
import HigherAlgebra.Excision.ChangeOfSource
import HigherAlgebra.Excision.Exactness
import HigherAlgebra.FiniteSpaces.Colimits
import HigherAlgebra.Spectra.Evaluation.ZeroSpherePushout
import HigherAlgebra.Spectra.FunctorCategory
import HigherAlgebra.Spectra.Stability
import HigherAlgebra.Stable.FiniteLimits
import HigherAlgebra.Stable.FunctorCategory
import HigherAlgebra.Stable.LeftExactLocalization
import HigherToposTheory.Chapter5.AccessibleLocalizations
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.CompactArrowObjects
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter5.LiteralColimitPreservingPresentability
import HigherToposTheory.Chapter5.PresentableFunctorQuasicategories
import HigherToposTheory.Chapter5.PresentableSmallLimits
import HigherToposTheory.Chapter5.PresheafPresentability
import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter5.QuasicategoryAdjunctionTransport
import HigherToposTheory.Chapter6.SaturatedPushoutSquares

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open HigherAlgebra.Excision HigherAlgebra.FiniteSpaces HigherAlgebra.Spectra HigherAlgebra.Stable
open LeanFormalizations.Quasicategories (IsInitial IsFinal IsStableQuasicategory arrowEndpoint
  categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse exists_edge_of_homotopyCategory_hom)
open HigherToposTheory.LiteralColimitPreservingPresentability
  (exists_accessibleLocalization_printedPresheaves_of_isIndPresentable)
open HigherToposTheory.StronglySaturatedClasses (squareRightEdge)
open scoped Simplicial

universe u

namespace HABook

private abbrev IsAccessibleLeftExactLocalization (D C : SSet.{u + 1}) : Prop :=
  ∃ (L : D ⟶ C) (G : C ⟶ D),
    IsQuasicategoryLeftAdjoint L G ∧ SimplicialMap.IsFullyFaithful G ∧ IsLeftExact L ∧
    ∃ κ : Cardinal.{u}, IsSmallKappaContinuous.{u + 1, u, u} (L ≫ G) κ

private noncomputable abbrev spectralPresheaves (E : SSet.{u}) : SSet.{u + 1} :=
  (ihom ((SSet.uliftFunctor.{u + 1, u}).obj E)).obj (spectrumObjects spaces.{u})

private theorem spectralPresheaves_presentable_stable (E : SSet.{u}) :
    (spectralPresheaves E).Quasicategory ∧
      IsPresentableQuasicategory.{u, u + 1} (spectralPresheaves E) ∧
      IsStable (spectralPresheaves E) := by
  let Sp : SSet.{u + 1} := spectrumObjects spaces.{u}
  let K := (SSet.uliftFunctor.{u + 1, u}).obj E
  let : Sp.Quasicategory := quasicategory_spectrumObjects spaces.{u}
  let : ((ihom K).obj Sp).Quasicategory := quasicategory_ihom K Sp
  let : FunctorToTypes.Small.{u} K := IndAmbient.small_lift.{u, u + 1, u} E
  have hSpaces := isPresentableQuasicategory_spaces.{u}
  obtain ⟨_, hSp, _⟩ := HABook.presentableSpectrumObjects.{u}.2 spaces.{u} hSpaces
  have hFinal := IsPresentableQuasicategory.exists_final.{u, 0} hSpaces
  have hPullbacks : AdmitsPullbacks spaces.{u} :=
    fun p ↦ IsPresentableQuasicategory.exists_limitDiagram.{u, 0} hSpaces p
  have hStable : IsStable Sp := isStable_spectrumObjects hFinal hPullbacks
  exact ⟨inferInstance, hSp.functorQuasicategory, hStable.functorCategory K⟩

/-- HA 1.4.4.9, (3) ⇒ (2). The same localization has a presentable stable source
by presentability and stability of the spectrum category and of its functor categories. -/
private theorem spectralLocalization_to_localization {C : SSet.{u + 1}}
    (h : ∃ (E : SSet.{u}) (_ : E.Quasicategory),
      IsAccessibleLeftExactLocalization (spectralPresheaves E) C) :
    ∃ (D : SSet.{u + 1}) (_ : D.Quasicategory),
      IsPresentableQuasicategory.{u, u + 1} D ∧ IsStableQuasicategory D ∧
      IsAccessibleLeftExactLocalization D C := by
  obtain ⟨E, _, hLoc⟩ := h
  obtain ⟨hQ, hPresentable, hStable⟩ := spectralPresheaves_presentable_stable E
  let : (spectralPresheaves E).Quasicategory := hQ
  exact ⟨spectralPresheaves E, hQ, hPresentable, isStable_iff_isStableQuasicategory.1 hStable, hLoc⟩

/-- HA 1.4.4.9, (2) ⇒ (1). Accessibility gives presentability of the target,
and left exactness gives stability by HA 1.4.4.7. -/
private theorem localization_to_presentableStable {C : SSet.{u + 1}} [C.Quasicategory]
    (h : ∃ (D : SSet.{u + 1}) (_ : D.Quasicategory),
      IsPresentableQuasicategory.{u, u + 1} D ∧ IsStableQuasicategory D ∧
      IsAccessibleLeftExactLocalization D C) :
    IsPresentableQuasicategory.{u, u + 1} C ∧ IsStableQuasicategory C := by
  obtain ⟨D, _, hD, hStable, L, G, hAdj, hG, hLex, κ, hκ⟩ := h
  have hLoc : IsLocalizationFunctor L := ⟨G, hAdj, hG⟩
  exact ⟨IsPresentableQuasicategory.of_isLocalizationFunctor_isSmallKappaContinuous hAdj hG hD hκ,
    isStable_iff_isStableQuasicategory.1
      ((isLeftExact_iff_isStable_of_isLocalizationFunctor
        (isStable_iff_isStableQuasicategory.2 hStable) hLoc).1 hLex)⟩

private theorem presentableStableCharacterization_of_implication
    (h₁₃ : ∀ (C : SSet.{u + 1}) [C.Quasicategory],
      IsPresentableQuasicategory.{u, u + 1} C ∧ IsStableQuasicategory C →
      ∃ (E : SSet.{u}) (_ : E.Quasicategory),
        IsAccessibleLeftExactLocalization (spectralPresheaves E) C) :
    HASpec.presentableStableCharacterization.{u} := by
  intro C _
  tfae_have 1 → 3 := h₁₃ C
  tfae_have 3 → 2 := spectralLocalization_to_localization
  tfae_have 2 → 1 := localization_to_presentableStable
  tfae_finish

private def IsPushoutZeroSphere (s : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌) : Prop :=
  ∃ σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (finiteSpaces.{u} : SSet.{u + 1}),
    IsInitial _ (σ.app (op ⦋0⦌) (squareShapeVertex 0 0)) ∧
    IsFinal _ (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)) ∧
    IsFinal _ (σ.app (op ⦋0⦌) (squareShapeVertex 0 1)) ∧
    IsPushoutSquare σ ∧
    squareRightEdge σ = (functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) _).symm s.val

private theorem exists_pushoutZeroSphere :
    ∃ s : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌, IsPushoutZeroSphere s := by
  let S : SSet.{u + 1} := finiteSpaces.{u}
  let : S.Quasicategory := finiteSpaces_quasicategory
  obtain ⟨⟨o, ho⟩, hPush⟩ :=
    (admitsFiniteColimits_iff_hasInitialObject_and_admitsPushouts S).1 admitsFiniteColimits_finiteSpaces
  obtain ⟨p, hp⟩ := exists_isFinal_finiteSpaces.{u}
  obtain ⟨hInit⟩ := (SimplicialMap.IsHInitial.of_isInitial ho).isInitial_homotopyCategory
  obtain ⟨f, _⟩ := exists_edge_of_homotopyCategory_hom (hInit.to (HomotopyCategory.mk p))
  let a : (Δ[1] : SSet.{u + 1}) ⟶ S := SSet.yonedaEquiv.symm f.edge
  obtain ⟨σ, hσ, hTop, hLeft⟩ := SaturatedPushoutSquares.exists_isPushoutSquare hPush a a rfl
  have ha₀ : a.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = o := by
    have eq := stdSimplex.yonedaEquiv_δ_comp a (1 : Fin 2)
    rw [show SSet.yonedaEquiv a = f.edge from Equiv.apply_symm_apply _ _, f.src_eq] at eq
    rwa [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const] at eq
  have ha₁ : a.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = p := by
    have eq := stdSimplex.yonedaEquiv_δ_comp a (0 : Fin 2)
    rw [show SSet.yonedaEquiv a = f.edge from Equiv.apply_symm_apply _ _, f.tgt_eq] at eq
    rwa [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const] at eq
  have h00 : σ.app (op ⦋0⦌) (squareShapeVertex 0 0) = o :=
    (congrArg (fun g : Δ[1] ⟶ S ↦ g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) hTop).trans
      ha₀
  have h10 : σ.app (op ⦋0⦌) (squareShapeVertex 1 0) = p :=
    (congrArg (fun g : Δ[1] ⟶ S ↦ g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) hTop).trans
      ha₁
  have h01 : σ.app (op ⦋0⦌) (squareShapeVertex 0 1) = p :=
    (congrArg (fun g : Δ[1] ⟶ S ↦ g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) hLeft).trans
      ha₁
  let v := functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) S (squareRightEdge σ)
  have hv : v ∈ (pointedFiniteSpaces.{u}).obj (op ⦋0⦌) := by
    change v ∈ (pointedObjects S).obj (op ⦋0⦌)
    rw [pointedObjects_eq_fullSubcategory, mem_fullSubcategory_obj_zero]
    change stronglyFinal S (HomotopyCategory.mk ((arrowEndpoint S 0).app (op ⦋0⦌) v))
    apply (stronglyFinal_iff_isFinal _).2
    dsimp only [v]
    rw [arrowEndpoint_eq_evalAtVertex, evalAtVertex_app_functionSpaceVertexEquiv]
    change IsFinal S (σ.app (op ⦋0⦌) (squareShapeVertex 1 0))
    rwa [h10]
  exact ⟨⟨v, hv⟩, σ, h00 ▸ ho, h10 ▸ hp, h01 ▸ hp, hσ,
    (Equiv.symm_apply_apply _ _).symm⟩

/-- HA 1.4.4.9, (1) ⇒ (3), using the spectral lift and full-faithfulness criteria. -/
private theorem presentableStable_to_spectralLocalization
    (hExcision : HASpec.excisiveSpectrumObjects.{u})
    (hFullyFaithful : HASpec.fullyFaithfulToSpectrumObjects.{u})
    (s : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌) (hs : IsPushoutZeroSphere s)
    (C : SSet.{u + 1}) [C.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, u + 1} C ∧ IsStableQuasicategory C) :
    ∃ (E : SSet.{u}) (_ : E.Quasicategory)
      (L : spectralPresheaves E ⟶ C) (G : C ⟶ spectralPresheaves E),
        IsQuasicategoryLeftAdjoint L G ∧ SimplicialMap.IsFullyFaithful G ∧
        ∃ κ : Cardinal.{u}, IsSmallKappaContinuous.{u + 1, u, u} (L ≫ G) κ := by
  -- Start with the fully faithful presheaf embedding supplied by HTT 5.5.1.1.
  obtain ⟨A, _, _, L₀, G₀, hAdj₀, hG₀, _⟩ :=
    exists_accessibleLocalization_printedPresheaves_of_isIndPresentable
      (isPresentableQuasicategory_iff_isIndAccessible.1 hC.1)
  let P := printedPresheaves A
  let : P.Quasicategory := quasicategory_ihom _ _
  let SP : SSet.{u + 1} := spectrumObjects P
  let : SP.Quasicategory := quasicategory_spectrumObjects P
  have hP : IsPresentableQuasicategory.{u, u + 1} P := isPresentableQuasicategory_printedPresheaves A
  have hFinite (J : SSet.{u + 1}) [J.Finite] (p : J ⟶ P) :
      ∃ q : simplicialLeftCone J ⟶ P, simplicialLeftConeDiagram.app J ≫ q = p ∧ IsLimitDiagram q := by
    let : FunctorToTypes.Small.{u} J := fun _ ↦ inferInstance
    exact IsPresentableQuasicategory.exists_limitDiagram.{u, 0} hP p
  have hStable := isStable_iff_isStableQuasicategory.2 hC.2
  have hReducedExcisive : IsReduced G₀ ∧ IsExcisive G₀ :=
    (reduced_excisive_iff_preservesFiniteLimits hStable).2
      (fun _ _ q hq ↦ hAdj₀.isLimitDiagram_comp q hq)
  let X := reducedExcisiveFunctors C SP
  let Y := reducedExcisiveFunctors C P
  let : (X : SSet.{u + 1}).Quasicategory := quasicategory_reducedExcisiveFunctors C SP
  let : (Y : SSet.{u + 1}).Quasicategory := quasicategory_reducedExcisiveFunctors C P
  let y : (Y : SSet.{u + 1}) _⦋0⦌ :=
    ⟨functionSpaceVertexEquiv C P G₀,
      ⟨(mem_fullSubcategory_obj_zero _ _).2 (by
         change IsExcisive ((functionSpaceVertexEquiv C P).symm ((functionSpaceVertexEquiv C P) G₀))
         simpa only [Equiv.symm_apply_apply] using hReducedExcisive.2),
       (mem_fullSubcategory_obj_zero _ _).2 (by
         change IsReduced ((functionSpaceVertexEquiv C P).symm ((functionSpaceVertexEquiv C P) G₀))
         simpa only [Equiv.symm_apply_apply] using hReducedExcisive.1)⟩⟩
  obtain ⟨σ, hi, ha, hb, hp, he⟩ := hs
  let z : {v : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌ // IsZeroSphere v} :=
    ⟨s, isZeroSphere_of_isPushoutSquare σ hi ha hb hp he⟩
  let Ω := omegaInfinity P z
  obtain ⟨θ, hθ, hEquiv⟩ :=
    hExcision C P hStable.1 hStable.admitsFiniteColimits hFinite s ⟨σ, hi, ha, hb, hp, he⟩
  -- Essential surjectivity in HA 1.4.2.22 produces the lift of this embedding.
  have hEss := ((categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse θ).1
    hEquiv.categoricalEquivalences).1
  obtain ⟨x₀, ⟨i⟩⟩ := hEss.mem_essImage (HomotopyCategory.mk y)
  let x := HomotopyCategory.objEquiv x₀
  let G := (functionSpaceVertexEquiv C SP).symm x.val
  have hMemG : IsReduced G ∧ IsExcisive G :=
    ⟨(mem_fullSubcategory_obj_zero _ _).1 x.property.2,
     (mem_fullSubcategory_obj_zero _ _).1 x.property.1⟩
  have hComp :
      Y.ι.app (op ⦋0⦌) (θ.app (op ⦋0⦌) x) = functionSpaceVertexEquiv C P (G ≫ Ω) := by
    change (θ ≫ Y.ι).app (op ⦋0⦌) x = _
    rw [hθ]
    change ((ihom C).map Ω).app (op ⦋0⦌) x.val = _
    rw [← Equiv.apply_symm_apply (functionSpaceVertexEquiv C SP) x.val]
    exact functionSpaceVertexEquiv_post G Ω
  have hHom : AreHomotopic (G ≫ Ω) G₀ := by
    apply (areHomotopic_iff_nonempty_iso _ _).2
    rw [← hComp]
    exact ⟨(mapHomotopyCategory Y.ι).mapIso i⟩
  have hPf := IsPresentableQuasicategory.exists_final.{u, 0} hP
  have hPp : AdmitsPullbacks P :=
    fun p ↦ IsPresentableQuasicategory.exists_limitDiagram.{u, 0} hP p
  have hSPStable : IsStable SP := isStable_spectrumObjects hPf hPp
  have hExact := (reduced_excisive_iff_isExact hStable hSPStable).1 hMemG
  obtain ⟨_, hSP, hEval⟩ := HABook.presentableSpectrumObjects.{u}.2 P hP
  obtain ⟨L, hAdj⟩ := ((hEval z).2 C hC.1 hC.2 G hExact).2
    ⟨L₀, hAdj₀.of_areHomotopic_right hHom.symm⟩
  have hG : SimplicialMap.IsFullyFaithful G :=
    hFullyFaithful C P hC.2 hFinite s ⟨σ, hi, ha, hb, hp, he⟩ G hExact
      (isFullyFaithful_of_areHomotopic hHom.symm hG₀)
  let K := (SSet.uliftFunctor.{u + 1, u}).obj A.op
  have hSpaces := isPresentableQuasicategory_spaces.{u}
  let e : SP ≅ spectralPresheaves A.op :=
    spectrumObjectsFunctorCategoryIso K
      (IsPresentableQuasicategory.exists_final.{u, 0} hSpaces)
      (fun p ↦ IsPresentableQuasicategory.exists_limitDiagram.{u, 0} hSpaces p)
  obtain ⟨hSpectralQuasicategory, hSpectralPresentable, _⟩ :=
    spectralPresheaves_presentable_stable A.op
  let : (spectralPresheaves A.op).Quasicategory := hSpectralQuasicategory
  let L' := e.inv ≫ L
  let G' := G ≫ e.hom
  have hAdj' : IsQuasicategoryLeftAdjoint L' G' :=
    hAdj.of_endpointIso e.symm (Iso.refl C) (by simp [L']) (by simp [G'])
  have hG' : SimplicialMap.IsFullyFaithful G' :=
    SimplicialMap.IsFullyFaithful.comp_of_quasicategories hG
      (categoricalEquivalences.fullyFaithful (categoricalEquivalences.of_isIso e.hom))
  obtain ⟨κ, hκ, hCol⟩ :=
    exists_isSmallKappaContinuous_rightAdjoint_of_isLocalizationAdjunction hAdj' hG'
      hSpectralPresentable.1 hC.1.1
  exact ⟨A.op, quasicategory_op, L', G', hAdj', hG', κ,
    AccessibleFunctorsDefinition.isSmallKappaContinuous_comp (hAdj'.isSmallKappaContinuous hCol) hκ⟩

/-- Higher Algebra, Proposition 1.4.4.9 (p. 159). A quasicategory is presentable and
stable precisely when it is an accessible left-exact localization of a presentable
stable quasicategory, equivalently of a small diagram category of spectra. -/
public theorem presentableStableCharacterization :
    HASpec.presentableStableCharacterization.{u} := by
  obtain ⟨s, hs⟩ := exists_pushoutZeroSphere.{u}
  apply presentableStableCharacterization_of_implication
  intro C _ hC
  obtain ⟨E, hE, L, G, hAdj, hG, κ, hκ⟩ :=
    presentableStable_to_spectralLocalization excisiveSpectrumObjects
      fullyFaithfulToSpectrumObjects s hs C hC
  obtain ⟨hQ, _, hStable⟩ := spectralPresheaves_presentable_stable E
  let : (spectralPresheaves E).Quasicategory := hQ
  exact ⟨E, hE, L, G, hAdj, hG,
    isLeftExact_of_leftAdjoint hStable (isStable_iff_isStableQuasicategory.2 hC.2) hAdj, κ, hκ⟩

end HABook
