module

public import HASpec.Ch01.S04.S04.I006
import HABook.Ch01.S04.S04.I005
import HigherToposTheory.Chapter5.AdjointFunctorPairings
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.CompletelyCompactSpaces
import HigherToposTheory.Chapter5.LiteralColimitPreservingPresentability
import HigherToposTheory.Chapter5.PresentableAdjointFunctor
import HigherToposTheory.Chapter5.PresheafPresentability
import HigherToposTheory.Chapter6.GeometricMorphismDuality
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open CartesianMonoidalCategory (lift fst snd)
open HigherAlgebra.Spectra
open HigherToposTheory.AdjointFunctorCategories
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u v

private theorem isIso_evalAtVertex_of_isTerminal {A D : SSet.{v}} (hA : IsTerminal A)
    (a : A _⦋0⦌) : IsIso (evalAtVertex a D) := by
  let F := (ihom A).obj D
  have h : snd A F ≫ lift (SSet.const a) (𝟙 F) = 𝟙 (A ⊗ F) := by
    apply CartesianMonoidalCategory.hom_ext
    · exact hA.hom_ext _ _
    · simp
  refine ⟨⟨curry (snd A D), ?_, ?_⟩⟩
  · apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, CartesianMonoidalCategory.whiskerLeft_snd,
      ← Category.id_comp (evalAtVertex a D), comp_evalAtVertex, ← Category.assoc, h,
      Category.id_comp]
  · rw [comp_evalAtVertex, uncurry_curry, CartesianMonoidalCategory.lift_snd]

private theorem areHomotopic_evalAtVertex_of_iso {A D : SSet.{v}} {x y : A _⦋0⦌}
    (e : HomotopyCategory.mk x ≅ HomotopyCategory.mk y) :
    AreHomotopic (evalAtVertex x D) (evalAtVertex y D) := by
  let F := (ihom A).obj D
  -- Transpose evaluation with the two factors interchanged.
  let ev : A ⟶ (ihom F).obj D := curry (lift (snd F A) (fst F A) ≫ (ihom.ev A).app D)
  have hev (a : A _⦋0⦌) :
      ev.app (op ⦋0⦌) a = functionSpaceVertexEquiv F D (evalAtVertex a D) := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp]
    apply uncurry_injective
    dsimp only [ev]
    rw [uncurry_natural_left, uncurry_curry]
    change _ = uncurry (LeanFormalizations.Quasicategories.functionSpaceDiagramPoint _)
    have hPoint : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{v}) ⟶ Δ[0]) =
        𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
    have hUncurry :=
      LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint (evalAtVertex a D)
        (Δ[0] : SSet.{v})
    rw [hPoint, Category.id_comp] at hUncurry
    have hSwap : F ◁ (SSet.const a : (Δ[0] : SSet.{v}) ⟶ A) ≫ lift (snd F A) (fst F A) =
        fst F Δ[0] ≫ lift (SSet.const a) (𝟙 F) := by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [CartesianMonoidalCategory.whiskerLeft_snd, SSet.comp_const]
    rw [hUncurry, ← Category.id_comp (evalAtVertex a D), comp_evalAtVertex, uncurry_id_eq_ev,
      SSet.yonedaEquiv_symm_zero, ← Category.assoc, hSwap, Category.assoc]
  apply (areHomotopic_iff_nonempty_iso _ _).2
  have h := (mapHomotopyCategory ev).mapIso e
  change HomotopyCategory.mk (ev.app (op ⦋0⦌) x) ≅
    HomotopyCategory.mk (ev.app (op ⦋0⦌) y) at h
  rw [hev, hev] at h
  exact ⟨h⟩

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem categoricalEquivalences_evalAtFinal_spaces
    (D : SSet.{u + 1}) [D.Quasicategory] (hD : IsPresentableQuasicategory.{u, u + 1} D)
    (hRestriction : categoricalEquivalences
      ((ColimitPreservingFunctorPresentability.colimitPreservingFunctors.{u, u + 1}
        (printedPresheaves (Δ[0] : SSet.{u})) D).ι ≫
        (pre (printedYonedaEmbedding (Δ[0] : SSet.{u}))).app D))
    (t : spaces.{u} _⦋0⦌) (ht : IsFinal spaces.{u} t) :
    categoricalEquivalences ((FunLeft spaces.{u} D).ι ≫ evalAtVertex t D) := by
  let A : SSet.{u} := Δ[0]
  let a : ((SSet.uliftFunctor.{u + 1, u}).obj A) _⦋0⦌ :=
    ULift.up (stdSimplex.obj₀Equiv.symm 0)
  let P := printedPresheaves A
  let j := printedYonedaEmbedding A
  let e : P ≅ spaces.{u} := presheaves.pointIso
  -- Presentability identifies the domain of Yoneda restriction with the left adjoints.
  have hPresheaf : categoricalEquivalences ((FunLeft P D).ι ≫ (pre j).app D) := by
    have hSub : FunLeft P D = ColimitPreservingFunctorPresentability.colimitPreservingFunctors.{u, u + 1} P D := by
      change HigherToposTheory.fullSubcategory _ _ = HigherToposTheory.fullSubcategory _ _
      apply congrArg (HigherToposTheory.fullSubcategory ((ihom P).obj D))
      funext x
      apply propext
      exact PresentableAdjointFunctor.exists_rightAdjoint_iff_preservesSmallColimits_inAmbient.{u, u + 1}
        _ (isPresentableQuasicategory_printedPresheaves A) hD
    rw [hSub]
    exact hRestriction
  have hA : IsTerminal ((SSet.uliftFunctor.{u + 1, u}).obj A) :=
    IsTerminal.isTerminalObj SSet.uliftFunctor A stdSimplex.isTerminalObj₀
  have : IsIso (evalAtVertex a D) := isIso_evalAtVertex_of_isTerminal hA a
  have hEvalP : categoricalEquivalences ((FunLeft P D).ι ≫ evalAtVertex (j.app (op ⦋0⦌) a) D) := by
    rw [← pre_app_comp_evalAtVertex j a, ← Category.assoc]
    exact categoricalEquivalences.comp_mem _ _ hPresheaf (categoricalEquivalences.of_isIso _)
  -- The point-presheaf isomorphism reindexes left adjoints in both directions.
  let r := composeLeftAdjoint (isQuasicategoryLeftAdjoint_of_iso e) D
  let l := composeLeftAdjoint (isQuasicategoryLeftAdjoint_of_iso e.symm) D
  have hr : r ≫ (FunLeft P D).ι = (FunLeft spaces.{u} D).ι ≫ (pre e.hom).app D :=
    composeLeftAdjoint_ι _ _
  have hl : l ≫ (FunLeft spaces.{u} D).ι = (FunLeft P D).ι ≫ (pre e.inv).app D :=
    composeLeftAdjoint_ι _ _
  have : IsIso r := by
    refine ⟨⟨l, ?_, ?_⟩⟩
    · apply (cancel_mono (FunLeft spaces.{u} D).ι).1
      rw [Category.assoc, hl, ← Category.assoc, hr, Category.assoc, ← NatTrans.comp_app,
        ← pre_map, e.inv_hom_id, pre_id, NatTrans.id_app]
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    · apply (cancel_mono (FunLeft P D).ι).1
      rw [Category.assoc, hr, ← Category.assoc, hl, Category.assoc, ← NatTrans.comp_app,
        ← pre_map, e.hom_inv_id, pre_id, NatTrans.id_app]
      exact (Category.comp_id _).trans (Category.id_comp _).symm
  have hEval : categoricalEquivalences
      ((FunLeft spaces.{u} D).ι ≫ evalAtVertex printedPointYonedaValue.{u} D) := by
    have h := categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso r) hEvalP
    rwa [← Category.assoc, hr, Category.assoc, pre_app_comp_evalAtVertex] at h
  -- The comparison of final vertices induces a homotopy on the exact evaluation maps.
  have hYonedaFinal : IsFinal spaces.{u} printedPointYonedaValue.{u} :=
    isFinal_of_nonempty_iso isFinal_onePointSpace ⟨printedPointYonedaIsoOnePoint.symm⟩
  obtain ⟨hy⟩ := (SimplicialMap.isHFinal_of_isFinal hYonedaFinal).isTerminal_homotopyCategory
  obtain ⟨ht⟩ := (SimplicialMap.isHFinal_of_isFinal ht).isTerminal_homotopyCategory
  exact (categoricalEquivalences_iff_of_areHomotopic
    ((areHomotopic_evalAtVertex_of_iso (D := D) (hy.uniqueUpToIso ht)).comp_left
      (FunLeft spaces.{u} D).ι)).1 hEval

set_option backward.isDefEq.respectTransparency false in
/-- Higher Algebra, Corollary 1.4.4.6. Evaluation on the sphere spectrum
is a categorical equivalence from left adjoints into a presentable stable
quasicategory. -/
public theorem HABook.spectraUniversalProperty : HASpec.spectraUniversalProperty.{u} := by
  intro D _ hD hStable s hs Ωinf suspInf adj t ht sphereSpectrum FunLSpD
  obtain ⟨θ, hθ, hEquiv⟩ := HABook.leftAdjointSpectrumObjects.{u} spaces.{u} D
    isPresentableQuasicategory_spaces hD hStable s hs suspInf adj
  apply (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
  have hRestriction :=
    LiteralColimitPreservingPresentability.categoricalEquivalences_printedYonedaRestriction_colimitPreservingFunctors
      (Δ[0] : SSet.{u}) hD.2
  have h := categoricalEquivalences.comp_mem _ _
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1 hEquiv)
    (categoricalEquivalences_evalAtFinal_spaces D hD hRestriction t ht)
  change θ ≫ (FunLeft spaces.{u} D).ι =
    FunLSpD.ι ≫ (pre suspInf).app D at hθ
  exact (show θ ≫ ((FunLeft spaces.{u} D).ι ≫ evalAtVertex t D) =
      FunLSpD.ι ≫ evalAtVertex sphereSpectrum D by
    rw [← Category.assoc, hθ, Category.assoc, pre_app_comp_evalAtVertex]) ▸ h
