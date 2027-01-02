module

public import HigherAlgebra.ModelCategory.StrictDiagramLocalization.Simplicial
public import HigherAlgebra.ModelCategory.StrictDiagramLocalization.SmallCopies
import HigherToposTheory.Chapter1.ProjectiveDiagramCofibrationGeneration
import HigherAlgebra.Localization.HomotopySections
import HigherAlgebra.Localization.InvertingEdgeClasses
-- The values of cofibrant diagrams are compared with the cofibrations privately there.
import all HigherToposTheory.Chapter1.DiagramModelPostcomposition
-- The Quillen adjunction of an equivalence of model categories is private there, and so is the
-- localization of the nerve of a small copy.
import all HigherAlgebra.ModelCategory.UnderlyingPresentable

/-!
# Strict diagrams in a combinatorial model category

Let `A` be a combinatorial model category and `I` a small category. Consider the projective or the
injective model structure on the functors from `I` to `A`. We show that the localization of the
category of cofibrant diagrams at the objectwise weak equivalences is the `∞`-category of diagrams
in the localization of `A` (`exists_categoricalEquivalence_diagrams`).

By Dugger's theorem there is a left Quillen equivalence from a combinatorial simplicial model
category `N` to `A`. It gives a left Quillen equivalence between the projective model structures on
diagrams. The result for the bifibrant diagrams in `N` therefore gives the result for all diagrams
in `A` with the objectwise weak equivalences (`isDiagramLocalization_evaluation`). The inclusion of
the cofibrant diagrams does not change the localization. All categories are compared through small
copies in a common universe, and at the end we return to the original universes.
-/

public section

open CategoryTheory HomotopicalAlgebra HigherToposTheory HigherToposTheory.MarkedSSet
open HigherAlgebra.Localization MonoidalClosed MorphismProperty
open LeanFormalizations.Quasicategories (quasicategory_ulift_iff)
open scoped Simplicial

universe w v u

namespace HigherAlgebra.ModelCategory

noncomputable section

attribute [local instance] smallCopyWeakEquivalences containsIdentities_smallCopyWeakEquivalences
  isStableUnderComposition_smallCopyWeakEquivalences kanQuillenModelCategory
attribute [local instance] CategoryTheory.uliftCategory

variable {A : Type u} [Category.{v} A] [ModelCategory A]

/-- Each combinatorial model category is the target of a left Quillen equivalence from a
combinatorial simplicial model category. -/
private theorem exists_simplicialPresentation (hA : IsCombinatorialModelCategory.{w} A) :
    ∃ (N : Type (w + 1)) (_ : Category.{w} N) (_ : SimplicialCategory N) (_ : ModelCategory N)
      (F : N ⥤ A) (G : A ⥤ N) (adj : F ⊣ G) (q : IsQuillenAdjunction adj),
      IsCombinatorialModelCategory.{w} N ∧ IsSimplicialModelCategory.{w} N ∧
        q.WeakEquivalenceCriterion := by
  have := hA.isLocallyPresentable
  obtain ⟨_, hW, hF, hM⟩ := exists_modelCategory_of_equivalence.{w}
    (ShrinkHoms.equivalence.{w} A).symm inferInstance hA
  have := hM.isLocallyPresentable
  obtain ⟨J, _, _, _, hN, -, hS, -, q, hq⟩ :=
    CombinatorialModelPresentability.exists_duggerPresentation_of_combinatorial _ hM
  obtain ⟨q₁, hq₁⟩ := exists_isQuillenAdjunction _ hW hF
  exact ⟨Jᵒᵖ ⥤ SSet.{w}, inferInstance,
    WeakExponentialLimit.Dugger.projectivePresheafEnrichedOrdinaryCategory Jᵒᵖ, _, _, _, _,
    q.comp q₁, hN, hS, q.weakEquivalenceCriterion_comp q₁ hq hq₁⟩

variable {I : Type w} [SmallCategory I]

/-- The projective fibrations and the weak equivalences determine the cofibrations. -/
private theorem cofibrations_eq_projectiveCofibrations [ModelCategory (I ⥤ A)]
    (hW : weakEquivalences (I ⥤ A) = diagramWeakEquivalences I A)
    (hF : fibrations (I ⥤ A) = projectiveFibrations I A) :
    cofibrations (I ⥤ A) = projectiveCofibrations I A := by
  rw [← trivialFibrations_llp, trivialFibrations, hF, hW]
  rfl

-- This lemma is adapted from work by ochachacha.
/-- A model structure on diagrams with the objectwise weak equivalences is combinatorial if its
fibrations are the projective fibrations or its cofibrations are the injective cofibrations. -/
theorem isCombinatorialModelCategory_diagrams (hA : IsCombinatorialModelCategory.{w} A)
    [m : ModelCategory (I ⥤ A)] (hW : weakEquivalences (I ⥤ A) = diagramWeakEquivalences I A)
    (hM : fibrations (I ⥤ A) = projectiveFibrations I A ∨
      cofibrations (I ⥤ A) = injectiveCofibrations I A) :
    IsCombinatorialModelCategory.{w} (I ⥤ A) := by
  have := hA.isLocallyPresentable
  obtain ⟨G, H, _, _, -, -, hG, hH⟩ := hA.exists_generators
  obtain ⟨P, M, G', H', hG', hH', hI, ⟨hPC, hPW, hPF, hPG, hPH⟩, hMC, hMW, -, hMG, hMH⟩ :=
    exists_diagramModelStructures I A G H hG hH
  let := m
  rcases hM with hF | hC
  · have hc := cofibrations_eq_projectiveCofibrations hW hF
    have ht : trivialCofibrations (I ⥤ A) = (projectiveFibrations I A).llp := by
      rw [← fibrations_llp, hF]
    have hPt : letI := P; trivialCofibrations (I ⥤ A) = (projectiveFibrations I A).llp := by
      let := P
      rw [← fibrations_llp, hPF]
    exact ⟨hI, ⟨projectiveGenerators I G, inferInstance, hc.trans (hPC.symm.trans hPG)⟩,
      ⟨projectiveGenerators I H, inferInstance, ht.trans (hPt.symm.trans hPH)⟩⟩
  · have ht : trivialCofibrations (I ⥤ A) =
        injectiveCofibrations I A ⊓ diagramWeakEquivalences I A := by
      rw [trivialCofibrations, hC, hW]
    have hMt : letI := M; trivialCofibrations (I ⥤ A) =
        injectiveCofibrations I A ⊓ diagramWeakEquivalences I A := by
      let := M
      rw [trivialCofibrations, hMC, hMW]
    exact ⟨hI, ⟨G', hG', hC.trans (hMC.symm.trans hMG)⟩,
      ⟨H', hH', ht.trans (hMt.symm.trans hMH)⟩⟩

omit [ModelCategory A] in
/-- Evaluation commutes with postcomposition. -/
private theorem map_evaluation {C : Type*} [Category* C] (F : A ⥤ C) {x y : I × (I ⥤ A)}
    (f : x ⟶ y) :
    F.map ((evaluationUncurried I A).map f) = (evaluationUncurried I C).map
      (X := (x.1, x.2 ⋙ F)) (Y := (y.1, y.2 ⋙ F)) (f.1, Functor.whiskerRight f.2 F) :=
  F.map_comp _ _

/-- Postcomposition with a left Quillen equivalence is a left Quillen equivalence for the projective
model structures on diagrams. -/
private theorem exists_projective_quillenEquivalence {N : Type (w + 1)} [Category.{w} N]
    [ModelCategory N] {F : N ⥤ A} {G : A ⥤ N} {adj : F ⊣ G} (q : IsQuillenAdjunction adj)
    (hq : q.WeakEquivalenceCriterion) (hN : IsCombinatorialModelCategory.{w} N)
    (hA : IsCombinatorialModelCategory.{w} A) [P : ModelCategory (I ⥤ A)]
    (hW : weakEquivalences (I ⥤ A) = diagramWeakEquivalences I A)
    (hF : fibrations (I ⥤ A) = projectiveFibrations I A) :
    ∃ _ : ModelCategory (I ⥤ N), weakEquivalences (I ⥤ N) = diagramWeakEquivalences I N ∧
      fibrations (I ⥤ N) = projectiveFibrations I N ∧
        ∃ q₁ : IsQuillenAdjunction (adj.whiskerRight I), q₁.WeakEquivalenceCriterion := by
  have := hA.isLocallyPresentable
  have := hN.isLocallyPresentable
  obtain ⟨G₀, H₀, _, _, -, -, hG, hH⟩ := hA.exists_generators
  obtain ⟨-, IA, -, -, -, -, -, -, hIC, hIW, hIF, -⟩ :=
    exists_diagramModelStructures I A G₀ H₀ hG hH
  obtain ⟨G₁, H₁, _, _, -, -, hG₁, hH₁⟩ := hN.exists_generators
  obtain ⟨PN, IN, -, -, -, -, -, ⟨-, hPW, hPF, -⟩, hIC', hIW', hIF', -⟩ :=
    exists_diagramModelStructures I N G₁ H₁ hG₁ hH₁
  obtain ⟨⟨q₁, hq₁⟩, -⟩ := diagramModelPostcomposition (J := I) q PN IN P IA ⟨hPW, hPF⟩ ⟨hW, hF⟩
    ⟨hIC', hIW', hIF'⟩ ⟨hIC, hIW, hIF⟩
  let := P
  let := PN
  exact ⟨PN, hPW, hPF, q₁,
    q₁.left_isEquivalence_iff_criterion.1 (hq₁ (q.left_isEquivalence_iff_criterion.2 hq))⟩

/-- The projective model structure on diagrams exists. -/
private theorem exists_projectiveModelCategory (hA : IsCombinatorialModelCategory.{w} A) :
    ∃ _ : ModelCategory (I ⥤ A), weakEquivalences (I ⥤ A) = diagramWeakEquivalences I A ∧
      fibrations (I ⥤ A) = projectiveFibrations I A := by
  have := hA.isLocallyPresentable
  obtain ⟨G, H, _, _, -, -, hG, hH⟩ := hA.exists_generators
  obtain ⟨P, -, -, -, -, -, -, ⟨-, hW, hF, -⟩, -⟩ := exists_diagramModelStructures I A G H hG hH
  exact ⟨P, hW, hF⟩

/-- Evaluation at an object preserves objectwise weak equivalences. -/
private theorem weakEquivalence_evaluation_map [CategoryWithWeakEquivalences (I ⥤ A)]
    (hW : weakEquivalences (I ⥤ A) = diagramWeakEquivalences I A) (i : I) {X Y : I ⥤ A}
    (f : X ⟶ Y) (hf : WeakEquivalence f) :
    WeakEquivalence ((evaluationUncurried I A).map (X := (i, X)) (Y := (i, Y)) (𝟙 i, f)) := by
  have h : WeakEquivalence (f.app i) :=
    (diagramWeakEquivalences_iff f).1 (hW ▸ (weakEquivalence_iff f).1 hf) i
  have e : (evaluationUncurried I A).map (X := (i, X)) (Y := (i, Y)) (𝟙 i, f) = f.app i :=
    (congrArg (· ≫ f.app i) (X.map_id i)).trans (Category.id_comp _)
  exact e ▸ h

/-- The evaluation of diagrams in a combinatorial model category is a diagram localization, for the
objectwise weak equivalences. -/
theorem isDiagramLocalization_evaluation (hA : IsCombinatorialModelCategory.{w} A)
    [c : CategoryWithWeakEquivalences (I ⥤ A)]
    (hc : weakEquivalences (I ⥤ A) = diagramWeakEquivalences I A) :
    IsDiagramLocalization (smallCopyDiagram.{max u v (w + 1), max u v (w + 1), max u v (w + 1)}
      ((ULift.downFunctor : ULift.{w + 1} I ⥤ I).prod (𝟭 (I ⥤ A)) ⋙ evaluationUncurried I A)) := by
  obtain ⟨N, _, _, _, F, G, adj, q, hN, hS, hq⟩ := exists_simplicialPresentation hA
  obtain ⟨P, hW, hF⟩ := exists_projectiveModelCategory (I := I) hA
  obtain rfl : c = ModelCategory.categoryWithWeakEquivalences :=
    congrArg CategoryWithWeakEquivalences.mk (hc.trans hW.symm)
  obtain ⟨E, _, _, e, hE, heW, heF, h, H⟩ := exists_isDiagramLocalization_bifibrant hN hS I
  obtain ⟨PN, hPW, hPF, q₁, hq₁⟩ := exists_projective_quillenEquivalence (I := I) q hq hN hA hW hF
  obtain ⟨q₀, hq₀⟩ := exists_isQuillenAdjunction e (hPW ▸ heW) (hPF ▸ heF)
  have hqE := q₀.weakEquivalenceCriterion_comp q₁ hq₀ hq₁
  have hA' := isCombinatorialModelCategory_diagrams hA hW (.inl hF)
  let K : E ⥤ I ⥤ A := e.functor ⋙ (Functor.whiskeringRight I N A).obj F
  have hKN ⦃X Y : BifibrantObject N⦄ (f : X ⟶ Y) (hf : WeakEquivalence f) :
      WeakEquivalence ((BifibrantObject.ι ⋙ F).map f) := by
    have : IsCofibrant X.obj := X.property.1
    have : IsCofibrant Y.obj := Y.property.1
    have := (weakEquivalence_iff_of_objectProperty N f).1 hf
    exact q.map_cofibrant_weakEquivalence f.hom
  have hKE ⦃X Y : BifibrantObject E⦄ (f : X ⟶ Y) (hf : WeakEquivalence f) :
      WeakEquivalence ((BifibrantObject.ι ⋙ K).map f) := by
    have : IsCofibrant X.obj := X.property.1
    have : IsCofibrant Y.obj := Y.property.1
    have := (weakEquivalence_iff_of_objectProperty E f).1 hf
    exact (q₀.comp q₁).map_cofibrant_weakEquivalence f.hom
  have hN' := absoluteCartesianEquivalences_smallCopyMap_bifibrantObject.{max u v (w + 1)}
    q hq hN hA hKN
  have hE' := absoluteCartesianEquivalences_smallCopyMap_bifibrantObject.{max u v (w + 1)}
    (q₀.comp q₁) hqE hE hA' hKE
  have H₁ := (isDiagramLocalization_comp_iff _ _ _ hN').2 (H.asSmall.{max u v (w + 1)})
  refine (isDiagramLocalization_prod_comp_iff _ _ ?_ _ hE').1 ?_
  · exact fun j x y f hf ↦ (weakEquivalence_smallCopy_iff _).2
      (weakEquivalence_evaluation_map hW _ _ ((weakEquivalence_smallCopy_iff f).1 hf))
  · refine cast (congrArg IsDiagramLocalization ?_) H₁
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun x y f ↦ ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact congrArg AsSmall.up.{v, u, max u v (w + 1)}.map (map_evaluation F _)

/-- The evaluation of the cofibrant diagrams is a diagram localization. -/
private theorem isDiagramLocalization_cofibrant (hA : IsCombinatorialModelCategory.{w} A)
    [ModelCategory (I ⥤ A)] (hA' : IsCombinatorialModelCategory.{w} (I ⥤ A))
    (hW : weakEquivalences (I ⥤ A) = diagramWeakEquivalences I A) :
    IsDiagramLocalization (smallCopyDiagram.{max u v, 0, w}
      ((𝟭 I).prod (CofibrantObject.ι (C := I ⥤ A)) ⋙ evaluationUncurried I A)) := by
  have hi {X Y : CofibrantObject (I ⥤ A)} (f : X ⟶ Y) := weakEquivalence_iff_of_objectProperty _ f
  refine IsDiagramLocalization.of_asSmall.{w + 1} (fun j x y f hf ↦
    (weakEquivalence_smallCopy_iff _).2 (weakEquivalence_evaluation_map hW _ _
      ((hi _).1 ((weakEquivalence_smallCopy_iff f).1 hf)))) ?_
  -- The comparisons of the small copies of `I`, of the diagrams and of `A`.
  let KI : AsSmall.{w + 1} (AsSmall.{max u v} I) ⥤ AsSmall.{max u v (w + 1)} (ULift.{w + 1} I) :=
    AsSmall.down ⋙ AsSmall.down ⋙ ULift.upFunctor ⋙ AsSmall.up
  let KI' : AsSmall.{max u v (w + 1)} (ULift.{w + 1} I) ⥤ AsSmall.{w + 1} (AsSmall.{max u v} I) :=
    AsSmall.down ⋙ ULift.downFunctor ⋙ AsSmall.up ⋙ AsSmall.up
  have : IsIso (nerveMap KI) := ⟨nerveMap KI', rfl, rfl⟩
  have H := (isDiagramLocalization_evaluation (I := I) hA hW).prod_id_comp KI
    (SSet.categoricalEquivalences.of_isIso _)
  have hE ⦃X Y : I ⥤ A⦄ (f : X ⟶ Y) (i : I) (hf : WeakEquivalence f) :=
    (weakEquivalence_smallCopy_iff (AsSmall.up.{v, u, max u v (w + 1)}.map _)).2
      (weakEquivalence_evaluation_map hW i f hf)
  have H₁ := (isDiagramLocalization_prod_comp_iff
    (smallCopyMap.{max u v (w + 1), max u v (w + 1)} (CofibrantObject.ι (C := I ⥤ A))) _
    (fun _ _ _ f hf ↦ hE _ _ ((weakEquivalence_smallCopy_iff f).1 hf)) _
    (absoluteCartesianEquivalences_smallCopyMap_cofibrantObject.{max u v (w + 1)} hA'
      fun _ _ f hf ↦ (hi f).1 hf)).2 H
  have hB := absoluteCartesianEquivalences_smallCopyMap_down.{0, w + 1}
    (C := CofibrantObject (I ⥤ A))
  have hA₂ := absoluteCartesianEquivalences_smallCopyMap_down.{w, w + 1} (C := A)
  have H₂ := (isDiagramLocalization_prod_comp_iff _ _
    (fun _ _ _ f hf ↦ hE _ _ ((hi _).1 ((weakEquivalence_smallCopy_iff f).1 hf))) _ hB).2 H₁
  exact (isDiagramLocalization_comp_iff _ _ _ hA₂).1 H₂

-- This lemma is adapted from work by ochachacha.
/-- The values of cofibrant diagrams are cofibrant, if the fibrations are the projective fibrations
or the cofibrations are the injective cofibrations. -/
theorem isCofibrant_obj_of_isCofibrant_diagram (hA : IsCombinatorialModelCategory.{w} A)
    [ModelCategory (I ⥤ A)] (hW : weakEquivalences (I ⥤ A) = diagramWeakEquivalences I A)
    (hM : fibrations (I ⥤ A) = projectiveFibrations I A ∨
      cofibrations (I ⥤ A) = injectiveCofibrations I A) (X : I ⥤ A) [IsCofibrant X] (i : I) :
    IsCofibrant (X.obj i) := by
  have := hA.isLocallyPresentable
  have hC : cofibrations (I ⥤ A) ≤ injectiveCofibrations I A := by
    rcases hM with hF | hC
    · have hP := cofibrations_eq_projectiveCofibrations hW hF
      obtain ⟨G, _, _, _, -, -, hG, -⟩ := hA.exists_generators
      exact hP.le.trans (projectiveDiagramCofibrationGeneration _ hP G hG).2.1
    · exact hC.le
  exact isCofibrant_obj_of_diagram hC X i

/-- Let `A` be a combinatorial model category and `I` a small category. For the projective or the
injective model structure on diagrams, a localization of the category of cofibrant diagrams at the
objectwise weak equivalences is equivalent to the `∞`-category of diagrams in a localization of `A`.
The equivalence is given by the evaluation of diagrams, after a lift of the universes. -/
theorem exists_categoricalEquivalence_diagrams (hA : IsCombinatorialModelCategory.{w} A)
    [ModelCategory (I ⥤ A)] (hW : weakEquivalences (I ⥤ A) = diagramWeakEquivalences I A)
    (hM : fibrations (I ⥤ A) = projectiveFibrations I A ∨
      cofibrations (I ⥤ A) = injectiveCofibrations I A)
    {D : SSet.{max u v}} [D.Quasicategory] {L : nerve A ⟶ D} (hL : IsLocalizationAt
      (fun _ _ e ↦ WeakEquivalence (ComposableArrows.hom (C := A) (n := 1) e.edge)) L)
    {E : SSet.{max w u v}} [E.Quasicategory] {Q : nerve (CofibrantObject (I ⥤ A)) ⟶ E}
    (hQ : IsLocalizationAt (fun _ _ e ↦ WeakEquivalence
      (ComposableArrows.hom (C := CofibrantObject (I ⥤ A)) (n := 1) e.edge)) Q) :
    ∃ F : E ⟶ (ihom (nerve (AsSmall.{max u v} I))).obj
        ((SSet.uliftFunctor.{w, max u v}).obj D),
      SSet.categoricalEquivalences F ∧
        AreHomotopic (Q ≫ F) ((Limits.nerveAsSmallIso _).hom ≫
          curriedNerve (smallCopyDiagram.{max u v, 0, w}
            ((𝟭 I).prod (CofibrantObject.ι (C := I ⥤ A)) ⋙ evaluationUncurried I A))
          ((nerveAsSmallIso.{u, v, w} A).inv ≫ (SSet.uliftFunctor.{w, max u v}).map L)) := by
  have : ((SSet.uliftFunctor.{w, max u v}).obj D).Quasicategory :=
    (quasicategory_ulift_iff D).2 inferInstance
  have : ((ihom (nerve (AsSmall.{max u v} I))).obj
      ((SSet.uliftFunctor.{w, max u v}).obj D)).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have H := isDiagramLocalization_cofibrant hA (isCombinatorialModelCategory_diagrams hA hW hM) hW
    _ _ (isLocalizationAt_asSmall.{w} hL)
  have H' := isLocalizationAt_nerveAsSmallIso_hom_comp H
  obtain ⟨F, hF⟩ := exists_areHomotopic_comp_of_isLocalizationAt hQ H'.1
  exact ⟨F, categoricalEquivalences_of_isLocalizationAt hQ H' hF, hF⟩

end

end HigherAlgebra.ModelCategory
