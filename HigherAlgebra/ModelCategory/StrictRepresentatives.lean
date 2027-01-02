module

public import HigherAlgebra.ModelCategory.StrictDiagrams
public import HigherToposTheory.Chapter1.CombinatorialModelCategory
public import HigherToposTheory.Chapter1.DiscreteSpaces
public import HigherToposTheory.Chapter4.OrdinaryNerveUniverse
public import HigherToposTheory.Chapter5.ReflectiveBousfieldLocalizations
import HigherToposTheory.Chapter4.OriginalOrdinaryStrictModelComparison
import HigherToposTheory.Chapter5.HomotopyReflection
import HigherToposTheory.Chapter5.LocalizationAtMorphismsAdjoint
import HigherToposTheory.Chapter5.PresentableAdjointFunctor.OriginalReflection
import HigherToposTheory.Chapter6.LocalModelStructure.InjectivePresheafComparison
-- The functor to the lifted simplicial category of bifibrant objects is private there.
import all HigherToposTheory.Chapter4.BifibrantDiagramNerves
-- The value of the comparison of nerves on chains of morphisms is private there.
import all HigherAlgebra.ModelCategory.SimplicialNerveLocalization
-- The comparisons with the small copy of a model category are private there.
import all HigherAlgebra.ModelCategory.UnderlyingPresentable

/-!
# Strict representatives of diagrams in the underlying ∞-category of a model category

Let `A` be a combinatorial model category. Every diagram of small ordinary shape in the underlying
∞-category of `A` is homotopic to the image of a strict diagram of cofibrant objects.

For a simplicial model category this is the comparison of the projective model structure on diagrams
with the ∞-category of diagrams. The general case follows with Dugger's theorem, because strict
diagrams can be transported along left Quillen equivalences.
-/

public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory HomotopicalAlgebra Opposite
open Limits MorphismProperty
open HigherToposTheory HigherToposTheory.MarkedSSet
open LeanFormalizations.Quasicategories (quasicategory_ulift_iff fullyFaithfulSSetULift)
open scoped Simplicial

universe t w v u z

namespace HigherAlgebra.ModelCategory

/-- The weak equivalences of the small copy of a category. -/
private abbrev asSmallWeakEquivalences (C : Type u) [Category.{v} C]
    [CategoryWithWeakEquivalences C] : CategoryWithWeakEquivalences (AsSmall.{t} C) :=
  ⟨(weakEquivalences C).inverseImage AsSmall.down⟩

/-- Strict diagrams can be tested in one localization. -/
theorem hasStrictDiagrams_of_isLocalizationAt {I : Type u} [Category.{z} I] {C : Type u}
    [Category.{z} C] [CategoryWithWeakEquivalences C] {D : SSet.{max u z}} [D.Quasicategory]
    {L : nerve C ⟶ D} (hL : IsLocalizationAt
      (fun _ _ e ↦ WeakEquivalence (ComposableArrows.hom (C := C) (n := 1) e.edge)) L)
    (H : ∀ p : nerve I ⟶ D, ∃ F : I ⥤ C, AreHomotopic (nerveMap F ≫ L) p) :
    HasStrictDiagrams I C := by
  intro D' _ L' hL' p
  obtain ⟨k, k', hk, -, h, h'⟩ := IsLocalizationAt.exists_comparison hL hL'
  obtain ⟨F, hF⟩ := H (p ≫ k')
  refine ⟨F, (hk.comp_left (nerveMap F)).symm.trans ?_⟩
  have h₁ := hF.comp_right k
  have h₂ := h'.comp_left p
  simp only [Category.assoc, Category.comp_id] at h₁ h₂ ⊢
  exact h₁.trans h₂

section Simplicial

variable {A : Type (w + 1)} [Category.{w} A] [SimplicialCategory A] [ModelCategory A]

attribute [local instance] CategoryTheory.uliftCategory

private abbrev liftEnrichment (A : Type (w + 1)) [Category.{w} A] [SimplicialCategory A]
    [ModelCategory A] : SimplicialCategory (ULift.{w} (BifibrantObject A)) :=
  { __ := uliftEnrichment (BifibrantObject A)
    homEquiv := eHomEquiv SSet.{w} (C := BifibrantObject A)
    homEquiv_id X := eHomEquiv_id SSet.{w} X.down
    homEquiv_comp {X Y Z} f g := eHomEquiv_comp SSet.{w}
      (show X.down ⟶ Y.down from f) (show Y.down ⟶ Z.down from g) }

/-- The map from the lifted nerve of a small category to the nerve of a category in a larger
universe that is given by a functor. -/
private def uliftNerveMap {I : Type w} [SmallCategory I] {C : Type (w + 1)} [Category.{w} C]
    (F : I ⥤ C) :
    (SSet.uliftFunctor.{w + 1, w}).obj (nerve I) ⟶ nerve C where
  app _ := ↾fun c ↦ c.down ⋙ F

private theorem exists_iso_modelBifibrantNerve :
    ∃ ζ : modelBifibrantNerve.{w, w + 1, w} A ⟶ SimplicialNerve (BifibrantObject A), IsIso ζ ∧
      ∀ {I : Type w} [SmallCategory I] (F : I ⥤ BifibrantObject A),
        bifibrantDiagramNerve F ≫ ζ =
          uliftNerveMap F ≫ ordinaryToSimplicialNerve (BifibrantObject A) := by
  let := liftEnrichment A
  let B := ULift.{w} (BifibrantObject A)
  let i : modelBifibrantNerve.{w, w + 1, w} A ≅ SimplicialNerve B :=
    simplicialNerveEnrichmentULiftIso.{w, w + 1} B
  let d : EnrichedFunctor SSet.{w} B (BifibrantObject A) :=
    { obj X := X.down
      map X Y := 𝟙 _
      map_id X := Category.comp_id _
      map_comp X Y Z := by
        rw [MonoidalCategory.id_tensorHom_id, Category.id_comp]
        exact Category.comp_id _ }
  let d' : EnrichedFunctor SSet.{w} (BifibrantObject A) B :=
    { obj X := ULift.up X
      map X Y := 𝟙 _
      map_id X := Category.comp_id _
      map_comp X Y Z := by
        rw [MonoidalCategory.id_tensorHom_id, Category.id_comp]
        exact Category.comp_id _ }
  let δ : SimplicialNerve B ≅ SimplicialNerve (BifibrantObject A) :=
    { hom :=
        { app n := ↾fun s ↦ s.comp SSet.{w} d
          naturality _ _ _ := by ext s; exact EnrichedFunctor.comp_assoc _ _ _ }
      inv :=
        { app n := ↾fun s ↦ s.comp SSet.{w} d'
          naturality _ _ _ := by ext s; exact EnrichedFunctor.comp_assoc _ _ _ }
      hom_inv_id := by
        ext n s
        exact EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦
          (Category.comp_id _).trans ((Category.comp_id _).trans (Category.comp_id _))
      inv_hom_id := by
        ext n s
        exact EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦
          (Category.comp_id _).trans ((Category.comp_id _).trans (Category.comp_id _)) }
  refine ⟨i.hom ≫ δ.hom, (i ≪≫ δ).isIso_hom, fun {I} _ F ↦ ?_⟩
  ext n c
  have h := simplicialNerveEnrichmentULiftIso_ordinaryChainSimplex (C := B) (n := n)
    (c.down ⋙ F ⋙ ULift.upFunctor)
  refine (congrArg (δ.hom.app n) h).trans ?_
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) fun x y ↦ ?_
  by_cases hxy : x.as.down ≤ y.as.down
  · refine (Category.comp_id _).trans ((Category.comp_id _).trans ?_)
    refine (ordinaryChainSimplex_map (C := B) _ x y hxy).trans ?_
    exact (ordinaryChainSimplex_map (c.down ⋙ F) x y hxy).symm
  · ext d z
    have hz : x.as ≤ y.as :=
      SimplicialThickening.Path.le (show SimplicialThickening.Path x.as y.as from z.obj 0)
    exact (hxy hz).elim

/-- Every diagram of small ordinary shape in the simplicial nerve of the bifibrant objects is
homotopic to a strict diagram. -/
private theorem exists_strict_bifibrant (hA : IsCombinatorialModelCategory.{w} A)
    (hS : IsSimplicialModelCategory.{w} A) {I : Type w} [SmallCategory I]
    (p : (SSet.uliftFunctor.{w + 1, w}).obj (nerve I) ⟶ SimplicialNerve (BifibrantObject A)) :
    ∃ F : I ⥤ BifibrantObject A,
      AreHomotopic (uliftNerveMap F ≫ ordinaryToSimplicialNerve (BifibrantObject A)) p := by
  have := hA.isLocallyPresentable
  have : HasLimitsOfSize.{w, w} A := hasLimitsOfSize_of_isLocallyPresentable
  have := BifibrantNerve.quasicategory hS
  obtain ⟨I₀, J₀, _, _, -, -, hI₀, hJ₀⟩ := hA.exists_generators
  obtain ⟨ζ, hζ, h⟩ := exists_iso_modelBifibrantNerve (A := A)
  have : (modelBifibrantNerve.{w, w + 1, w} A).Quasicategory := quasicategory_of_iso (asIso ζ)
  let := projectiveDiagramModelCategory I A I₀ J₀ hI₀ hJ₀
  obtain ⟨hF, hW, hC⟩ := projectiveDiagramModelCategory_classes I₀ J₀ hI₀ hJ₀ (J := I)
  have hC' : cofibrations (I ⥤ A) ≤ injectiveCofibrations I A :=
    hC ▸ LocalModelStructure.projectiveCofibrations_le_injectiveCofibrations'
  let M := OriginalOrdinaryStrictModelComparison.projectiveOfSimplicialModel
    I₀ J₀ hI₀ hJ₀ hS hC' hF hW
  obtain ⟨y, hy⟩ := exists_diagram_representative M.isCategoricalEquivalence (p ≫ inv ζ)
  rw [M.comparison_vertex y, ← areHomotopic_iff_functionSpaceIsoClass_eq] at hy
  obtain ⟨F, hF⟩ : ∃ F, AreHomotopic (bifibrantDiagramNerve F) (p ≫ inv ζ) := ⟨_, hy⟩
  have h₁ := hF.comp_right ζ
  rw [h, Category.assoc, IsIso.inv_hom_id, Category.comp_id] at h₁
  exact ⟨F, h₁⟩

/-- The nerve of the small copy of a small category in a larger universe. -/
private def liftLiftIso (I : Type w) [SmallCategory I] :
    (SSet.uliftFunctor.{t, w + 1}).obj ((SSet.uliftFunctor.{w + 1, w}).obj (nerve I)) ≅
      nerve (AsSmall.{max t (w + 1)} I) :=
  NatIso.ofComponents (fun n ↦ Equiv.toIso
    { toFun c := (AsSmall.up.mapComposableArrows n.unop.len).obj c.down.down
      invFun c := ⟨⟨(AsSmall.down.mapComposableArrows n.unop.len).obj c⟩⟩
      left_inv _ := rfl
      right_inv _ := rfl }) fun _ ↦ rfl

/-- The category of bifibrant objects has strict diagrams of small shape, after a universe lift. -/
private theorem hasStrictDiagrams_asSmall_bifibrant (hA : IsCombinatorialModelCategory.{w} A)
    (hS : IsSimplicialModelCategory.{w} A) (I : Type w) [SmallCategory I] :
    letI := asSmallWeakEquivalences.{t} (BifibrantObject A)
    HasStrictDiagrams (AsSmall.{max t (w + 1)} I) (AsSmall.{t} (BifibrantObject A)) := by
  let := asSmallWeakEquivalences.{t} (BifibrantObject A)
  have := BifibrantNerve.quasicategory hS
  have : ((SSet.uliftFunctor.{t, w + 1}).obj (SimplicialNerve (BifibrantObject A))).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  refine hasStrictDiagrams_of_isLocalizationAt
    (isLocalizationAt_asSmall.{t} (isLocalizationAt_bifibrantNerve hA hS)) fun p ↦ ?_
  let e := liftLiftIso.{t} I
  let U : (SSet.uliftFunctor.{t, w + 1}).FullyFaithful := fullyFaithfulSSetULift
  obtain ⟨F, hF⟩ := exists_strict_bifibrant hA hS (U.preimage (e.hom ≫ p))
  refine ⟨AsSmall.down ⋙ F ⋙ AsSmall.up, ?_⟩
  have h := (AreHomotopic.uliftFunctor_map.{w + 1, t} hF).comp_left e.inv
  rw [U.map_preimage, e.inv_hom_id_assoc] at h
  exact h

end Simplicial

section Chain

variable {I C : Type u} [Category.{z} I] [Category.{z} C] [CategoryWithWeakEquivalences C]
  [(weakEquivalences C).ContainsIdentities] [(weakEquivalences C).IsStableUnderComposition]
  {B : Type u} [Category.{z} B] [ModelCategory B]

/-- Strict diagrams can be transported along an equivalence with a full subcategory of a model
category, in both directions. -/
private theorem hasStrictDiagrams_iff_fullSubcategory (P : ObjectProperty B) (K : C ⥤ B) [K.Full]
    [K.Faithful] (hW : ∀ ⦃x y : C⦄ (f : x ⟶ y), WeakEquivalence (K.map f) ↔ WeakEquivalence f)
    (hP : ∀ x, P (K.obj x)) (hP' : ∀ b, P b → ∃ x, Nonempty (K.obj x ≅ b)) :
    HasStrictDiagrams I C ↔ HasStrictDiagrams I P.FullSubcategory := by
  have : (P.lift K hP).EssSurj := ⟨fun b ↦ (hP' b.1 b.2).imp fun _ ⟨e⟩ ↦ ⟨P.isoMk e⟩⟩
  have : (P.lift K hP).IsEquivalence := { }
  have hi {x y : P.FullSubcategory} (f : x ⟶ y) (hf : IsIso f) : WeakEquivalence f :=
    (weakEquivalence_iff_of_objectProperty B f).2 (inferInstanceAs (WeakEquivalence (P.ι.map f)))
  have hK ⦃x y : C⦄ (f : x ⟶ y) : WeakEquivalence ((P.lift K hP).map f) ↔ WeakEquivalence f :=
    (weakEquivalence_iff_of_objectProperty B _).trans (hW f)
  have hiC {x y : C} (f : x ⟶ y) (hf : IsIso f) : WeakEquivalence f := (hK f).1 (hi _ inferInstance)
  refine ⟨fun H ↦ H.of_absoluteCartesianEquivalences _ _
    (absoluteCartesianEquivalences_relativeNerveMap_of_isEquivalence
      (fun _ _ f hf ↦ (weakEquivalence_iff f).1 (hi f hf)) _ hK), fun H ↦ ?_⟩
  let E := (P.lift K hP).asEquivalence
  have : (weakEquivalences C).HasTwoOutOfThreeProperty := by
    have h : weakEquivalences C = (weakEquivalences B).inverseImage K :=
      MorphismProperty.ext _ _ fun _ _ f ↦ ((weakEquivalence_iff f).symm.trans (hW f).symm).trans
        (weakEquivalence_iff _)
    rw [h]
    infer_instance
  have : (weakEquivalences P.FullSubcategory).RespectsIso :=
    respectsIso_of_isStableUnderComposition fun _ _ f hf ↦ (weakEquivalence_iff f).1 (hi f hf)
  exact H.of_absoluteCartesianEquivalences _ _
    (absoluteCartesianEquivalences_relativeNerveMap_of_isEquivalence
      (fun _ _ f hf ↦ (weakEquivalence_iff f).1 (hiC f hf)) E.inverse fun x y f ↦ by
        rw [← hK, weakEquivalence_iff, weakEquivalence_iff]
        exact (weakEquivalences P.FullSubcategory).arrow_mk_iso_iff
          (Arrow.isoMk (E.counitIso.app x) (E.counitIso.app y) (E.counitIso.hom.naturality f).symm))

end Chain

/-- Let `A` be a combinatorial model category. Every diagram of small ordinary shape in the
localization of the category of cofibrant objects at the weak equivalences is homotopic to the image
of a strict diagram of cofibrant objects. The diagram may take values in a universe lift of the
localization. -/
theorem exists_strictDiagram {A : Type u} [Category.{v} A] [ModelCategory A]
    (hA : IsCombinatorialModelCategory.{w} A) {D : SSet.{max u v}} [D.Quasicategory]
    {L : nerve (CofibrantObject A) ⟶ D} (hL : IsLocalizationAt (fun _ _ e ↦ WeakEquivalence
      (ComposableArrows.hom (C := CofibrantObject A) (n := 1) e.edge)) L)
    {I : Type w} [SmallCategory I]
    (p : nerve (AsSmall.{max u v} I) ⟶ (SSet.uliftFunctor.{w, max u v}).obj D) :
    ∃ F : I ⥤ CofibrantObject A, AreHomotopic (nerveMap ((AsSmall.down : AsSmall.{max u v} I ⥤ I) ⋙
      F ⋙ AsSmall.up) ≫ (nerveAsSmallIso.{u, v, w} (CofibrantObject A)).inv ≫
        (SSet.uliftFunctor.{w, max u v}).map L) p := by
  have := hA.isLocallyPresentable
  obtain ⟨_, hW₁, hF₁, hM⟩ := exists_modelCategory_of_equivalence.{w}
    (ShrinkHoms.equivalence.{w} A).symm inferInstance hA
  let := kanQuillenModelCategory.{w}
  have := hM.isLocallyPresentable
  obtain ⟨J, _, G, _, hN, -, hS, -, q, hq⟩ :=
    CombinatorialModelPresentability.exists_duggerPresentation_of_combinatorial _ hM
  let := WeakExponentialLimit.Dugger.projectivePresheafEnrichedOrdinaryCategory Jᵒᵖ
  let N := Jᵒᵖ ⥤ SSet.{w}
  obtain ⟨_, hW₂, hF₂, hN'⟩ := exists_modelCategory_of_equivalence.{w}
    (AsSmall.equiv : N ≌ AsSmall.{max u v} _).symm inferInstance hN
  obtain ⟨_, hW₃, hF₃, hA'⟩ := exists_modelCategory_of_equivalence.{w}
    (AsSmall.equiv : A ≌ AsSmall.{w + 1} _).symm inferInstance hA
  obtain ⟨q₁, hq₁⟩ := exists_isQuillenAdjunction _ hW₁ hF₁
  obtain ⟨q₂, hq₂⟩ := exists_isQuillenAdjunction _ hW₂ hF₂
  let e : AsSmall.{w + 1} A ≌ A := AsSmall.equiv.symm
  obtain ⟨q₃, hq₃⟩ := exists_isQuillenAdjunction e.symm
    (ext _ _ fun _ _ f ↦ (iff_inverse_map e hW₃ f).symm)
    (ext _ _ fun _ _ f ↦ (iff_inverse_map e hF₃ f).symm)
  let := asSmallWeakEquivalences.{max u v} (BifibrantObject N)
  have : (weakEquivalences (AsSmall.{max u v} (BifibrantObject N))).ContainsIdentities :=
    inferInstanceAs ((weakEquivalences (BifibrantObject N)).inverseImage _).ContainsIdentities
  have : (weakEquivalences (AsSmall.{max u v} (BifibrantObject N))).IsStableUnderComposition :=
    inferInstanceAs ((weakEquivalences (BifibrantObject N)).inverseImage _).IsStableUnderComposition
  let := asSmallWeakEquivalences.{w + 1} (CofibrantObject A)
  have : (weakEquivalences (AsSmall.{w + 1} (CofibrantObject A))).ContainsIdentities :=
    inferInstanceAs ((weakEquivalences (CofibrantObject A)).inverseImage _).ContainsIdentities
  have : (weakEquivalences (AsSmall.{w + 1} (CofibrantObject A))).IsStableUnderComposition :=
    inferInstanceAs ((weakEquivalences (CofibrantObject A)).inverseImage _).IsStableUnderComposition
  have : (AsSmall.down : AsSmall.{max u v} (BifibrantObject N) ⥤ _).IsEquivalence :=
    (AsSmall.equiv : BifibrantObject N ≌ AsSmall.{max u v} _).isEquivalence_inverse
  have : (AsSmall.up : N ⥤ AsSmall.{max u v} N).IsEquivalence :=
    (AsSmall.equiv : N ≌ AsSmall.{max u v} N).isEquivalence_functor
  have : (AsSmall.down : AsSmall.{w + 1} (CofibrantObject A) ⥤ _).IsEquivalence :=
    (AsSmall.equiv : CofibrantObject A ≌ AsSmall.{w + 1} _).isEquivalence_inverse
  have : (AsSmall.up : A ⥤ AsSmall.{w + 1} A).IsEquivalence :=
    (AsSmall.equiv : A ≌ AsSmall.{w + 1} A).isEquivalence_functor
  -- The bifibrant objects of the small copy of the simplicial model category.
  have H₁ := (hasStrictDiagrams_iff_fullSubcategory (bifibrantObjects (AsSmall.{max u v} N))
    (AsSmall.down ⋙ BifibrantObject.ι ⋙ AsSmall.up)
    (fun x y f ↦ by
      rw [weakEquivalence_iff, hW₂]
      exact ((weakEquivalence_iff _).symm.trans (weakEquivalence_iff_of_objectProperty N
        (AsSmall.down.map f)).symm).trans
          ((weakEquivalence_iff _).trans (weakEquivalence_iff f).symm))
    (fun x ↦ ⟨(isCofibrant_isFibrant_iff hW₂ hF₂ _).1.2 (AsSmall.down.obj x).2.1,
      (isCofibrant_isFibrant_iff hW₂ hF₂ _).2.2 (AsSmall.down.obj x).2.2⟩)
    (fun b hb ↦ ⟨AsSmall.up.obj ⟨AsSmall.down.obj b,
      (isCofibrant_isFibrant_iff hW₂ hF₂ (AsSmall.down.obj b)).1.1 hb.1,
      (isCofibrant_isFibrant_iff hW₂ hF₂ (AsSmall.down.obj b)).2.1 hb.2⟩, ⟨Iso.refl _⟩⟩)).1
    (hasStrictDiagrams_asSmall_bifibrant.{max u v} hN hS I)
  -- The cofibrant objects of both model categories.
  have H₂ := H₁.of_absoluteCartesianEquivalences _ _
    (equivalentReplacementNerves_of_combinatorial _ hN').2.2.2.1
  have H₃ := H₂.of_absoluteCartesianEquivalences _ _
    (absoluteCartesianEquivalences_cofibrantMarkedNerveMap hN' hA' _
      (((q₂.comp q).comp q₁).weakEquivalenceCriterion_comp q₃
        ((q₂.comp q).weakEquivalenceCriterion_comp q₁
          (q₂.weakEquivalenceCriterion_comp q hq₂ hq) hq₁) hq₃))
  have H₄ := (hasStrictDiagrams_iff_fullSubcategory (cofibrantObjects (AsSmall.{w + 1} A))
    (AsSmall.down ⋙ CofibrantObject.ι ⋙ AsSmall.up)
    (fun x y f ↦ by
      rw [weakEquivalence_iff, hW₃]
      exact ((weakEquivalence_iff _).symm.trans (weakEquivalence_iff_of_objectProperty A
        (AsSmall.down.map f)).symm).trans
          ((weakEquivalence_iff _).trans (weakEquivalence_iff f).symm))
    (fun x ↦ (isCofibrant_isFibrant_iff hW₃ hF₃ _).1.2 (AsSmall.down.obj x).2)
    (fun b hb ↦ ⟨AsSmall.up.obj ⟨AsSmall.down.obj b,
      (isCofibrant_isFibrant_iff hW₃ hF₃ (AsSmall.down.obj b)).1.1 hb⟩, ⟨Iso.refl _⟩⟩)).2 H₃
  -- Pass to the larger universe and back.
  have : ((SSet.uliftFunctor.{w + 1, max u v}).obj D).Quasicategory :=
    (quasicategory_ulift_iff D).2 inferInstance
  have : ((SSet.uliftFunctor.{w, max u v}).obj D).Quasicategory :=
    (quasicategory_ulift_iff D).2 inferInstance
  let i : nerve (AsSmall.{max u v (w + 1)} I) ≅
      (SSet.uliftFunctor.{w + 1, max u v w}).obj (nerve (AsSmall.{max u v} I)) :=
    NatIso.ofComponents (fun n ↦ Equiv.toIso
      { toFun c := ⟨((AsSmall.down ⋙ AsSmall.up).mapComposableArrows n.unop.len).obj c⟩
        invFun c := ((AsSmall.down ⋙ AsSmall.up).mapComposableArrows n.unop.len).obj c.down
        left_inv _ := rfl
        right_inv _ := rfl }) fun _ ↦ rfl
  let j : (SSet.uliftFunctor.{w + 1, max u v w}).obj ((SSet.uliftFunctor.{w, max u v}).obj D) ≅
      (SSet.uliftFunctor.{w + 1, max u v}).obj D :=
    NatIso.ofComponents (fun n ↦ Equiv.toIso
      { toFun c := ⟨c.down.down⟩
        invFun c := ⟨⟨c.down⟩⟩
        left_inv _ := rfl
        right_inv _ := rfl }) fun _ ↦ rfl
  obtain ⟨F, hF⟩ := H₄ _ _ (isLocalizationAt_asSmall.{w + 1} hL)
    (i.hom ≫ (SSet.uliftFunctor.{w + 1, max u v w}).map p ≫ j.hom)
  refine ⟨AsSmall.up ⋙ F ⋙ AsSmall.down, areHomotopic_of_ulift.{max u v w, w + 1} ?_⟩
  have h := (hF.comp_right j.inv).comp_left i.inv
  simp only [Category.assoc, j.hom_inv_id, Category.comp_id, i.inv_hom_id_assoc] at h
  exact h

end HigherAlgebra.ModelCategory
