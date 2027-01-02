module

public import HigherAlgebra.ModelCategory.StrictDiagramLocalization.CurriedNerve
public import HigherToposTheory.Chapter4.StrictEnrichedDiagramRestriction
public import HigherToposTheory.Chapter4.DiscreteIndexEnrichedDiagrams
public import HigherToposTheory.Chapter1.DiscreteSpaces
public import HigherToposTheory.Chapter1.CombinatorialModelCategory
public import HigherToposTheory.Chapter1.DiagramModelStructures
public import HigherToposTheory.Chapter1.SimplicialModelCriterion
public import HigherToposTheory.Chapter2.OrdinaryCoherentBase
public import Mathlib.AlgebraicTopology.ModelCategory.Bifibrant
import HigherAlgebra.ModelCategory.SimplicialNerveLocalization
import HigherAlgebra.Localization.InvertingEdgeClasses
import HigherToposTheory.Chapter2.JoyalBergnerSmallGeneration
import HigherToposTheory.Chapter3.OrdinaryNerveAttachmentComparison
import HigherToposTheory.Chapter4.KanEvaluationClasses
import HigherToposTheory.Chapter4.StrictEnrichedSupportedChunkCover

/-!
# Strict diagrams in a simplicial model category

Let `A` be a combinatorial simplicial model category and `I` a small category. The simplicial
functors from the discrete simplicial category on `I` to `A` form a combinatorial simplicial model
category with the projective weak equivalences and fibrations. Its underlying category is equivalent
to the category of functors from `I` to `A`. We show that the evaluation of its bifibrant objects is
a diagram localization (`exists_isDiagramLocalization_bifibrant`).

The simplicial nerve of the bifibrant objects is the localization of their ordinary nerve, both for
the diagrams and for `A`. The restriction along the coherent realization of the nerve of `I` is an
equivalence from the simplicial nerve of the bifibrant diagrams to the diagrams in the simplicial
nerve of the bifibrant objects of `A`. We compute this restriction on chains of ordinary maps and
see that it is the curried evaluation.
-/

public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory HomotopicalAlgebra
open MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory HigherToposTheory.StrictSimplicialDiagrams
open HigherToposTheory.EnrichedFunctorCategory
open scoped Simplicial

universe u w

namespace HigherAlgebra.ModelCategory

noncomputable section

attribute [local instance] CategoryTheory.uliftCategory

variable {I : Type w} [SmallCategory I] {A : Type (w + 1)} [Category.{w} A] [SimplicialCategory A]

local notation "𝔻[" I "]" => discreteSimplicialCategory (Cat.of I)

variable (P : ObjectProperty (EnrichedFunctorCategory SSet.{w} 𝔻[I] A)) (Q : ObjectProperty A)
  (hPQ : ∀ (F : P.FullSubcategory) (i : 𝔻[I]), Q (F.obj.toEnrichedFunctor.obj i))

/-- Evaluation of the underlying ordinary diagrams of enriched diagrams. -/
private def enrichedEvaluation : ULift.{w + 1} I × P.FullSubcategory ⥤ Q.FullSubcategory :=
  Q.lift (ULift.downFunctor.prod (P.ι ⋙ DiscreteIndex.restrictDiagrams) ⋙ evaluationUncurried I A)
    fun x ↦ hPQ x.2 x.1.down

/-- A simplex of the hom of `A` that is given by an ordinary map. -/
private abbrev ordinarySimplex {X Y : A} (f : X ⟶ Y) (d : SimplexCategoryᵒᵖ) :
    (X ⟶[SSet.{w}] Y).obj d :=
  (eHomEquiv SSet.{w} f).app d PUnit.unit

/-- The composition of simplices given by ordinary maps is given by the composition. -/
private theorem compAt_ordinarySimplex {X Y Z : A} (f : X ⟶ Y) (g : Y ⟶ Z)
    (d : SimplexCategoryᵒᵖ) :
    compAt (ordinarySimplex f d) (ordinarySimplex g d) = ordinarySimplex (f ≫ g) d := by
  rw [ordinarySimplex, ordinarySimplex, ordinarySimplex, eHomEquiv_comp]
  rfl

/-- An enriched diagram sends a map of `I` to the value of the underlying ordinary diagram. -/
private theorem map_ordinarySimplex (G : EnrichedFunctor SSet.{w} 𝔻[I] A) {x y : I} (f : x ⟶ y)
    (d : SimplexCategoryᵒᵖ) :
    (G.map x y).app d f = ordinarySimplex ((DiscreteIndex.forget G).map f) d :=
  congr($(((eHomEquiv SSet.{w}).apply_symm_apply
    (DiscreteIndex.point (I := I) f ≫ G.map x y)).symm).app d PUnit.unit)

/-- The evaluation of a chain of enriched diagrams on a chain of `I` is the chain of values. -/
private theorem evaluate_ordinaryChainSimplex {n : ℕ} (c : ComposableArrows (ULift.{w + 1} I) n)
    (s : ComposableArrows P.FullSubcategory n) :
    evaluate 𝔻[I] P Q hPQ (ordinaryChainSimplex s)
        (discreteNerveChain (c ⋙ ULift.downFunctor)) =
      ordinaryChainSimplex (c.prod' s ⋙ enrichedEvaluation P Q hPQ) := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) fun i j ↦ ?_
  refine (Category.comp_id _).trans ?_
  refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun t ↦ ?_
  let i' : SimplicialThickening (ULift.{w} (Fin (n + 1))) := i
  let j' : SimplicialThickening (ULift.{w} (Fin (n + 1))) := j
  have h : i'.as.down ≤ j'.as.down := pathDownLE (i := i') (j := j') (t.obj 0)
  let φ := s.map (homOfLE h)
  let f := ULift.downFunctor.map (c.map (homOfLE h))
  refine (evaluate_map_app 𝔻[I] P Q hPQ _ _ i j d t).trans ?_
  have h₁ : (diagramEnrichedHomProjection (s.obj i'.as.down).obj.toEnrichedFunctor
      (s.obj j'.as.down).obj.toEnrichedFunctor (c.obj i'.as.down).down).app d
        (((ordinaryChainSimplex s).map i j).app d t) =
      ordinarySimplex ((DiscreteIndex.restrictDiagrams.map φ.hom).app (c.obj i'.as.down).down) d :=
    (congrArg _ (congr($(ordinaryChainSimplex_map s i' j' h).app d t))).trans
      (congr($(diagram_eHomEquiv_π (V := SSet.{w}) φ.hom (c.obj i'.as.down).down).app d PUnit.unit))
  have h₂ := map_ordinarySimplex (s.obj j'.as.down).obj.toEnrichedFunctor f d
  refine (congrArg₂ compAt h₁ h₂).trans ((compAt_ordinarySimplex _ _ d).trans ?_)
  refine Eq.trans ?_ (congr($(ordinaryChainSimplex_map
    (c.prod' s ⋙ enrichedEvaluation P Q hPQ) i' j' h).app d t)).symm
  exact congrArg (ordinarySimplex · d)
    ((DiscreteIndex.restrictDiagrams.map φ.hom).naturality f).symm

/-- The nerve of the lift of a category in a larger universe. -/
private def nerveULiftIso (I : Type w) [SmallCategory I] :
    nerve (ULift.{w + 1} I) ≅ (SSet.uliftFunctor.{w + 1, w}).obj (nerve I) :=
  NatIso.ofComponents (fun n ↦ Equiv.toIso
    { toFun c := ⟨(ULift.downFunctor.mapComposableArrows n.unop.len).obj c⟩
      invFun c := (ULift.upFunctor.mapComposableArrows n.unop.len).obj c.down
      left_inv _ := rfl
      right_inv _ := rfl }) fun _ ↦ rfl

/-- Uncurrying a composite with a restriction along a map of the exponents. -/
private theorem uncurry_comp_pre {K K' X X' D : SSet.{u}} (f : X' ⟶ X) (i : K' ⟶ K)
    {r : X ⟶ (ihom K).obj D} {g : K ⊗ X ⟶ D} (h : uncurry r = g) :
    uncurry (f ≫ r ≫ (pre i).app D) = K' ◁ f ≫ i ▷ X ≫ g := by
  rw [uncurry_natural_left, uncurry_pre_app, h]

/-- On the nerve of the underlying category, the restriction of enriched diagrams is given by the
evaluation. -/
private theorem ordinaryToSimplicialNerve_comp_restriction :
    ordinaryToSimplicialNerve P.FullSubcategory ≫
        StrictSimplicialDiagrams.restriction 𝔻[I] P Q hPQ
          (coherentRealizationOrdinaryAugmentation I) ≫ (pre (nerveULiftIso I).hom).app _ =
      curriedNerve (enrichedEvaluation P Q hPQ) (ordinaryToSimplicialNerve Q.FullSubcategory) := by
  apply uncurry_injective
  refine (uncurry_comp_pre _ _ (uncurry_restriction 𝔻[I] P Q hPQ _)).trans ?_
  refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  refine Eq.trans ?_ ((evaluate_ordinaryChainSimplex P Q hPQ x.1 x.2).trans
    ((ordinaryToSimplicialNerve_app n _).symm.trans (uncurry_curriedNerve_app _ _ n x).symm))
  have h : coherentRealizationAdjunction.homEquiv _ _ (coherentRealizationOrdinaryAugmentation I) =
      nerveToDiscreteSimplicialNerve I := Equiv.apply_symm_apply _ _
  rw [h]
  exact congrArg (evaluate 𝔻[I] P Q hPQ · _) (ordinaryToSimplicialNerve_app n x.2)

/-- Full subcategories with the same objects have isomorphic simplicial nerves. -/
private theorem isIso_fullInclusionNerve {B : Type (w + 1)} [Category.{w} B]
    [SimplicialCategory B] {P₁ P₂ : ObjectProperty B} (h : P₁ ≤ P₂) (h' : P₂ ≤ P₁) :
    IsIso (fullInclusionNerve h) :=
  have h (P₁ P₂ : ObjectProperty B) (h₁ : P₁ ≤ P₂) (h₂ : P₂ ≤ P₁) :
      fullInclusionNerve h₁ ≫ fullInclusionNerve h₂ = 𝟙 _ :=
    SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
      EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦
        (Category.comp_id _).trans ((Category.comp_id _).trans (Category.comp_id _))
  ⟨fullInclusionNerve h', h _ _ _ _, h _ _ _ _⟩

attribute [local instance] kanQuillenModelCategory

variable [ModelCategory A]

omit [ModelCategory A] in
/-- Restriction to the underlying ordinary diagrams is an equivalence. -/
private theorem isEquivalence_restrictDiagrams (I : Type w) [SmallCategory I] :
    (DiscreteIndex.restrictDiagrams (I := I) (A := A)).IsEquivalence := by
  let h := DiscreteIndex.restrictDiagramsFullyFaithful (I := I) (A := A)
  have : (DiscreteIndex.restrictDiagrams (I := I) (A := A)).EssSurj :=
    ⟨fun F ↦ ⟨EnrichedFunctorCategory.of (DiscreteIndex.enrich F),
      ⟨eqToIso (DiscreteIndex.forget_enrich F)⟩⟩⟩
  exact { faithful := h.faithful, full := h.full }

/-- The restriction of bifibrant enriched diagrams is an equivalence, for the bifibrant objects of
the two model categories. -/
private theorem categoricalEquivalences_restriction
    [ModelCategory (EnrichedFunctorCategory SSet.{w} 𝔻[I] A)]
    (hPQ : ∀ (F : BifibrantObject (EnrichedFunctorCategory SSet.{w} 𝔻[I] A)) (i : 𝔻[I]),
      HomotopicalAlgebra.bifibrantObjects A (F.obj.toEnrichedFunctor.obj i))
    (hPQ' : ∀ (F : (bifibrantDiagrams 𝔻[I] (⊤ : ObjectProperty A)).FullSubcategory) (i : 𝔻[I]),
      StrictSimplicialDiagrams.bifibrantObjects (⊤ : ObjectProperty A)
        (F.obj.toEnrichedFunctor.obj i))
    (u : coherentRealization.obj (nerve I) ⟶ 𝔻[I])
    (h : SSet.categoricalEquivalences
      (StrictSimplicialDiagrams.restriction 𝔻[I] _ _ hPQ' u)) :
    SSet.categoricalEquivalences (StrictSimplicialDiagrams.restriction 𝔻[I] _ _ hPQ u) := by
  have hP : bifibrantDiagrams 𝔻[I] (⊤ : ObjectProperty A) ≤
      HomotopicalAlgebra.bifibrantObjects _ := fun _ h ↦ h.2
  have hQ : StrictSimplicialDiagrams.bifibrantObjects (⊤ : ObjectProperty A) ≤
      HomotopicalAlgebra.bifibrantObjects A := fun _ h ↦ h.2
  have := isIso_fullInclusionNerve hP fun _ h ↦ ⟨fun _ ↦ trivial, h⟩
  have := isIso_fullInclusionNerve hQ fun _ h ↦ ⟨trivial, h⟩
  have hr := restriction_fullInclusion 𝔻[I] _ _ hPQ' hP hQ hPQ u
  refine SSet.categoricalEquivalences.of_precomp _ _
    (SSet.categoricalEquivalences.of_isIso (fullInclusionNerve hP)) ?_
  have := (ihom ((SSet.uliftFunctor.{w + 1, w}).obj (nerve I))).map_isIso (fullInclusionNerve hQ)
  exact (congrArg (fun f ↦ SSet.categoricalEquivalences f) hr).mpr
    (SSet.categoricalEquivalences.comp_mem _ _ h (SSet.categoricalEquivalences.of_isIso
    ((ihom ((SSet.uliftFunctor.{w + 1, w}).obj (nerve I))).map (fullInclusionNerve hQ))))

/-- Let `A` be a combinatorial simplicial model category. The diagrams of shape `I` in `A` are
equivalent to the underlying category of a combinatorial simplicial model category with the
projective weak equivalences and fibrations, and the evaluation of bifibrant diagrams is a diagram
localization. -/
theorem exists_isDiagramLocalization_bifibrant (hA : IsCombinatorialModelCategory.{w} A)
    (hS : IsSimplicialModelCategory.{w} A) (I : Type w) [SmallCategory I] :
    ∃ (E : Type (w + 1)) (_ : Category.{w} E) (_ : ModelCategory E) (e : E ≌ (I ⥤ A)),
      IsCombinatorialModelCategory.{w} E ∧
      weakEquivalences E = (diagramWeakEquivalences I A).inverseImage e.functor ∧
      fibrations E = (projectiveFibrations I A).inverseImage e.functor ∧
      ∃ h : ∀ x : ULift.{w + 1} I × BifibrantObject E, bifibrantObjects A
          ((ULift.downFunctor.prod (BifibrantObject.ι ⋙ e.functor) ⋙
            evaluationUncurried I A).obj x),
        IsDiagramLocalization ((bifibrantObjects A).lift
          (ULift.downFunctor.prod (BifibrantObject.ι ⋙ e.functor) ⋙
            evaluationUncurried I A) h) := by
  have := kanQuillen_isMonoidalModelCategory.{w}
  have hE := isEnrichedModelCategory_iff_isSimplicialModelCategory.2 hS
  have := hA.isLocallyPresentable
  obtain ⟨⟨R⟩, T, hT⟩ := isEnrichedModelCategory_iff_exists.1 hE
  obtain ⟨I₀, J₀, _, _, -, -, hI₀, hJ₀⟩ := hA.exists_generators
  obtain ⟨N, _, hNC, hNW, _⟩ := JoyalBergner.exists_bergnerModelCategory_quillenEquivalence.{w}
  let := N
  let M := projectiveModel 𝔻[I] T R hT I₀ J₀ hI₀ hJ₀
  let := M.model
  let E := EnrichedFunctorCategory SSet.{w} 𝔻[I] A
  have hM : EnrichedModel.IsProjectiveModel SSet.{w} 𝔻[I] A := by
    refine ⟨?_, M.weakEquivalences_eq, M.fibrations_eq⟩
    rw [← trivialFibrations_llp]
    change (fibrations _ ⊓ weakEquivalences _).llp = _
    rw [M.fibrations_eq, M.weakEquivalences_eq]
    rfl
  obtain ⟨hEc, hEe⟩ := EnrichedModel.diagram_isCombinatorial_kan 𝔻[I] hA hE hM
  have hEs := isEnrichedModelCategory_iff_isSimplicialModelCategory.1 hEe
  have := isEquivalence_restrictDiagrams (A := A) I
  have hPQ (F : BifibrantObject E) (i : 𝔻[I]) :
      bifibrantObjects A (F.obj.toEnrichedFunctor.obj i) :=
    EnrichedModel.bifibrant_values_kan 𝔻[I] hE hA hM F.obj F.property.1 F.property.2 i
  refine ⟨E, inferInstance, inferInstance, DiscreteIndex.restrictDiagrams.asEquivalence, hEc,
    M.weakEquivalences_eq, M.fibrations_eq, fun x ↦ hPQ x.2 x.1.down, ?_⟩
  have := BifibrantNerve.quasicategory hS
  have := BifibrantNerve.quasicategory hEs
  have (K : SSet.{w + 1}) :
      ((ihom K).obj (SimplicialNerve (BifibrantObject A))).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  refine isDiagramLocalization_of_isLocalizationAt (isLocalizationAt_bifibrantNerve hA hS) ?_
  change IsLocalizationAt _ (curriedNerve (enrichedEvaluation _ _ hPQ) _)
  rw [← ordinaryToSimplicialNerve_comp_restriction]
  refine Localization.isLocalizationAt_comp_of_categoricalEquivalences
    (isLocalizationAt_bifibrantNerve hEc hEs) ?_
  have h := projectiveBifibrantRestriction_isCategoricalEquivalence_of_ambient 𝔻[I] T R hT M I₀ J₀
    hI₀ hJ₀ hNC hNW (coherentRealizationOrdinaryAugmentation I)
    (coherentRealizationOrdinaryAugmentation_weakEquivalence (Cat.of I))
  exact SSet.categoricalEquivalences.comp_mem _ _ (categoricalEquivalences_restriction hPQ
    (fun F i ↦ ⟨trivial, M.bifibrant_evaluation _ T R F.obj F.property.2.1 F.property.2.2 i⟩) _
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1 h))
    ((SSet.categoricalEquivalences_iff_pre (nerveULiftIso I).hom).1
      (SSet.categoricalEquivalences.of_isIso _) (SimplicialNerve (BifibrantObject A)))

end

end HigherAlgebra.ModelCategory
