module

public import HigherAlgebra.Limits.HomotopyCategoryCoproducts
public import HigherToposTheory.Chapter5.IndOrdinaryCategories
public import HigherToposTheory.Chapter5.ProductPreservingPresheaves
public import HigherToposTheory.Chapter5.ProjectiveGenerators
-- For the private items `indexIso`, `diagramOf`, `eval_vertex`, `evaluationIso`, `presheafπ₀`,
-- and `homotopyCategoryIndObjectsNerveEquivalenceInclusionIso`.
import all HigherToposTheory.Chapter5.IndOrdinaryCategories
-- For the private items `ProductPreservingLocalization.isConstant_nerve_discrete` and
-- `ProductPreservingLocalization.IsConstant.hom_ext`.
import all HigherToposTheory.Chapter5.ProductPreservingLocalization
-- For the private lemma `reflector_finiteCoproduct`.
import all HigherToposTheory.Chapter5.SiftedPresheafGeneration
-- For the private items `presheaves.valueIso`, `presheaves.valueIso_naturality`,
-- `presheaves.eval_eq`, and `presheaves.restrictionEdge`.
import all HigherToposTheory.Chapter6.YonedaPointClasses
import HigherAlgebra.Limits.NerveColimits
import HigherAlgebra.Nerve.HomotopyCategoryFunctors
import HigherToposTheory.Chapter4.OrdinaryNerveUniverse
import HigherToposTheory.Chapter5.IndObjectCharacterizations
import HigherToposTheory.Chapter5.OrdinaryNerveAdjunction
import HigherToposTheory.Chapter6.OrdinaryNerveFunctors
import HigherToposTheory.Chapter7.NerveGroupObjects
import LeanFormalizations.Quasicategories.FilteredUniverse

/-!
# Ind-objects inside product-preserving presheaves

Let `I` be a small category. The full subcategory `indObjects (nerve I) ℵ₀` of the presheaves on
`nerve I` lies inside `productPreservingPresheaves (nerve I)` and is categorically equivalent to
`nerve (Ind I)`. We construct the resulting fully faithful simplicial map
`nerveIndToProductPreserving I : nerve (Ind I) ⟶ productPreservingPresheaves (nerve I)`, show
that its precomposition with `Ind.yoneda` is homotopic to `productPreservingYoneda (nerve I)`, and
show that when `I` has finite coproducts it preserves small coproducts of representables.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite SSet HigherToposTheory
open HigherAlgebra.Limits
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.DGCategory.ConnectivePresheaves

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The simplicial map from `ulift(nerve I)` to `nerve J` induced by a functor `F : I ⥤ J` from a
small category `I` to a locally `u`-small category `J` in `Type (u + 1)`. -/
@[expose] def uliftNerveMap {I : Type u} [SmallCategory I] {J : Type (u + 1)} [Category.{u} J]
    (F : I ⥤ J) : (SSet.uliftFunctor.{u + 1, u}).obj (nerve I) ⟶ nerve J where
  app _ := TypeCat.ofHom fun s ↦ s.down ⋙ F
  naturality _ _ _ := rfl

@[simp]
theorem uliftNerveMap_comp {I : Type u} [SmallCategory I] {J K : Type (u + 1)} [Category.{u} J]
    [Category.{u} K] (F : I ⥤ J) (G : J ⥤ K) :
    uliftNerveMap (F ⋙ G) = uliftNerveMap F ≫ CategoryTheory.nerveMap G := rfl

/-- The nerve of a small category with finite coproducts admits finite coproducts. -/
theorem admitsFiniteCoproducts_nerve (I : Type u) [SmallCategory I] [HasFiniteCoproducts I] :
    AdmitsKappaSmallCoproducts (nerve I) Cardinal.aleph0.{u} := by
  intro A hA X
  have : Finite A := (hasCardinalLT_aleph0_iff A).1 hA
  have hcol : HasColimitsOfShape (nerve (Discrete A)) (nerve I) :=
    (hasColimitsOfShape_nerve_iff (J := Discrete A) I).2 inferInstance
  obtain ⟨c, hc, hcol'⟩ := hcol (discreteDiagram X)
  refine ⟨(simplicialUndercategoryVertexEquiv (discreteDiagram X)).symm ⟨c, hc⟩, ?_⟩
  change IsInfinityColimit (discreteDiagram X) _
  rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
  exact hcol'

/-- Ind-objects of a small quasicategory preserve finite products. -/
theorem indObjects_le_productPreservingPresheaves (C : SSet.{u}) [C.Quasicategory] :
    indObjects C Cardinal.aleph0.{u + 1} ≤ productPreservingPresheaves C := by
  intro n s hs
  rw [mem_fullSubcategory_obj] at hs ⊢
  intro v
  have hX : IsIndObject C Cardinal.aleph0.{u + 1}
      (SSet.HomotopyCategory.objEquiv (mk ((printedPresheaves C).map v.op s))) := hs v
  obtain ⟨K, _, p, c, hK, hp, hc, hF⟩ :=
    (isIndObject_iff_exists_filteredYonedaColimit_small Cardinal.isRegular_aleph0 _).1 hX
  have hK' : IsKappaFiltered K Cardinal.aleph0.{u} := by
    have h := (isKappaFiltered_lift_iff.{u + 1, u, u + 1} K Cardinal.aleph0.{u}).1
    rw [Cardinal.lift_aleph0] at h
    exact h hK
  have hs' := hK'.isSifted
  have hapex : productPreservingPresheafObjects C (mk (colimitConeApex c)) :=
    productPreservingPresheafObjects_colimitConeApex hs'.1 hs'.2 hc fun k ↦ by
      rw [hp]
      exact productPreservingPresheafObjects_printedYoneda _
  have hXeq : mk (colimitConeApex c) = mk ((printedPresheaves C).map v.op s) := by
    change mk (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c)) = _
    rw [hF]
    exact SSet.HomotopyCategory.objEquiv.symm_apply_apply _
  rwa [hXeq] at hapex

/-- The inclusion of `indObjects C ℵ₀` into `productPreservingPresheaves C`. -/
private def indObjectsToProductPreserving (C : SSet.{u}) [C.Quasicategory] :
    (indObjects C Cardinal.aleph0.{u + 1} : SSet.{u + 1}) ⟶
      (productPreservingPresheaves C : SSet.{u + 1}) :=
  Subcomplex.homOfLE (indObjects_le_productPreservingPresheaves C)

private theorem indObjectsToProductPreserving_ι (C : SSet.{u}) [C.Quasicategory] :
    indObjectsToProductPreserving C ≫ (productPreservingPresheaves C).ι =
      (indObjects C Cardinal.aleph0.{u + 1}).ι :=
  Subcomplex.homOfLE_ι (indObjects_le_productPreservingPresheaves C)

/-- The inclusion of `indObjects C ℵ₀` into `productPreservingPresheaves C` is fully
faithful. -/
private theorem isFullyFaithful_indObjectsToProductPreserving (C : SSet.{u}) [C.Quasicategory] :
    SimplicialMap.IsFullyFaithful (indObjectsToProductPreserving C) := by
  let : (printedPresheaves C).Quasicategory := quasicategory_ihom _ _
  let : (productPreservingPresheaves C : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let : (indObjects C Cardinal.aleph0.{u + 1} : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  refine SimplicialMap.IsFullyFaithful.of_comp
    (g := (productPreservingPresheaves C).ι) ?_ (isFullyFaithful_fullSubcategory_ι _)
  rw [indObjectsToProductPreserving_ι]
  exact isFullyFaithful_fullSubcategory_ι _

section Comparison

variable (I : Type u) [SmallCategory I]

/-- The Yoneda embedding of `I` lifted into `indObjects (nerve I) ℵ₀`. -/
private def indObjectsNerveYonedaMap :
    (SSet.uliftFunctor.{u + 1, u}).obj (nerve I) ⟶
      (indObjects (nerve I) Cardinal.aleph0.{u + 1} : SSet.{u + 1}) :=
  Subcomplex.lift (printedYonedaEmbedding (nerve I))
    (range_le_fullSubcategory_of_vertices _ _ fun c ↦ by
      have hc : c = ULift.up (nerveVertex (c.down.obj 0)) :=
        ULift.ext (ComposableArrows.ext₀ rfl)
      change IsIndObject (nerve I) Cardinal.aleph0.{u + 1}
        ((printedYonedaEmbedding (nerve I)).app (op ⦋0⦌) c)
      rw [hc]
      exact isIndObject_printedYonedaVertex_nerve (c.down.obj 0))

private theorem indObjectsNerveYonedaMap_ι :
    indObjectsNerveYonedaMap I ≫ (indObjects (nerve I) Cardinal.aleph0.{u + 1}).ι =
      printedYonedaEmbedding (nerve I) :=
  Subcomplex.lift_ι _ _

private theorem indObjectsNerveYonedaMap_comp_toProductPreserving :
    indObjectsNerveYonedaMap I ≫ indObjectsToProductPreserving (nerve I) =
      productPreservingYoneda (nerve I) := by
  apply (cancel_mono (productPreservingPresheaves (nerve I)).ι).1
  rw [Category.assoc, indObjectsToProductPreserving_ι, indObjectsNerveYonedaMap_ι,
    productPreservingYoneda_ι]

/-- The explicit categorical equivalence from `indObjects (nerve I) ℵ₀` to `nerve (Ind I)`. -/
private def indObjectsToNerveInd :
    (indObjects (nerve I) Cardinal.aleph0.{u + 1} : SSet.{u + 1}) ⟶ nerve (Ind I) :=
  nerveAdjunction.unit.app (indObjects (nerve I) Cardinal.aleph0.{u + 1} : SSet.{u + 1}) ≫
    CategoryTheory.nerveMap ((homotopyCategoryIndObjectsNerveEquivalence I).functor ⋙
      (AsSmall.up : Ind I ⥤ AsSmall.{0} (Ind I))) ≫
    (HigherAlgebra.Limits.nerveAsSmallIso (Ind I)).inv

private theorem isCategoricalEquivalence_indObjectsToNerveInd :
    SimplicialMap.IsCategoricalEquivalence (indObjectsToNerveInd I) := by
  let E : _ ≌ AsSmall.{0} (Ind I) :=
    (homotopyCategoryIndObjectsNerveEquivalence I).trans AsSmall.equiv
  exact (isCategoricalEquivalence_nerveUnit_indObjects_nerve I).comp
    ((SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (HigherToposTheory.categoricalEquivalences_nerveMap E.functor)).comp (.of_isIso _))

/-- The functor from `I` to the homotopy category of `printedPresheaves (nerve I)` induced by
`printedYonedaEmbedding (nerve I)`. -/
private def yHo : I ⥤ (printedPresheaves (nerve I)).HomotopyCategory :=
  (AsSmall.up : I ⥤ AsSmall.{u + 1} I) ⋙ toNerveHomotopyCategory (AsSmall.{u + 1} I) ⋙
    mapHomotopyCategory
      ((HigherToposTheory.nerveAsSmallIso.{u, u, u + 1} I).inv ≫
        printedYonedaEmbedding (nerve I))

private theorem yHo_obj_eq (i : I) :
    (yHo I).obj i = mk (printedYonedaVertex (nerveVertex i)) := rfl

private theorem yHo_map_eq {d c : I} (g : d ⟶ c) :
    (yHo I).map g = homMk (SiteSheaves.yonedaEdge (nerve.edgeMk g)) := by
  change (mapHomotopyCategory
    ((HigherToposTheory.nerveAsSmallIso.{u, u, u + 1} I).inv ≫
      printedYonedaEmbedding (nerve I))).map
    (homMk (nerve.edgeMk (AsSmall.up.map g))) = _
  rw [SSet.mapHomotopyCategory_map_homMk]
  congr 1
  apply SSet.Edge.ext
  change (printedYonedaEmbedding (nerve I)).app (op ⦋1⦌)
    (ULift.up (ComposableArrows.mk₁ (AsSmall.up.map g) ⋙ AsSmall.down)) =
    (printedYonedaEmbedding (nerve I)).app (op ⦋1⦌) (ULift.up (ComposableArrows.mk₁ g))
  congr 2
  exact ComposableArrows.ext₁ rfl rfl (by simp)

/-- Isomorphism between `π₀ (kanValue F (nerveVertex i))` and
`((presheafπ₀ I).obj (mk F)).obj (op i)`. -/
private def kanValueToPresheafπ₀ (F : (printedPresheaves (nerve I)) _⦋0⦌) (i : I) :
    π₀ (presheaves.kanValue F (nerveVertex i)).obj ≅
      ((presheafπ₀ I).obj (mk F)).obj (op i) :=
  (presheaves.valueIso F (nerveVertex i)).symm ≪≫ (evaluationIso (I := I) i).app (mk F)

private theorem kanValueToPresheafπ₀_naturality_presheaf
    {F' F : (printedPresheaves (nerve I)) _⦋0⦌}
    (p : (printedPresheaves (nerve I)).Edge F' F) (i : I)
    (s : π₀ (presheaves.kanValue F' (nerveVertex i)).obj) :
    ((presheafπ₀ I).map (homMk p)).app (op i) ((kanValueToPresheafπ₀ I F' i).hom s) =
      (kanValueToPresheafπ₀ I F i).hom
        (mapπ₀ (presheaves.kanValueMap p (nerveVertex i)).hom s) := by
  have h1 : ((presheafπ₀ I).map (homMk p)).app (op i)
      (((evaluationIso (I := I) i).app (mk F')).hom
      ((presheaves.valueIso F' (nerveVertex i)).inv s)) =
      ((evaluationIso (I := I) i).app (mk F)).hom
        ((presheaves.valueFunctor (nerveVertex i)).map (homMk p)
          ((presheaves.valueIso F' (nerveVertex i)).inv s)) :=
    (ConcreteCategory.congr_hom ((evaluationIso (I := I) i).hom.naturality (homMk p)) _).symm
  have h2 := presheaves.valueIso_naturality p (nerveVertex i)
    ((presheaves.valueIso F' (nerveVertex i)).inv s)
  have hinv : (presheaves.valueIso F' (nerveVertex i)).hom
      ((presheaves.valueIso F' (nerveVertex i)).inv s) = s :=
    ConcreteCategory.congr_hom (presheaves.valueIso F' (nerveVertex i)).inv_hom_id s
  rw [hinv] at h2
  have h3 : (presheaves.valueFunctor (nerveVertex i)).map (homMk p)
      ((presheaves.valueIso F' (nerveVertex i)).inv s) =
      (presheaves.valueIso F (nerveVertex i)).inv
        (mapπ₀ (presheaves.kanValueMap p (nerveVertex i)).hom s) := by
    apply (presheaves.valueIso F (nerveVertex i)).toEquiv.injective
    exact h2.trans
      (ConcreteCategory.congr_hom (presheaves.valueIso F (nerveVertex i)).inv_hom_id _).symm
  exact h1.trans (congrArg ((evaluationIso (I := I) i).app (mk F)).hom h3)

private theorem indexIso_inv_mk₁ {d c : I} (g : d ⟶ c) :
    (indexIso I).inv.app (op ⦋1⦌) (ComposableArrows.mk₁ (AsSmall.up.map g.op)) =
      ULift.up (opEdge (nerve.edgeMk g)).edge := by
  apply ULift.ext
  refine ComposableArrows.ext₁ rfl rfl ?_
  change (ComposableArrows.mk₁ g.op).hom.unop =
    eqToHom rfl ≫ (ComposableArrows.mk₁ g).hom ≫ eqToHom rfl
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

private theorem kanValueToPresheafπ₀_naturality_obj (F : (printedPresheaves (nerve I)) _⦋0⦌)
    {d c : I} (g : d ⟶ c) (s : π₀ (presheaves.kanValue F (nerveVertex c)).obj) :
    ((presheafπ₀ I).obj (mk F)).map g.op ((kanValueToPresheafπ₀ I F c).hom s) =
      (kanValueToPresheafπ₀ I F d).hom
        (mapπ₀ (presheaves.kanRestriction F (nerve.edgeMk g)).hom s) := by
  have h_id (x : I) : (kanValueToPresheafπ₀ I F x).hom = 𝟙 _ := by
    have h1 : (presheaves.valueIso F (nerveVertex x)).inv =
        spacesπ₀.map (eqToHom (congrArg mk (presheaves.eval_eq F (nerveVertex x))).symm) := rfl
    have h2 : ((evaluationIso (I := I) x).app (mk F)).hom =
        spacesπ₀.map (eqToHom (congrArg mk (eval_vertex F
          (printedYonedaEvaluationVertex (A := nerve I) (nerveVertex x))))) := rfl
    change (presheaves.valueIso F (nerveVertex x)).inv ≫
        ((evaluationIso (I := I) x).app (mk F)).hom = _
    rw [h1, h2, ← Functor.map_comp, eqToHom_trans, eqToHom_refl]
    exact spacesπ₀.map_id _
  have hr : ((presheafπ₀ I).obj (mk F)).map g.op =
      spacesπ₀.map (homMk (presheaves.restrictionEdge F (nerve.edgeMk g))) := by
    change spacesπ₀.map ((mapHomotopyCategory (diagramOf F)).map
      ((mapHomotopyCategory (indexIso I).inv).map
        (homMk (nerve.edgeMk (AsSmall.up.map g.op))))) = _
    rw [SSet.mapHomotopyCategory_map_homMk, SSet.mapHomotopyCategory_map_homMk]
    congr 2
    apply SSet.Edge.ext
    exact congrArg ((diagramOf F).app (op ⦋1⦌)) (indexIso_inv_mk₁ I g)
  rw [h_id c, h_id d, hr]
  exact spacesπ₀_map_homMk (presheaves.restrictionEdge F (nerve.edgeMk g)) s

/-- Component bijection `(j ⟶ i) ≃ ((yHo I ⋙ presheafπ₀ I).obj i).obj (op j)`. -/
private def presheafπ₀PrintedYonedaEquiv (i : I) (j : Iᵒᵖ) :
    ((yoneda.obj i).obj j) ≃ (((yHo I ⋙ presheafπ₀ I).obj i).obj j) := by
  let : (printedPresheaves (nerve I)).Quasicategory := quasicategory_ihom _ _
  have hff : (yHo I).FullyFaithful := by
    have h1 : SimplicialMap.IsFullyFaithful
        ((HigherToposTheory.nerveAsSmallIso.{u, u, u + 1} I).inv ≫
          printedYonedaEmbedding (nerve I)) :=
      SimplicialMap.IsFullyFaithful.comp
        ((SimplicialMap.isGeometricEquivalence_iff _).1
          (SimplicialMap.IsCategoricalEquivalence.of_isIso _)).1
        (printedYonedaEmbedding_isFullyFaithful (nerve I))
    exact AsSmall.equiv.fullyFaithfulFunctor.comp
      ((Functor.FullyFaithful.ofFullyFaithful (toNerveHomotopyCategory (AsSmall.{u + 1} I))).comp
        h1.ordinary.some)
  exact (hff.homEquiv (X := j.unop) (Y := i)).trans
    ((presheaves.yonedaClassEquiv (nerveVertex j.unop) (printedYonedaVertex (nerveVertex i))).trans
      (kanValueToPresheafπ₀ I (printedYonedaVertex (nerveVertex i)) j.unop).toEquiv)

private theorem presheafπ₀PrintedYonedaEquiv_apply (i : I) (j : Iᵒᵖ) (g : j.unop ⟶ i) :
    presheafπ₀PrintedYonedaEquiv I i j g =
      (kanValueToPresheafπ₀ I (printedYonedaVertex (nerveVertex i)) j.unop).hom
        (presheaves.yonedaClass ((yHo I).map g)) := rfl

/-- `presheafπ₀` carries the printed Yoneda embedding on `nerve I` naturally to `yoneda`. -/
private def presheafπ₀PrintedYonedaIso : yoneda ≅ yHo I ⋙ presheafπ₀ I := by
  refine NatIso.ofComponents (fun i ↦ NatIso.ofComponents (fun j ↦
      Equiv.toIso (presheafπ₀PrintedYonedaEquiv I i j)) fun {j k} f ↦ ?_) fun {i i'} f ↦ ?_
  · cases j with | op j =>
    cases k with | op k =>
    ext g
    change presheafπ₀PrintedYonedaEquiv I i (op k) (f.unop ≫ g) =
      ((presheafπ₀ I).obj (mk (printedYonedaVertex (nerveVertex i)))).map f.unop.op
        (presheafπ₀PrintedYonedaEquiv I i (op j) g)
    rw [presheafπ₀PrintedYonedaEquiv_apply, presheafπ₀PrintedYonedaEquiv_apply,
      kanValueToPresheafπ₀_naturality_obj I (printedYonedaVertex (nerveVertex i)) f.unop,
      ← presheaves.yonedaClass_yonedaEdge_comp]
    congr 2
    rw [Functor.map_comp, yHo_map_eq I f.unop]
  · ext j g
    cases j with | op j =>
    change presheafπ₀PrintedYonedaEquiv I i' (op j) (g ≫ f) =
      ((presheafπ₀ I).map ((yHo I).map f)).app (op j)
        (presheafπ₀PrintedYonedaEquiv I i (op j) g)
    rw [presheafπ₀PrintedYonedaEquiv_apply, presheafπ₀PrintedYonedaEquiv_apply]
    dsimp only [unop_op]
    have hnat := kanValueToPresheafπ₀_naturality_presheaf I
      (SiteSheaves.yonedaEdge (nerve.edgeMk f)) j (presheaves.yonedaClass ((yHo I).map g))
    rw [yHo_map_eq I f]
    refine (congrArg
      (kanValueToPresheafπ₀ I (printedYonedaVertex (nerveVertex i')) j).hom ?_).trans
      hnat.symm
    rw [← presheaves.yonedaClass_comp, ← yHo_map_eq I f, ← Functor.map_comp]

private theorem arrowMk_homMk_eq {X : SSet.{u + 1}} {x₁ y₁ x₂ y₂ : X _⦋0⦌}
    (e₁ : X.Edge x₁ y₁) (e₂ : X.Edge x₂ y₂) (h : e₁.edge = e₂.edge) :
    Arrow.mk (homMk e₁) = Arrow.mk (homMk e₂) := by
  obtain rfl : x₁ = x₂ := e₁.src_eq.symm.trans ((congrArg (X.δ 1) h).trans e₂.src_eq)
  obtain rfl : y₁ = y₂ := e₁.tgt_eq.symm.trans ((congrArg (X.δ 0) h).trans e₂.tgt_eq)
  obtain rfl : e₁ = e₂ := SSet.Edge.ext h
  rfl

private theorem nerveAdjunction_unit_nerve (A : Type (u + 1)) [SmallCategory A] :
    nerveAdjunction.unit.app (nerve A) = CategoryTheory.nerveMap (toNerveHomotopyCategory A) := by
  refine (existsUnique_hom_nerve (𝟭 (nerve A).HomotopyCategory)).unique
    (fun s ↦ nerveAdjunction_unit_app_edge s) fun s ↦ ?_
  obtain ⟨a, b, f, rfl⟩ : ∃ (a b : A) (f : a ⟶ b), s = ComposableArrows.mk₁ f :=
    ⟨s.obj 0, s.obj 1, s.hom, (ComposableArrows.mk₁_hom s).symm⟩
  rw [nerveMap_app_mk₁]
  refine ComposableArrows.arrowEquiv.injective ?_
  exact arrowMk_homMk_eq (nerve.edgeMk f) (SSet.Edge.mk' (ComposableArrows.mk₁ f)) rfl

/-- The homotopy category functor of `indObjectsNerveYonedaMap ≫ indObjectsToNerveInd` agrees
naturally with `Ind.yoneda`. -/
private theorem areHomotopic_indYoneda_comp_indObjectsToNerveInd :
    AreHomotopic (indObjectsNerveYonedaMap I ≫ indObjectsToNerveInd I)
      (uliftNerveMap (Ind.yoneda (C := I))) := by
  let L := indObjects (nerve I) Cardinal.aleph0.{u + 1}
  let E := homotopyCategoryIndObjectsNerveEquivalence I
  let uIso := HigherToposTheory.nerveAsSmallIso.{u, u, u + 1} I
  let lIso := HigherAlgebra.Limits.nerveAsSmallIso (Ind I)
  let F₁ : AsSmall.{u + 1} I ⥤ AsSmall.{0} (Ind I) :=
    toNerveHomotopyCategory (AsSmall.{u + 1} I) ⋙
      mapHomotopyCategory (uIso.inv ≫ indObjectsNerveYonedaMap I) ⋙
      E.functor ⋙ (AsSmall.up : Ind I ⥤ AsSmall.{0} (Ind I))
  let F₂ : AsSmall.{u + 1} I ⥤ AsSmall.{0} (Ind I) :=
    AsSmall.down ⋙ Ind.yoneda ⋙ (AsSmall.up : Ind I ⥤ AsSmall.{0} (Ind I))
  have h1 : uIso.inv ≫ indObjectsNerveYonedaMap I ≫ indObjectsToNerveInd I ≫ lIso.hom =
      CategoryTheory.nerveMap F₁ := by
    have hnat : (uIso.inv ≫ indObjectsNerveYonedaMap I) ≫
        nerveAdjunction.unit.app (L : SSet.{u + 1}) =
        nerveAdjunction.unit.app (nerve (AsSmall.{u + 1} I)) ≫
          CategoryTheory.nerveMap
            (mapHomotopyCategory (uIso.inv ≫ indObjectsNerveYonedaMap I)) :=
      nerveAdjunction.unit.naturality (uIso.inv ≫ indObjectsNerveYonedaMap I)
    calc uIso.inv ≫ indObjectsNerveYonedaMap I ≫
          (nerveAdjunction.unit.app (L : SSet.{u + 1}) ≫
            CategoryTheory.nerveMap
              (E.functor ⋙ (AsSmall.up : Ind I ⥤ AsSmall.{0} (Ind I))) ≫
            lIso.inv) ≫ lIso.hom
        = ((uIso.inv ≫ indObjectsNerveYonedaMap I) ≫
            nerveAdjunction.unit.app (L : SSet.{u + 1})) ≫
            CategoryTheory.nerveMap
              (E.functor ⋙ (AsSmall.up : Ind I ⥤ AsSmall.{0} (Ind I))) := by
          simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      _ = (nerveAdjunction.unit.app (nerve (AsSmall.{u + 1} I)) ≫
            CategoryTheory.nerveMap
              (mapHomotopyCategory (uIso.inv ≫ indObjectsNerveYonedaMap I))) ≫
            CategoryTheory.nerveMap
              (E.functor ⋙ (AsSmall.up : Ind I ⥤ AsSmall.{0} (Ind I))) := by
          rw [hnat]
      _ = CategoryTheory.nerveMap F₁ := by
          rw [nerveAdjunction_unit_nerve, Category.assoc, ← nerveMap_comp, ← nerveMap_comp]
  have h2 : uIso.inv ≫ uliftNerveMap (Ind.yoneda (C := I)) ≫ lIso.hom =
      CategoryTheory.nerveMap F₂ := rfl
  have hcomp : (AsSmall.up : I ⥤ AsSmall.{u + 1} I) ⋙
      toNerveHomotopyCategory (AsSmall.{u + 1} I) ⋙
      mapHomotopyCategory (uIso.inv ≫ indObjectsNerveYonedaMap I) ⋙
      E.functor ⋙ Ind.inclusion I ≅ Ind.yoneda ⋙ Ind.inclusion I := by
    refine Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _
      (homotopyCategoryIndObjectsNerveEquivalenceInclusionIso I))) ≪≫ ?_ ≪≫
      Ind.yonedaCompInclusion.symm
    have heq : (AsSmall.up : I ⥤ AsSmall.{u + 1} I) ⋙
        toNerveHomotopyCategory (AsSmall.{u + 1} I) ⋙
        mapHomotopyCategory (uIso.inv ≫ indObjectsNerveYonedaMap I) ⋙
        mapHomotopyCategory L.ι = yHo I := by
      have hm : mapHomotopyCategory (uIso.inv ≫ indObjectsNerveYonedaMap I) ⋙
          mapHomotopyCategory L.ι =
          mapHomotopyCategory (uIso.inv ≫ printedYonedaEmbedding (nerve I)) := by
        have := congrArg Cat.Hom.toFunctor
          (SSet.hoFunctor.map_comp (uIso.inv ≫ indObjectsNerveYonedaMap I) L.ι)
        rw [Category.assoc, indObjectsNerveYonedaMap_ι] at this
        exact this.symm
      change (AsSmall.up : I ⥤ AsSmall.{u + 1} I) ⋙
        toNerveHomotopyCategory (AsSmall.{u + 1} I) ⋙
        (mapHomotopyCategory (uIso.inv ≫ indObjectsNerveYonedaMap I) ⋙
          mapHomotopyCategory L.ι) = yHo I
      rw [hm]
      rfl
    refine (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (eqToIso heq) (presheafπ₀ I) ≪≫
      (presheafπ₀PrintedYonedaIso I).symm
  have hInd : (AsSmall.up : I ⥤ AsSmall.{u + 1} I) ⋙
      toNerveHomotopyCategory (AsSmall.{u + 1} I) ⋙
      mapHomotopyCategory (uIso.inv ≫ indObjectsNerveYonedaMap I) ⋙
      E.functor ≅ Ind.yoneda :=
    NatIso.ofComponents (fun i ↦ Ind.inclusion.fullyFaithful.preimageIso (hcomp.app i))
      fun {i j} f ↦ Ind.inclusion.fullyFaithful.map_injective (by
        simp only [Functor.map_comp, Functor.FullyFaithful.preimageIso_hom,
          Functor.FullyFaithful.map_preimage]
        exact hcomp.hom.naturality f)
  have hiso : F₁ ≅ F₂ :=
    (Functor.leftUnitor F₁).symm ≪≫
      Functor.isoWhiskerRight AsSmall.equiv.counitIso.symm F₁ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft AsSmall.down
        (Functor.isoWhiskerRight hInd (AsSmall.up : Ind I ⥤ AsSmall.{0} (Ind I)))
  have hnerve : AreHomotopic (CategoryTheory.nerveMap F₁) (CategoryTheory.nerveMap F₂) :=
    HigherToposTheory.areHomotopic_nerveMap_of_iso hiso
  rw [← h1, ← h2] at hnerve
  have h' := (hnerve.comp_left uIso.hom).comp_right lIso.inv
  simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc] using h'

private def nerveIndToIndObjects :
    nerve (Ind I) ⟶ (indObjects (nerve I) Cardinal.aleph0.{u + 1} : SSet.{u + 1}) :=
  ((categoricalEquivalences_iff_exists_inverse (indObjectsToNerveInd I)).1
    (isCategoricalEquivalence_indObjectsToNerveInd I).categoricalEquivalences).choose

private theorem areHomotopic_indObjectsToNerveInd_comp :
    AreHomotopic (indObjectsToNerveInd I ≫ nerveIndToIndObjects I) (𝟙 _) :=
  (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
    ((categoricalEquivalences_iff_exists_inverse (indObjectsToNerveInd I)).1
      (isCategoricalEquivalence_indObjectsToNerveInd I).categoricalEquivalences).choose_spec.1

private theorem areHomotopic_nerveIndToIndObjects_comp :
    AreHomotopic (nerveIndToIndObjects I ≫ indObjectsToNerveInd I) (𝟙 _) :=
  (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
    ((categoricalEquivalences_iff_exists_inverse (indObjectsToNerveInd I)).1
      (isCategoricalEquivalence_indObjectsToNerveInd I).categoricalEquivalences).choose_spec.2

private theorem categoricalEquivalences_nerveIndToIndObjects :
    SSet.categoricalEquivalences (nerveIndToIndObjects I) := by
  let : (printedPresheaves (nerve I)).Quasicategory := quasicategory_ihom _ _
  let : (indObjects (nerve I) Cardinal.aleph0.{u + 1} : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  exact (categoricalEquivalences_iff_exists_inverse _).2 ⟨indObjectsToNerveInd I,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 (areHomotopic_nerveIndToIndObjects_comp I),
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 (areHomotopic_indObjectsToNerveInd_comp I)⟩

/-- The fully faithful simplicial map `nerve (Ind I) ⟶ productPreservingPresheaves (nerve I)`. -/
def nerveIndToProductPreserving :
    nerve (Ind I) ⟶ (productPreservingPresheaves (nerve I) : SSet.{u + 1}) :=
  nerveIndToIndObjects I ≫ indObjectsToProductPreserving (nerve I)

/-- The map `nerve (Ind I) ⟶ productPreservingPresheaves (nerve I)` is fully faithful. -/
theorem isFullyFaithful_nerveIndToProductPreserving :
    SimplicialMap.IsFullyFaithful (nerveIndToProductPreserving I) := by
  let : (printedPresheaves (nerve I)).Quasicategory := quasicategory_ihom _ _
  let : (indObjects (nerve I) Cardinal.aleph0.{u + 1} : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let : (productPreservingPresheaves (nerve I) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  exact SimplicialMap.IsFullyFaithful.comp
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
        (categoricalEquivalences_nerveIndToIndObjects I))).1
    (isFullyFaithful_indObjectsToProductPreserving (nerve I))

/-- Precomposing `nerveIndToProductPreserving` with `Ind.yoneda` recovers
`productPreservingYoneda`. -/
theorem areHomotopic_uliftNerveMap_indYoneda_comp :
    AreHomotopic (uliftNerveMap (Ind.yoneda (C := I)) ≫ nerveIndToProductPreserving I)
      (productPreservingYoneda (nerve I)) := by
  have h1 := (areHomotopic_indYoneda_comp_indObjectsToNerveInd I).symm.comp_right
    (nerveIndToIndObjects I)
  have h2 := (areHomotopic_indObjectsToNerveInd_comp I).comp_left (indObjectsNerveYonedaMap I)
  rw [Category.comp_id] at h2
  have h3 := (h1.trans (by simpa only [Category.assoc] using h2)).comp_right
    (indObjectsToProductPreserving (nerve I))
  simpa only [nerveIndToProductPreserving, Category.assoc,
    indObjectsNerveYonedaMap_comp_toProductPreserving] using h3

/-- If `Φ : C ⥤ D` is fully faithful, `c` is a colimit cofan in `C`, and `cS` is a colimit cofan
in `D` over `Φ ∘ f` whose apex lies in the image of `Φ`, then `Φ` carries `c` to a colimit
cofan. -/
private def isColimit_cofan_of_fullyFaithful {C D : Type*} [Category* C] [Category* D]
    {Φ : C ⥤ D} (hΦ : Φ.FullyFaithful) {J : Type*} {f : J → C} {X Y : C}
    {legs : ∀ j, f j ⟶ X} {legs' : ∀ j, Φ.obj (f j) ⟶ Φ.obj X}
    {legsS : ∀ j, Φ.obj (f j) ⟶ Φ.obj Y}
    (hc : IsColimit (Cofan.mk X legs)) (hcS : IsColimit (Cofan.mk (Φ.obj Y) legsS))
    (hlegs : ∀ j, legs' j = Φ.map (legs j)) :
    IsColimit (Cofan.mk (Φ.obj X) legs') := by
  let α : X ⟶ Y := Cofan.IsColimit.desc hc fun j ↦ hΦ.preimage (legsS j)
  let β : Φ.obj Y ⟶ Φ.obj X := Cofan.IsColimit.desc hcS fun j ↦ Φ.map (legs j)
  have hαβ : Φ.map α ≫ β = 𝟙 (Φ.obj X) := by
    rw [← hΦ.map_preimage β, ← Φ.map_comp, ← Φ.map_id]
    congr 1
    refine Cofan.IsColimit.hom_ext hc _ _ fun j ↦ ?_
    apply hΦ.map_injective
    dsimp only [Cofan.mk_pt]
    rw [Φ.map_comp, Φ.map_comp, Category.comp_id, hΦ.map_preimage β]
    have h1 : (Cofan.mk X legs).inj j ≫ α = hΦ.preimage (legsS j) := Cofan.IsColimit.fac hc _ j
    rw [← Category.assoc, ← Φ.map_comp, h1, hΦ.map_preimage]
    exact Cofan.IsColimit.fac hcS _ j
  refine Cofan.IsColimit.mk _ (fun s ↦ Φ.map α ≫ Cofan.IsColimit.desc hcS s.inj)
    (fun s j ↦ by
      have h1 : legs j ≫ α = hΦ.preimage (legsS j) := Cofan.IsColimit.fac hc _ j
      change legs' j ≫ Φ.map α ≫ Cofan.IsColimit.desc hcS s.inj = s.inj j
      rw [hlegs j, ← Category.assoc, ← Φ.map_comp, h1, hΦ.map_preimage]
      exact Cofan.IsColimit.fac hcS _ j)
    (fun s m hm ↦ by
      have hm' : β ≫ m = Cofan.IsColimit.desc hcS s.inj := by
        refine Cofan.IsColimit.hom_ext hcS _ _ fun j ↦ ?_
        have h2 : legsS j ≫ β = Φ.map (legs j) := Cofan.IsColimit.fac hcS _ j
        calc legsS j ≫ β ≫ m = (legsS j ≫ β) ≫ m := (Category.assoc _ _ _).symm
          _ = Φ.map (legs j) ≫ m := by rw [h2]
          _ = legs' j ≫ m := by rw [hlegs j]
          _ = s.inj j := hm j
          _ = legsS j ≫ Cofan.IsColimit.desc hcS s.inj := (Cofan.IsColimit.fac hcS _ j).symm
      calc m = 𝟙 (Φ.obj X) ≫ m := (Category.id_comp m).symm
        _ = (Φ.map α ≫ β) ≫ m := by rw [hαβ]
        _ = Φ.map α ≫ β ≫ m := Category.assoc _ _ _
        _ = Φ.map α ≫ Cofan.IsColimit.desc hcS s.inj := by rw [hm'])

/-- The nerve of `Ind I` preserves small coproducts of representables when mapped to
`productPreservingPresheaves (nerve I)`. -/
theorem isColimitDiagram_coproduct_nerveIndToProductPreserving [HasFiniteCoproducts I]
    {J : Type u} (P : J → I)
    (c : simplicialRightCone (nerve (Discrete (ULift.{u + 1} J))) ⟶ nerve (Ind I))
    (hdiag : ∀ j : ULift.{u + 1} J,
      (colimitConeDiagram c).app (op ⦋0⦌) (discreteVertex j) =
        nerveEquiv.symm (Ind.yoneda.obj (P j.down)))
    (hc : Nonempty (IsColimit (Cofan.mk
      (f := fun j : ULift.{u + 1} J ↦
        mk ((colimitConeDiagram c).app (op ⦋0⦌) (discreteVertex j)))
      (mk (colimitConeApex c))
      (fun j ↦ homMk (colimitConeLeg c (discreteVertex j)))))) :
    IsColimitDiagram (c ≫ nerveIndToProductPreserving I) := by
  let : (printedPresheaves (nerve I)).Quasicategory := quasicategory_ihom _ _
  let PSigma := (productPreservingPresheaves (nerve I) : SSet.{u + 1})
  let : PSigma.Quasicategory := fullSubcategory_quasicategory _
  let IndN := (indObjects (nerve I) Cardinal.aleph0.{u + 1} : SSet.{u + 1})
  let : IndN.Quasicategory := fullSubcategory_quasicategory _
  have hI : AdmitsKappaSmallCoproducts (nerve I) Cardinal.aleph0.{u} :=
    admitsFiniteCoproducts_nerve I
  have : Small.{u} (ULift.{u + 1} J) :=
    small_of_injective (f := ULift.down) ULift.down_injective
  have hsmall : smallShapes.{u, u + 1} (nerve (Discrete (ULift.{u + 1} J))) := by
    refine @small_nerve_of_thin (Discrete (ULift.{u + 1} J)) _ _ ?_
    exact small_of_injective (f := fun x : Discrete (ULift.{u + 1} J) ↦ x.as.down)
      fun a b h ↦ Discrete.ext (ULift.ext h)
  have hPScop : HasColimitsOfShape (nerve (Discrete (ULift.{u + 1} J))) PSigma :=
    fun p ↦ admitsSmallColimits_productPreservingPresheaves hI hsmall p
  obtain ⟨L, hL⟩ := isReflectiveSubcategory_productPreservingPresheafObjects hI
  let d : nerve (Discrete (ULift.{u + 1} J)) ⟶ (SSet.uliftFunctor.{u + 1, u}).obj (nerve I) :=
    discreteDiagram fun j ↦ ULift.up (nerveVertex (P j.down))
  let : FunctorToTypes.Small.{u} (nerve (Discrete (ULift.{u + 1} J))) := hsmall
  obtain ⟨t, ht, htc⟩ := ProductPreservingLocalization.admitsSmallColimits
    (d ≫ printedYonedaEmbedding (nerve I))
  have hLt : IsColimitDiagram (t ≫ L) := hL.isColimitDiagram_comp t htc
  obtain ⟨K, b, hKsm, hKf, hb, hba, hbv⟩ :=
    ProductPreservingLocalization.exists_filteredColimit_of_smallCoproduct_printedYoneda d htc ht
  have hRb : IsColimitDiagram (b ≫ L ≫ (productPreservingPresheaves (nerve I)).ι) :=
    isColimitDiagram_comp_productPreservingReflector hL hKf.isSifted hb
  have hKf' : IsKappaFiltered K Cardinal.aleph0.{u + 1} := by
    have h := (isKappaFiltered_lift_iff.{u + 1, u, u + 1} K Cardinal.aleph0.{u}).2 hKf
    rwa [Cardinal.lift_aleph0] at h
  have hApexInd : IsIndObject (nerve I) Cardinal.aleph0.{u + 1}
      (colimitConeApex (b ≫ L ≫ (productPreservingPresheaves (nerve I)).ι)) := by
    refine isIndObject_colimitApex hKf' _ hRb fun k ↦ ?_
    obtain ⟨A, _, dA, sA, hsA, hsdA, hk⟩ := hbv k
    obtain ⟨v, ⟨ev⟩⟩ := reflector_finiteCoproduct hI hL dA hsA hsdA
    have hveq : (simplicialRightConeDiagram.app K ≫ b ≫ L ≫
        (productPreservingPresheaves (nerve I)).ι).app (op ⦋0⦌) k =
        (L ≫ (productPreservingPresheaves (nerve I)).ι).app (op ⦋0⦌)
          (colimitConeApex sA) := by
      rw [← hk, ← Category.assoc]
      rfl
    rw [hveq]
    refine (isIndObject_iff_of_iso (C := nerve I) (κ := Cardinal.aleph0.{u + 1}) ev).1 ?_
    have hv : v = ULift.up (nerveVertex (v.down.obj 0)) :=
      ULift.ext (ComposableArrows.ext₀ rfl)
    rw [hv]
    exact isIndObject_printedYonedaVertex_nerve (v.down.obj 0)
  have hApexEq : colimitConeApex (b ≫ L ≫ (productPreservingPresheaves (nerve I)).ι) =
      (productPreservingPresheaves (nerve I)).ι.app (op ⦋0⦌) (colimitConeApex (t ≫ L)) := by
    change (L ≫ (productPreservingPresheaves (nerve I)).ι).app (op ⦋0⦌)
      (colimitConeApex b) = _
    rw [hba]
    rfl
  rw [hApexEq] at hApexInd
  let S : IndN _⦋0⦌ := ⟨(productPreservingPresheaves (nerve I)).ι.app (op ⦋0⦌)
    (colimitConeApex (t ≫ L)), (mem_indObjects_obj_zero _ _ _).2 hApexInd⟩
  have hS : (indObjectsToProductPreserving (nerve I)).app (op ⦋0⦌) S =
      colimitConeApex (t ≫ L) :=
    Subtype.ext rfl
  let Φ := mapHomotopyCategory (nerveIndToProductPreserving I)
  have hΦff : Φ.FullyFaithful := (isFullyFaithful_nerveIndToProductPreserving I).ordinary.some
  have hψ : AreHomotopic (uliftNerveMap (Ind.yoneda (C := I)) ≫ nerveIndToProductPreserving I)
      (productPreservingYoneda (nerve I)) := areHomotopic_uliftNerveMap_indYoneda_comp I
  have hιR : AreHomotopic (printedYonedaEmbedding (nerve I) ≫ L)
      (productPreservingYoneda (nerve I)) := by
    have := (areHomotopic_ι_comp_reflector hL).comp_left (productPreservingYoneda (nerve I))
    rwa [Category.comp_id, ← Category.assoc, productPreservingYoneda_ι] at this
  have hBase : AreHomotopic (colimitConeDiagram (c ≫ nerveIndToProductPreserving I))
      (colimitConeDiagram (t ≫ L)) := by
    have h1 : colimitConeDiagram (t ≫ L) = d ≫ printedYonedaEmbedding (nerve I) ≫ L := by
      change simplicialRightConeDiagram.app _ ≫ t ≫ L = _
      rw [← Category.assoc, ht, Category.assoc]
    have h2 : colimitConeDiagram c = d ≫ uliftNerveMap (Ind.yoneda (C := I)) := by
      refine (ProductPreservingLocalization.isConstant_nerve_discrete _).hom_ext fun w ↦ ?_
      have hw : discreteVertex (w.obj 0).as = w :=
        CategoryTheory.Functor.ext
          (fun i ↦ congrArg w.obj (Subsingleton.elim (α := Fin 1) 0 i))
          (fun _ _ _ ↦ Subsingleton.elim _ _)
      rw [← hw]
      refine (hdiag (w.obj 0).as).trans ?_
      change nerveEquiv.symm (Ind.yoneda.obj (P (w.obj 0).as.down)) =
        (uliftNerveMap (Ind.yoneda (C := I))).app (op ⦋0⦌)
          (d.app (op ⦋0⦌) (discreteVertex (w.obj 0).as))
      rw [discreteDiagram_app_zero]
      exact ComposableArrows.ext₀ rfl
    have h3 : colimitConeDiagram (c ≫ nerveIndToProductPreserving I) =
        d ≫ uliftNerveMap (Ind.yoneda (C := I)) ≫ nerveIndToProductPreserving I := by
      change simplicialRightConeDiagram.app _ ≫ c ≫ nerveIndToProductPreserving I = _
      rw [← Category.assoc, show simplicialRightConeDiagram.app _ ≫ c =
          colimitConeDiagram c from rfl, h2, Category.assoc]
    rw [h1, h3]
    exact (hψ.trans hιR.symm).comp_left d
  obtain ⟨hc'⟩ := hc
  obtain ⟨hLtCof⟩ := IsCoproductDiagram.nonempty_isColimit_cofan hLt
  refine isColimitDiagram_of_isColimit_cofan hPScop
    (fun j ↦ (colimitConeLeg c (discreteVertex j)).map (nerveIndToProductPreserving I))
    (fun j ↦ (congrArg ((nerveIndToProductPreserving I).app (op ⦋1⦌))
      (colimitConeLeg_edge c _)).trans
        ((SSet.yonedaEquiv_comp _ _).symm.trans
          (colimitConeLeg_edge (c ≫ nerveIndToProductPreserving I) _).symm))
    ⟨?_⟩
  let baseIso (j : ULift.{u + 1} J) :
      mk ((colimitConeDiagram (c ≫ nerveIndToProductPreserving I)).app (op ⦋0⦌)
        (discreteVertex j)) ≅
      mk ((colimitConeDiagram (t ≫ L)).app (op ⦋0⦌) (discreteVertex j)) :=
    (hBase.nonempty_vertex_iso (discreteVertex j)).some
  let eS : mk (colimitConeApex (t ≫ L)) ≅
      Φ.obj (mk ((indObjectsToNerveInd I).app (op ⦋0⦌) S)) :=
    eqToIso (congrArg mk hS.symm) ≪≫
      (((areHomotopic_indObjectsToNerveInd_comp I).comp_right
        (indObjectsToProductPreserving (nerve I))).symm.nonempty_vertex_iso S).some
  let cS : Cofan (fun j : ULift.{u + 1} J ↦
      mk ((colimitConeDiagram (c ≫ nerveIndToProductPreserving I)).app (op ⦋0⦌)
        (discreteVertex j))) :=
    Cofan.mk (Φ.obj (mk ((indObjectsToNerveInd I).app (op ⦋0⦌) S)))
      fun j ↦ (baseIso j).hom ≫ homMk (colimitConeLeg (t ≫ L) (discreteVertex j)) ≫ eS.hom
  have hcS : IsColimit cS := by
    refine Cofan.IsColimit.mk cS
      (fun s ↦ eS.inv ≫ Cofan.IsColimit.desc hLtCof fun j ↦ (baseIso j).inv ≫ s.inj j)
      (fun s j ↦ by
        change ((baseIso j).hom ≫
            homMk (colimitConeLeg (t ≫ L) (discreteVertex j)) ≫ eS.hom) ≫
          eS.inv ≫ Cofan.IsColimit.desc hLtCof (fun j ↦ (baseIso j).inv ≫ s.inj j) = s.inj j
        rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
        have hfac : homMk (colimitConeLeg (t ≫ L) (discreteVertex j)) ≫
            Cofan.IsColimit.desc hLtCof (fun j ↦ (baseIso j).inv ≫ s.inj j) =
            (baseIso j).inv ≫ s.inj j := Cofan.IsColimit.fac hLtCof _ j
        rw [hfac, Iso.hom_inv_id_assoc])
      (fun s m hm ↦ by
        rw [Iso.eq_inv_comp]
        refine Cofan.IsColimit.hom_ext hLtCof _ _ fun j ↦ ?_
        have hfac : homMk (colimitConeLeg (t ≫ L) (discreteVertex j)) ≫
            Cofan.IsColimit.desc hLtCof (fun j ↦ (baseIso j).inv ≫ s.inj j) =
            (baseIso j).inv ≫ s.inj j := Cofan.IsColimit.fac hLtCof _ j
        change homMk (colimitConeLeg (t ≫ L) (discreteVertex j)) ≫ eS.hom ≫ m =
          homMk (colimitConeLeg (t ≫ L) (discreteVertex j)) ≫
            Cofan.IsColimit.desc hLtCof fun j ↦ (baseIso j).inv ≫ s.inj j
        rw [hfac]
        have hmj : ((baseIso j).hom ≫ homMk (colimitConeLeg (t ≫ L) (discreteVertex j)) ≫
            eS.hom) ≫ m = s.inj j := hm j
        have := congrArg ((baseIso j).inv ≫ ·) hmj
        simpa only [Category.assoc, Iso.inv_hom_id_assoc] using this)
  exact isColimit_cofan_of_fullyFaithful hΦff hc' hcS
    (fun j ↦ (SSet.mapHomotopyCategory_map_homMk (nerveIndToProductPreserving I)
      (colimitConeLeg c (discreteVertex j))).symm)

end Comparison

end

end HigherAlgebra.DGCategory.ConnectivePresheaves
