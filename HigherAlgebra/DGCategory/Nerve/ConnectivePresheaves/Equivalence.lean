module

public import HigherAlgebra.DGCategory.Nerve.ConnectiveDegreeZeroInclusion
public import HigherAlgebra.DGCategory.Nerve.ConnectivePresheaves.IndPresheafComparison
public import HigherAlgebra.Projective.ProductPreservingPresheaves
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter5.ProductPreservingPresheaves
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
import HigherAlgebra.DGCategory.Nerve.ConnectivePresheaves.ConnectiveCoproducts
import HigherAlgebra.DGCategory.Nerve.ConnectiveUniversalProperty
import HigherAlgebra.DGCategory.Nerve.DegreeZeroGenerators
import HigherAlgebra.DGCategory.Nerve.DerivedLeftComplete
import HigherAlgebra.Limits.ColimitPreservation
import HigherAlgebra.Limits.FiniteColimitsOfRealizations
import HigherAlgebra.Limits.HomotopyCategoryCoproducts
-- For the private lemma `joinConeLeg_nerveCoconeDiagram_edge`.
import all HigherAlgebra.Limits.NerveColimits
import HigherAlgebra.Nerve.HomotopyCategoryFunctors
import HigherAlgebra.Projective.RightExactExtension
import HigherAlgebra.Stable.ConnectiveColimits
import HigherAlgebra.Stable.HeartFunctors
import HigherAlgebra.Stable.LeftCompleteRealizations
import HigherAlgebra.Stable.ProjectiveObjects
import HigherToposTheory.Chapter4.OrdinaryNerveCocones
import HigherToposTheory.Chapter4.OrdinaryNerveUniverse
import HigherToposTheory.Chapter4.WeakExponentialLimit.ModelPresentation
import HigherToposTheory.Chapter5.CompactProjectiveObjects
import HigherToposTheory.Chapter5.CorepresentedGenerators
import HigherToposTheory.Chapter5.PresheafSimplicialResolution
import HigherToposTheory.Chapter5.ProjectiveGenerators
import HigherToposTheory.Chapter5.SiftedPresheafGeneration
import HigherToposTheory.Chapter5.SiftedSimplexCategory
import HigherToposTheory.Chapter6.EssentialImageClosure
import HigherToposTheory.Chapter7.NerveGroupObjects
-- For the private lemma `fixedSource_colimit_lift_iff`.
import all HigherToposTheory.Chapter5.CompletelyCompactPresheaves
-- For the private lemmas `geometric_iff_homotopyInverse`, `geometric_iff_of_square`,
-- `geometric_rightMappingSpaceMap_of_compact_colimit`, and
-- `geometric_rightMappingSpaceMap_of_colimit`.
import all HigherToposTheory.Chapter5.FullyFaithfulPresheafFunctors
-- For the private items `ProductPreservingLocalization.isConstant_nerve_discrete` and
-- `ProductPreservingLocalization.IsConstant.hom_ext`.
import all HigherToposTheory.Chapter5.ProductPreservingLocalization

/-!
# Equivalence between the connective derived ∞-category and product-preserving presheaves

Let `A` be a small abelian category with enough projective objects, let `Aproj` be its full
subcategory of projective objects, and let `ProductPreservingPresheaves A` be the category of
finite-product-preserving presheaves on `Aproj`. For any abelian structure on
`ProductPreservingPresheaves A`, let `M` be a differential graded nerve model of bounded below
chain complexes of projective objects of `ProductPreservingPresheaves A`, and let `ι` be a
degree-zero inclusion of the projective objects into the connective part of `M`.

We construct a categorical equivalence `ψ` from the connective part of `M` to
`productPreservingPresheaves (nerve Aproj)` such that
`uliftNerveMap (representableProjective A) ≫ ι ≫ ψ` is homotopic to
`productPreservingYoneda (nerve Aproj)`
(`exists_equivalence_connective_productPreservingPresheaves`).
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite SSet HigherToposTheory
open HigherAlgebra.DGCategory HigherAlgebra.Homology HigherAlgebra.Limits
open HigherAlgebra.ProjectiveObjects HigherAlgebra.Quasicategories HigherAlgebra.Stable
open SSet (Edge mapHomotopyCategory)
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
  (categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse)
open scoped Simplicial ZeroObject CategoryTheory.Prod

local notation "hmk" => SSet.HomotopyCategory.mk
local notation "cnerve" => CategoryTheory.nerve
local notation "W" => simplicialGeometricWeakEquivalences
local notation "mapR" => LeanFormalizations.Quasicategories.rightMappingSpaceMap

universe u v

namespace HigherAlgebra.DGCategory.ConnectivePresheaves

noncomputable section

set_option backward.isDefEq.respectTransparency false

section Helpers

/-- In any 1-category, a cocone that is a retract of a colimit cocone is a colimit cocone. -/
private def isColimit_of_retract {J C : Type*} [Category* J] [Category* C]
    {D₁ D₂ : J ⥤ C} {c₁ : Cocone D₁} {c₂ : Cocone D₂} (hc₂ : IsColimit c₂)
    (α : D₁ ⟶ D₂) (β : D₂ ⟶ D₁) (hαβ : α ≫ β = 𝟙 D₁)
    (i : c₁.pt ⟶ c₂.pt) (r : c₂.pt ⟶ c₁.pt) (hir : i ≫ r = 𝟙 c₁.pt)
    (hi : ∀ j, c₁.ι.app j ≫ i = α.app j ≫ c₂.ι.app j)
    (hr : ∀ j, c₂.ι.app j ≫ r = β.app j ≫ c₁.ι.app j) : IsColimit c₁ where
  desc s :=
    i ≫ hc₂.desc
      { pt := s.pt
        ι :=
          { app := fun j ↦ β.app j ≫ s.ι.app j
            naturality := fun {j k} f ↦ by
              have hnat := s.ι.naturality f
              dsimp only [Functor.const_obj_obj, Functor.const_obj_map] at hnat ⊢
              rw [Category.comp_id] at hnat ⊢
              rw [← Category.assoc, β.naturality f, Category.assoc, hnat] } }
  fac s j := by
    rw [← Category.assoc, hi j, Category.assoc, hc₂.fac _ j]
    dsimp only
    rw [← Category.assoc]
    have h1 : α.app j ≫ β.app j = 𝟙 (D₁.obj j) :=
      congrArg (fun η : D₁ ⟶ D₁ ↦ η.app j) hαβ
    rw [h1, Category.id_comp]
  uniq s m hm := by
    let s' : Cocone D₂ :=
      { pt := s.pt
        ι :=
          { app := fun j ↦ β.app j ≫ s.ι.app j
            naturality := fun {j k} f ↦ by
              have hnat := s.ι.naturality f
              dsimp only [Functor.const_obj_obj, Functor.const_obj_map] at hnat ⊢
              rw [Category.comp_id] at hnat ⊢
              rw [← Category.assoc, β.naturality f, Category.assoc, hnat] } }
    have hrm : r ≫ m = hc₂.desc s' := by
      refine hc₂.uniq s' (r ≫ m) fun j ↦ ?_
      rw [← Category.assoc, hr j, Category.assoc, hm j]
    change m = i ≫ hc₂.desc s'
    rw [← hrm, ← Category.assoc, hir, Category.id_comp]

/-- Two naturally isomorphic functors `I ⥤ J` induce homotopic `uliftNerveMap`s. -/
private theorem areHomotopic_uliftNerveMap_of_iso {I : Type u} [SmallCategory I]
    {J : Type (u + 1)} [Category.{u} J] {F G : I ⥤ J} (e : F ≅ G) :
    AreHomotopic (uliftNerveMap F) (uliftNerveMap G) := by
  let upJ : J ⥤ AsSmall.{0} J := AsSmall.up
  let e' : (AsSmall.down ⋙ F ⋙ upJ : AsSmall.{u + 1} I ⥤ AsSmall.{0} J) ≅
      (AsSmall.down ⋙ G ⋙ upJ) :=
    Functor.isoWhiskerLeft AsSmall.down (Functor.isoWhiskerRight e upJ)
  have h1 : AreHomotopic
      (CategoryTheory.nerveMap (AsSmall.down ⋙ F ⋙ upJ : AsSmall.{u + 1} I ⥤ AsSmall.{0} J))
      (CategoryTheory.nerveMap (AsSmall.down ⋙ G ⋙ upJ)) :=
    HigherToposTheory.areHomotopic_nerveMap_of_iso e'
  let uIso := HigherToposTheory.nerveAsSmallIso.{u, u, u + 1} I
  have hF : uliftNerveMap F = uIso.hom ≫
      CategoryTheory.nerveMap (AsSmall.down ⋙ F ⋙ upJ : AsSmall.{u + 1} I ⥤ AsSmall.{0} J) ≫
      (Limits.nerveAsSmallIso J).inv := rfl
  have hG : uliftNerveMap G = uIso.hom ≫
      CategoryTheory.nerveMap (AsSmall.down ⋙ G ⋙ upJ : AsSmall.{u + 1} I ⥤ AsSmall.{0} J) ≫
      (Limits.nerveAsSmallIso J).inv := rfl
  rw [hF, hG]
  exact (h1.comp_right (Limits.nerveAsSmallIso J).inv).comp_left uIso.hom

/-- The simplicial map `nerve J ⟶ nerve C` induced by a functor from a small category `J` to a
locally `u`-small category `C` in `Type (u + 1)`. -/
private def nerveMapLS {J C : Type (u + 1)} [SmallCategory J] [Category.{u} C] (F : J ⥤ C) :
    cnerve J ⟶ cnerve C :=
  CategoryTheory.nerveMap (F ⋙ (AsSmall.up : C ⥤ AsSmall.{0} C)) ≫
    (Limits.nerveAsSmallIso C).inv

/-- The colimit cone in `nerve C` built from a cocone in a locally `u`-small category `C`. -/
private def colimitConeNerve {C : Type (u + 1)} [Category.{u} C]
    {J : Type (u + 1)} [SmallCategory J] {F : J ⥤ C} (s : Cocone F) :
    simplicialRightCone (cnerve J) ⟶ cnerve C :=
  nerveCoconeDiagram ((AsSmall.up : C ⥤ AsSmall.{0} C).mapCocone s) ≫
    (Limits.nerveAsSmallIso C).inv

private theorem colimitConeNerve_diag {C : Type (u + 1)} [Category.{u} C]
    {J : Type (u + 1)} [SmallCategory J] {F : J ⥤ C} (s : Cocone F) :
    simplicialRightConeDiagram.app (cnerve J) ≫ colimitConeNerve s = nerveMapLS F := by
  change simplicialJoinInl _ _ ≫ nerveCoconeDiagram _ ≫ (Limits.nerveAsSmallIso C).inv = _
  rw [← Category.assoc, nerveCoconeDiagram_inl]
  rfl

private theorem colimitConeNerve_apex {C : Type (u + 1)} [Category.{u} C]
    {J : Type (u + 1)} [SmallCategory J] {F : J ⥤ C} (s : Cocone F) :
    colimitConeApex (colimitConeNerve s) = nerveVertex s.pt := by
  change SSet.yonedaEquiv
    (simplicialJoinInr _ _ ≫ nerveCoconeDiagram _ ≫ (Limits.nerveAsSmallIso C).inv) = _
  rw [← Category.assoc, nerveCoconeDiagram_inr]
  let v : (cnerve (AsSmall.{0} C)) _⦋0⦌ := nerveEquiv.symm (AsSmall.up.mapCocone s).pt
  have h1 := SSet.yonedaEquiv_comp (SSet.yonedaEquiv.symm v) (Limits.nerveAsSmallIso C).inv
  refine h1.trans ?_
  rw [Equiv.apply_symm_apply]
  exact ComposableArrows.ext₀ rfl

private theorem colimitConeLeg_colimitConeNerve_comp {C : Type (u + 1)} [Category.{u} C]
    {J : Type (u + 1)} [SmallCategory J] {F : J ⥤ C} (s : Cocone F) {D : SSet.{u + 1}}
    (G : cnerve C ⟶ D) (j : J) :
    (colimitConeLeg (colimitConeNerve s ≫ G) (nerveVertex j)).edge =
      G.app (op ⦋1⦌) (ComposableArrows.mk₁ (s.ι.app j)) := by
  have hstep : (colimitConeLeg (colimitConeNerve s ≫ G) (nerveVertex j)).edge =
      G.app (op ⦋1⦌) (colimitConeLeg (colimitConeNerve s) (nerveVertex j)).edge := by
    rw [colimitConeLeg_edge, colimitConeLeg_edge, ← Category.assoc, ← Category.assoc,
      SSet.yonedaEquiv_comp, Category.assoc]
  rw [hstep]
  congr 1
  let w : (cnerve J) _⦋0⦌ := nerveEquiv.symm j
  have hconst : SSet.const (nerveVertex j) = SSet.yonedaEquiv.symm w := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
    exact ComposableArrows.ext₀ rfl
  have hlegEq : (colimitConeLeg (colimitConeNerve s) (nerveVertex j)).edge =
      (joinConeLeg (colimitConeNerve s) (nerveEquiv.symm j)).edge := by
    rw [colimitConeLeg_edge]
    change SSet.yonedaEquiv
        ((simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (SSet.const (nerveVertex j) ×ₘ 𝟙 Δ[0]) ≫
          colimitConeNerve s) =
      SSet.yonedaEquiv
        ((simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (SSet.yonedaEquiv.symm w ×ₘ 𝟙 Δ[0]) ≫
          colimitConeNerve s)
    rw [hconst]
  rw [hlegEq]
  dsimp only [colimitConeNerve]
  have h1 : (joinConeLeg (nerveCoconeDiagram
      ((AsSmall.up : C ⥤ AsSmall.{0} C).mapCocone s) ≫
      (Limits.nerveAsSmallIso C).inv) (nerveEquiv.symm j)).edge =
      ((Limits.nerveAsSmallIso C).inv.app (op ⦋1⦌))
        (joinConeLeg (nerveCoconeDiagram
          ((AsSmall.up : C ⥤ AsSmall.{0} C).mapCocone s)) (nerveEquiv.symm j)).edge :=
    SSet.yonedaEquiv_comp _ _
  rw [h1, joinConeLeg_nerveCoconeDiagram_edge]
  exact ComposableArrows.ext₁ rfl rfl (by
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl)

/-- Two edges with the same underlying 1-simplex induce the same morphism in the homotopy category
up to endpoint equalities. -/
private theorem homMk_eq_of_edge_eq {X : SSet.{v}} {x₁ y₁ x₂ y₂ : X _⦋0⦌}
    (e₁ : Edge x₁ y₁) (e₂ : Edge x₂ y₂) (hx : x₁ = x₂) (hy : y₁ = y₂)
    (h : e₁.edge = e₂.edge) :
    homMk e₁ = eqToHom (congrArg hmk hx) ≫ homMk e₂ ≫ eqToHom (congrArg hmk hy.symm) := by
  subst hx
  subst hy
  obtain rfl : e₁ = e₂ := Edge.ext h
  simp

/-- Transport a colimit cofan indexed by `ULift.{u + 1} K` to a colimit cocone indexed by
`Discrete K` along object equalities. -/
private def isColimit_reindex_ulift_cofan {E : Type*} [Category* E] {K : Type u}
    {src : ULift.{u + 1} K → E} {Y : E} {leg : ∀ x, src x ⟶ Y}
    (hCof : IsColimit (Cofan.mk Y leg))
    {D : Discrete K ⥤ E} (c : Cocone D)
    (hsrc : ∀ k : K, src (ULift.up k) = D.obj ⟨k⟩) (htgt : Y = c.pt)
    (hof : ∀ k : K, leg (ULift.up k) =
      eqToHom (hsrc k) ≫ c.ι.app ⟨k⟩ ≫ eqToHom htgt.symm) :
    IsColimit c where
  desc t := eqToHom htgt.symm ≫
    Cofan.IsColimit.desc hCof fun x ↦ eqToHom (hsrc x.down) ≫ t.ι.app ⟨x.down⟩
  fac t := fun ⟨k⟩ ↦ by
    have hmk_leg : c.ι.app ⟨k⟩ ≫ eqToHom htgt.symm =
        eqToHom (hsrc k).symm ≫ leg (ULift.up k) := by
      rw [hof k]
      simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc, hmk_leg, Category.assoc]
    have hfac : leg (ULift.up k) ≫
        Cofan.IsColimit.desc hCof (fun x ↦ eqToHom (hsrc x.down) ≫ t.ι.app ⟨x.down⟩) =
        eqToHom (hsrc k) ≫ t.ι.app ⟨k⟩ :=
      Cofan.IsColimit.fac hCof
        (fun x ↦ eqToHom (hsrc x.down) ≫ t.ι.app ⟨x.down⟩) (ULift.up k)
    rw [hfac, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  uniq t m hm := by
    have h1 : eqToHom htgt ≫ m =
        Cofan.IsColimit.desc hCof fun x ↦ eqToHom (hsrc x.down) ≫ t.ι.app ⟨x.down⟩ := by
      refine Cofan.IsColimit.hom_ext hCof _ _ fun ⟨k⟩ ↦ ?_
      change leg (ULift.up k) ≫ eqToHom htgt ≫ m =
        leg (ULift.up k) ≫
          Cofan.IsColimit.desc hCof fun x ↦ eqToHom (hsrc x.down) ≫ t.ι.app ⟨x.down⟩
      have hfac : leg (ULift.up k) ≫
          Cofan.IsColimit.desc hCof (fun x ↦ eqToHom (hsrc x.down) ≫ t.ι.app ⟨x.down⟩) =
          eqToHom (hsrc k) ≫ t.ι.app ⟨k⟩ :=
        Cofan.IsColimit.fac hCof
          (fun x ↦ eqToHom (hsrc x.down) ≫ t.ι.app ⟨x.down⟩) (ULift.up k)
      rw [hfac, hof k]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      exact congrArg (eqToHom (hsrc k) ≫ ·) (hm ⟨k⟩)
    calc m = eqToHom htgt.symm ≫ eqToHom htgt ≫ m := by
          simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      _ = eqToHom htgt.symm ≫
            Cofan.IsColimit.desc hCof
              fun x ↦ eqToHom (hsrc x.down) ≫ t.ι.app ⟨x.down⟩ := by
          rw [h1]

private theorem isColimitDiagram_colimitConeNerve {C : Type (u + 1)} [Category.{u} C]
    {J : Type (u + 1)} [SmallCategory J] {F : J ⥤ C} (s : Cocone F) (hs : IsColimit s) :
    IsColimitDiagram (colimitConeNerve s) := by
  have : PreservesColimitsOfSize.{u + 1, u + 1} (AsSmall.up : C ⥤ AsSmall.{0} C) :=
    inferInstanceAs (PreservesColimitsOfSize.{u + 1, u + 1}
      (AsSmall.equiv : C ≌ AsSmall.{0} C).functor)
  exact (isColimitDiagram_comp_iff_of_categoricalEquivalences
    (MorphismProperty.of_isIso SSet.categoricalEquivalences (Limits.nerveAsSmallIso C).inv) _).2
      ((isColimitDiagram_nerveCoconeDiagram_iff _).2 ⟨isColimitOfPreserves AsSmall.up hs⟩)

/-- Canonical functor `C ⥤ (nerve C).HomotopyCategory`. -/
private def toNerveHo (C : Type (u + 1)) [Category.{u} C] : C ⥤ (cnerve C).HomotopyCategory where
  obj x := hmk (nerveVertex x)
  map f := homMk (nerve.edgeMk f)
  map_id x := by rw [nerve.edgeMk_id]; exact SSet.HomotopyCategory.homMk_id _
  map_comp f g :=
    (SSet.HomotopyCategory.homMk_comp_homMk
      ((nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl).some).symm

/-- `simplicialObjectShape.{u + 1}` is `u`-small and sifted. -/
private theorem smallSiftedShapes_simplicialObjectShape :
    smallSiftedShapes.{u} simplicialObjectShape.{u + 1} := by
  refine ⟨?_, isSifted_op_nerve_asSmall_simplexCategory.of_iso
    PresheafSimplicialResolution.indexIso⟩
  have := ProductPreservingLocalization.small_simplexCategoryNerve_op.{u}
  intro n
  exact small_of_injective (f := PresheafSimplicialResolution.indexIso.inv.app n)
    ((mono_iff_injective _).1 inferInstance)

/-- For any `u`-small `J`, `P_Σ(nerve I)` has `J`-indexed coproducts when `I` has finite
coproducts. -/
private theorem hasColimitsOfShape_productPreservingPresheaves_coproduct
    (I : Type u) [SmallCategory I] [HasFiniteCoproducts I] (J : Type (u + 1)) [Small.{u} J] :
    HigherAlgebra.Limits.HasColimitsOfShape (cnerve (Discrete J))
      (productPreservingPresheaves (cnerve I) : SSet.{u + 1}) :=
  admitsSmallColimits_productPreservingPresheaves (admitsFiniteCoproducts_nerve I)
    (@small_nerve_of_thin (Discrete J) _ _
      (small_of_injective (f := Discrete.as) fun _ _ h ↦ Discrete.ext h))

/-- For `I` with finite coproducts, `P_Σ(nerve I)` has geometric realizations. -/
private theorem hasColimitsOfShape_productPreservingPresheaves_realization
    (I : Type u) [SmallCategory I] [HasFiniteCoproducts I] :
    HigherAlgebra.Limits.HasColimitsOfShape simplicialObjectShape.{u + 1}
      (productPreservingPresheaves (cnerve I) : SSet.{u + 1}) :=
  admitsSmallColimits_productPreservingPresheaves (admitsFiniteCoproducts_nerve I)
    smallSiftedShapes_simplicialObjectShape.1

end Helpers

section BaseComparison

variable (A : Type u) [SmallCategory A] [Abelian A] [EnoughProjectives A]

private abbrev Aproj := (isProjective A).FullSubcategory
private abbrev PresheafProj := (isProjective (ProductPreservingPresheaves A)).FullSubcategory
private abbrev ProdPres := (productPreservingPresheaves (cnerve (Aproj A)) : SSet.{u + 1})

/-- The comparison functor from the nerve of projective objects of `ProductPreservingPresheaves A`
into `P_Σ(N(Aproj))`. -/
private def ψ₀ : cnerve (PresheafProj A) ⟶ ProdPres A :=
  CategoryTheory.nerveMap (projectiveToInd A) ≫ nerveIndToProductPreserving (Aproj A)

private theorem isFullyFaithful_ψ₀ : SimplicialMap.IsFullyFaithful (ψ₀ A) := by
  let : (ProdPres A).Quasicategory := fullSubcategory_quasicategory _
  let F' : AsSmall.{0} (PresheafProj A) ⥤ AsSmall.{0} (Ind (Aproj A)) :=
    AsSmall.down ⋙ projectiveToInd A ⋙ AsSmall.up
  have hF'ff : F'.FullyFaithful :=
    (AsSmall.equiv (C := PresheafProj A)).symm.fullyFaithfulFunctor.comp
      ((fullyFaithful_projectiveToInd A).comp
        (AsSmall.equiv (C := Ind (Aproj A))).fullyFaithfulFunctor)
  have hF' : SimplicialMap.IsFullyFaithful (CategoryTheory.nerveMap F') :=
    HigherToposTheory.isFullyFaithful_nerveMap_iff.2 ⟨hF'ff.full, hF'ff.faithful⟩
  have h1 : SimplicialMap.IsFullyFaithful (CategoryTheory.nerveMap (projectiveToInd A)) := by
    have heq : CategoryTheory.nerveMap (projectiveToInd A) =
        (Limits.nerveAsSmallIso (PresheafProj A)).hom ≫ CategoryTheory.nerveMap F' ≫
          (Limits.nerveAsSmallIso (Ind (Aproj A))).inv := rfl
    rw [heq]
    have hIso1 : SimplicialMap.IsFullyFaithful (Limits.nerveAsSmallIso (PresheafProj A)).hom :=
      ((SimplicialMap.isGeometricEquivalence_iff _).1
        (SimplicialMap.IsCategoricalEquivalence.of_isIso _)).1
    have hIso2 : SimplicialMap.IsFullyFaithful (Limits.nerveAsSmallIso (Ind (Aproj A))).inv :=
      ((SimplicialMap.isGeometricEquivalence_iff _).1
        (SimplicialMap.IsCategoricalEquivalence.of_isIso _)).1
    exact SimplicialMap.IsFullyFaithful.comp hIso1 (SimplicialMap.IsFullyFaithful.comp hF' hIso2)
  exact SimplicialMap.IsFullyFaithful.comp h1
    (isFullyFaithful_nerveIndToProductPreserving (Aproj A))

private theorem areHomotopic_representableProjective_comp_ψ₀ :
    AreHomotopic (uliftNerveMap (representableProjective A) ≫ ψ₀ A)
      (productPreservingYoneda (cnerve (Aproj A))) := by
  let : (ProdPres A).Quasicategory := fullSubcategory_quasicategory _
  have h1 : uliftNerveMap (representableProjective A) ≫ ψ₀ A =
      uliftNerveMap (representableProjective A ⋙ projectiveToInd A) ≫
        nerveIndToProductPreserving (Aproj A) := by
    rw [ψ₀, ← Category.assoc, ← uliftNerveMap_comp]
  rw [h1]
  exact ((areHomotopic_uliftNerveMap_of_iso
    (representableProjectiveCompProjectiveToIndIso A)).comp_right
    (nerveIndToProductPreserving (Aproj A))).trans
      (areHomotopic_uliftNerveMap_indYoneda_comp (Aproj A))

/-- `mapHomotopyCategory (ψ₀ A)` sends a `u`-small coproduct of representables to a coproduct. -/
private theorem isColimit_mapHomotopyCategory_ψ₀_representable (K : Type u) (P : K → Aproj A) :
    have : HasCoproducts.{u} (ProductPreservingPresheaves A) :=
      hasCoproducts_productPreservingPresheaves A
    have : HasCoproducts.{u} (PresheafProj A) := hasCoproducts_isProjective
    Nonempty (IsColimit ((mapHomotopyCategory (ψ₀ A)).mapCocone
      (Cofan.mk (hmk (nerveVertex (∐ fun k : K ↦ (representableProjective A).obj (P k))))
        fun k : K ↦ (toNerveHo (PresheafProj A)).map
          (Sigma.ι (fun k : K ↦ (representableProjective A).obj (P k)) k)))) := by
  have : HasCoproducts.{u} (ProductPreservingPresheaves A) :=
    hasCoproducts_productPreservingPresheaves A
  have : HasCoproducts.{u} (PresheafProj A) := hasCoproducts_isProjective
  let : (ProdPres A).Quasicategory := fullSubcategory_quasicategory _
  let Z : PresheafProj A := ∐ fun k : K ↦ (representableProjective A).obj (P k)
  let F : Discrete (ULift.{u + 1} K) ⥤ PresheafProj A :=
    Discrete.functor fun k ↦ (representableProjective A).obj (P k.down)
  let s : Cocone F :=
    { pt := Z
      ι :=
        { app := fun ⟨k⟩ ↦
            Sigma.ι (fun k : K ↦ (representableProjective A).obj (P k)) k.down
          naturality := fun {i j} h ↦ by
            cases i; cases j; cases Discrete.eq_of_hom h; simp } }
  have hs : IsColimit s :=
    { desc := fun t ↦ Sigma.desc fun k ↦ t.ι.app ⟨ULift.up k⟩
      fac := fun t ⟨⟨k⟩⟩ ↦ Sigma.ι_comp_desc _ k
      uniq := fun t m hm ↦ Sigma.hom_ext _ _ fun k ↦ by
        rw [Sigma.ι_comp_desc]
        exact hm ⟨ULift.up k⟩ }
  let c := colimitConeNerve s
  have hc_diag := colimitConeNerve_diag s
  have hc_apex := colimitConeNerve_apex s
  -- Push `c` along `projectiveToInd A`, then transport its legs to `Ind.yoneda.obj (P k.down)`.
  have htoInd_pres := preservesCoproducts_projectiveToInd A K
  let sInd : Cocone (F ⋙ projectiveToInd A) := (projectiveToInd A).mapCocone s
  have hsInd : IsColimit sInd := by
    let s₀ : Cocone (Discrete.functor fun k : K ↦ (representableProjective A).obj (P k)) :=
      Cofan.mk Z (Sigma.ι fun k : K ↦ (representableProjective A).obj (P k))
    have hs₀ : IsColimit ((projectiveToInd A).mapCocone s₀) :=
      isColimitOfPreserves (projectiveToInd A)
        (coproductIsCoproduct fun k : K ↦ (representableProjective A).obj (P k))
    let liftCoc (t : Cocone (F ⋙ projectiveToInd A)) :
        Cocone ((Discrete.functor fun k : K ↦ (representableProjective A).obj (P k)) ⋙
          projectiveToInd A) :=
      { pt := t.pt
        ι :=
          { app := fun ⟨k⟩ ↦ t.ι.app ⟨ULift.up k⟩
            naturality := fun {i j} h ↦ by
              cases i; cases j; cases Discrete.eq_of_hom h; simp } }
    exact
      { desc := fun t ↦ hs₀.desc (liftCoc t)
        fac := fun t ⟨⟨k⟩⟩ ↦ hs₀.fac (liftCoc t) ⟨k⟩
        uniq := fun t m hm ↦ hs₀.uniq (liftCoc t) m fun ⟨k⟩ ↦ hm ⟨ULift.up k⟩ }
  let eY : F ⋙ projectiveToInd A ≅
      Discrete.functor (fun k : ULift.{u + 1} K ↦ Ind.yoneda.obj (P k.down)) :=
    NatIso.ofComponents
      (fun ⟨k⟩ ↦ (representableProjectiveCompProjectiveToIndIso A).app (P k.down))
      fun {i j} h ↦ by
        cases i; cases j; cases Discrete.eq_of_hom h; simp
  let sY : Cocone (Discrete.functor fun k : ULift.{u + 1} K ↦ Ind.yoneda.obj (P k.down)) :=
    { pt := (projectiveToInd A).obj Z
      ι := eY.inv ≫ sInd.ι }
  have hsY : IsColimit sY := (IsColimit.precomposeInvEquiv eY sInd).2 hsInd
  let cY := colimitConeNerve sY
  have hcY_diag := colimitConeNerve_diag sY
  have hcY_col := isColimitDiagram_colimitConeNerve sY hsY
  have hcY_base (k : ULift.{u + 1} K) :
      (colimitConeDiagram cY).app (op ⦋0⦌) (discreteVertex k) =
        nerveVertex (Ind.yoneda.obj (P k.down)) := by
    change (simplicialRightConeDiagram.app _ ≫ cY).app (op ⦋0⦌) (discreteVertex k) = _
    rw [hcY_diag]
    exact ComposableArrows.ext₀ rfl
  have hcY_ψ : IsColimitDiagram (cY ≫ nerveIndToProductPreserving (Aproj A)) :=
    isColimitDiagram_coproduct_nerveIndToProductPreserving (Aproj A) P cY hcY_base
      (IsCoproductDiagram.nonempty_isColimit_cofan hcY_col)
  have hbase_hom : AreHomotopic
      (simplicialRightConeDiagram.app _ ≫ c ≫ CategoryTheory.nerveMap (projectiveToInd A))
      (simplicialRightConeDiagram.app _ ≫ cY) := by
    rw [← Category.assoc, hc_diag, hcY_diag]
    let upInd : Ind (Aproj A) ⥤ AsSmall.{0} (Ind (Aproj A)) := AsSmall.up
    have hcomp : nerveMapLS F ≫ CategoryTheory.nerveMap (projectiveToInd A) =
        CategoryTheory.nerveMap ((F ⋙ projectiveToInd A) ⋙ upInd) ≫
          (Limits.nerveAsSmallIso (Ind (Aproj A))).inv := rfl
    rw [hcomp]
    let eY' : (F ⋙ projectiveToInd A) ⋙ upInd ≅
        Discrete.functor (fun k : ULift.{u + 1} K ↦ Ind.yoneda.obj (P k.down)) ⋙ upInd :=
      Functor.isoWhiskerRight eY upInd
    have h1 := HigherToposTheory.areHomotopic_nerveMap_of_iso eY'
    exact h1.comp_right (Limits.nerveAsSmallIso (Ind (Aproj A))).inv
  have hc_ψ : IsColimitDiagram (c ≫ ψ₀ A) := by
    have h1 : IsColimitDiagram (c ≫ CategoryTheory.nerveMap (projectiveToInd A)) := by
      have heq : c ≫ CategoryTheory.nerveMap (projectiveToInd A) =
          nerveCoconeDiagram ((AsSmall.up : Ind (Aproj A) ⥤ AsSmall.{0} (Ind (Aproj A))).mapCocone
            sInd) ≫ (Limits.nerveAsSmallIso (Ind (Aproj A))).inv := by
        dsimp only [c, colimitConeNerve]
        rw [Category.assoc]
        let F' : AsSmall.{0} (PresheafProj A) ⥤ AsSmall.{0} (Ind (Aproj A)) :=
          AsSmall.down ⋙ projectiveToInd A ⋙ AsSmall.up
        have hnat :
            (Limits.nerveAsSmallIso (PresheafProj A)).inv ≫
              CategoryTheory.nerveMap (projectiveToInd A) =
            CategoryTheory.nerveMap F' ≫ (Limits.nerveAsSmallIso (Ind (Aproj A))).inv := rfl
        rw [hnat, ← Category.assoc]
        congr 1
        exact WeakExponentialLimit.nerveCoconeDiagram_comp_nerveMap
          ((AsSmall.up : PresheafProj A ⥤ AsSmall.{0} (PresheafProj A)).mapCocone s) F'
      rw [heq]
      have : PreservesColimitsOfSize.{u + 1, u + 1}
          (AsSmall.up : Ind (Aproj A) ⥤ AsSmall.{0} (Ind (Aproj A))) :=
        inferInstanceAs (PreservesColimitsOfSize.{u + 1, u + 1}
          (AsSmall.equiv : Ind (Aproj A) ≌ AsSmall.{0} (Ind (Aproj A))).functor)
      exact (isColimitDiagram_comp_iff_of_categoricalEquivalences
        (MorphismProperty.of_isIso SSet.categoricalEquivalences
          (Limits.nerveAsSmallIso (Ind (Aproj A))).inv) _).2
            ((isColimitDiagram_nerveCoconeDiagram_iff _).2
              ⟨isColimitOfPreserves AsSmall.up hsInd⟩)
    exact (h1.comp_iff_of_areHomotopic_base hcY_col hbase_hom
      (nerveIndToProductPreserving (Aproj A))).2 hcY_ψ
  -- Extract the homotopy category cofan from `IsCoproductDiagram.nonempty_isColimit_cofan hc_ψ`.
  obtain ⟨hCof⟩ := IsCoproductDiagram.nonempty_isColimit_cofan hc_ψ
  -- Reindex from `ULift.{u + 1} K` to `K` and identify legs with `mapHomotopyCategory (ψ₀ A)`.
  have hleg (k : K) :
      (colimitConeLeg (c ≫ ψ₀ A) (discreteVertex (ULift.up k))).edge =
        ((ψ₀ A).app (op ⦋1⦌)) (ComposableArrows.mk₁
          (Sigma.ι (fun k : K ↦ (representableProjective A).obj (P k)) k)) :=
    colimitConeLeg_colimitConeNerve_comp s (ψ₀ A) ⟨ULift.up k⟩
  have hsrc (k : K) :
      (colimitConeDiagram (c ≫ ψ₀ A)).app (op ⦋0⦌) (discreteVertex (ULift.up k)) =
        (ψ₀ A).app (op ⦋0⦌) (nerveVertex ((representableProjective A).obj (P k))) := by
    change (simplicialRightConeDiagram.app _ ≫ c ≫ ψ₀ A).app (op ⦋0⦌)
      (discreteVertex (ULift.up k)) = _
    rw [← Category.assoc, hc_diag]
    exact congrArg ((ψ₀ A).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  have htgt : colimitConeApex (c ≫ ψ₀ A) = (ψ₀ A).app (op ⦋0⦌) (nerveVertex Z) :=
    (SSet.yonedaEquiv_comp (simplicialJoinInr _ _ ≫ c) (ψ₀ A)).symm.trans
      (congrArg ((ψ₀ A).app (op ⦋0⦌)) hc_apex)
  have hof (k : K) : homMk (colimitConeLeg (c ≫ ψ₀ A) (discreteVertex (ULift.up k))) =
      eqToHom (congrArg hmk (hsrc k)) ≫
        (mapHomotopyCategory (ψ₀ A)).map ((toNerveHo (PresheafProj A)).map
          (Sigma.ι (fun k : K ↦ (representableProjective A).obj (P k)) k)) ≫
        eqToHom (congrArg hmk htgt.symm) := by
    change _ = _ ≫ (mapHomotopyCategory (ψ₀ A)).map
      (homMk (nerve.edgeMk
        (Sigma.ι (fun k : K ↦ (representableProjective A).obj (P k)) k))) ≫ _
    rw [SSet.mapHomotopyCategory_map_homMk (ψ₀ A)]
    exact homMk_eq_of_edge_eq _ _ (hsrc k) htgt (hleg k)
  exact ⟨isColimit_reindex_ulift_cofan hCof _ (fun k ↦ congrArg hmk (hsrc k))
    (congrArg hmk htgt) hof⟩

/-- `ψ₀ A` preserves coproducts indexed by any `u`-small type `J : Type (u + 1)`. -/
private theorem preservesCoproducts_ψ₀ (J : Type (u + 1)) [Small.{u} J] :
    HigherAlgebra.Limits.PreservesColimitsOfShape (cnerve (Discrete J)) (ψ₀ A) := by
  have : HasCoproducts.{u} (ProductPreservingPresheaves A) :=
    hasCoproducts_productPreservingPresheaves A
  have : HasCoproducts.{u} (PresheafProj A) := hasCoproducts_isProjective
  let : (ProdPres A).Quasicategory := fullSubcategory_quasicategory _
  have hProdPres : HigherAlgebra.Limits.HasColimitsOfShape (cnerve (Discrete J)) (ProdPres A) :=
    hasColimitsOfShape_productPreservingPresheaves_coproduct (Aproj A) J
  -- Show `mapHomotopyCategory (ψ₀ A)` preserves `Discrete J`-colimits via `Shrink.{u} J`.
  have : CategoryTheory.Limits.PreservesColimitsOfShape (Discrete J)
      (mapHomotopyCategory (ψ₀ A)) := by
    let Φ : PresheafProj A ⥤ (ProdPres A).HomotopyCategory :=
      toNerveHo (PresheafProj A) ⋙ mapHomotopyCategory (ψ₀ A)
    let J₀ : Type u := Shrink.{u} J
    have hΦ_pres₀ : CategoryTheory.Limits.PreservesColimitsOfShape (Discrete J₀) Φ := by
      refine ⟨fun {D} ↦ ?_⟩
      let Q : J₀ → PresheafProj A := fun j ↦ D.obj ⟨j⟩
      have hQret (j : J₀) : ∃ (I : Type u) (P : I → Aproj A),
          Nonempty (Retract (Q j) (∐ fun i : I ↦ (representableProjective A).obj (P i))) :=
        exists_retract_coproduct_representableProjective A (Q j)
      choose I P hret using hQret
      let ret (j : J₀) :
          Retract (Q j) (∐ fun i : I j ↦ (representableProjective A).obj (P j i)) :=
        (hret j).some
      let Z (j : J₀) : PresheafProj A :=
        ∐ fun i : I j ↦ (representableProjective A).obj (P j i)
      let S : Type u := Σ j : J₀, I j
      let Ps : S → Aproj A := fun s ↦ P s.1 s.2
      let Ztot : PresheafProj A := ∐ fun s : S ↦ (representableProjective A).obj (Ps s)
      let ιZ (j : J₀) : Z j ⟶ Ztot :=
        Sigma.desc fun i : I j ↦
          Sigma.ι (fun s : S ↦ (representableProjective A).obj (Ps s)) ⟨j, i⟩
      have hZ_col : IsColimit (Cofan.mk Ztot ιZ) := by
        refine Cofan.IsColimit.mk (Cofan.mk Ztot ιZ)
          (fun t ↦ Sigma.desc fun s : S ↦
            Sigma.ι (fun i : I s.1 ↦ (representableProjective A).obj (P s.1 i)) s.2 ≫
              t.inj s.1)
          (fun t j ↦ by
            apply Sigma.hom_ext
            intro i
            change Sigma.ι (fun i : I j ↦ (representableProjective A).obj (P j i)) i ≫
              ιZ j ≫ _ = _
            dsimp only [ιZ]
            rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc])
          (fun t m hm ↦ by
            refine Sigma.hom_ext (f := fun s : S ↦ (representableProjective A).obj (Ps s))
              m _ fun s ↦ ?_
            rw [Sigma.ι_comp_desc]
            have hj := hm s.1
            have h := congrArg
              (Sigma.ι (fun i : I s.1 ↦ (representableProjective A).obj (P s.1 i)) s.2 ≫ ·) hj
            change (Sigma.ι (fun i : I s.1 ↦
              (representableProjective A).obj (P s.1 i)) s.2 ≫ ιZ s.1) ≫ m = _ at h
            dsimp only [ιZ] at h
            rwa [Sigma.ι_comp_desc] at h)
      let hStot := (isColimit_mapHomotopyCategory_ψ₀_representable A S Ps).some
      let hZj (j : J₀) := (isColimit_mapHomotopyCategory_ψ₀_representable A (I j) (P j)).some
      have hΦZ_col : IsColimit (Φ.mapCocone (Cofan.mk Ztot ιZ)) := by
        let descTot (t : Cocone (Discrete.functor Z ⋙ Φ)) : Φ.obj Ztot ⟶ t.pt :=
          hStot.desc
            { pt := t.pt
              ι :=
                { app := fun ⟨s⟩ ↦
                    Φ.map (Sigma.ι (fun i : I s.1 ↦
                      (representableProjective A).obj (P s.1 i)) s.2) ≫
                      t.ι.app ⟨s.1⟩
                  naturality := fun {a b} h ↦ by
                    cases a; cases b; cases Discrete.eq_of_hom h; simp } }
        exact
          { desc := descTot
            fac := fun t ⟨j⟩ ↦ by
              refine (hZj j).hom_ext fun ⟨i⟩ ↦ ?_
              change Φ.map (Sigma.ι (fun i : I j ↦
                (representableProjective A).obj (P j i)) i) ≫
                Φ.map (ιZ j) ≫ descTot t =
                Φ.map (Sigma.ι (fun i : I j ↦ (representableProjective A).obj (P j i)) i) ≫
                  t.ι.app ⟨j⟩
              rw [← Category.assoc, ← Φ.map_comp]
              dsimp only [ιZ]
              rw [Sigma.ι_comp_desc]
              exact hStot.fac _ ⟨⟨j, i⟩⟩
            uniq := fun t m hm ↦ by
              refine hStot.hom_ext fun ⟨s⟩ ↦ ?_
              change Φ.map (Sigma.ι (fun s : S ↦
                (representableProjective A).obj (Ps s)) s) ≫ m =
                Φ.map (Sigma.ι (fun s : S ↦ (representableProjective A).obj (Ps s)) s) ≫
                  descTot t
              have hfac :
                  Φ.map (Sigma.ι (fun s : S ↦ (representableProjective A).obj (Ps s)) s) ≫
                    descTot t =
                  Φ.map (Sigma.ι (fun i : I s.1 ↦
                    (representableProjective A).obj (P s.1 i)) s.2) ≫
                    t.ι.app ⟨s.1⟩ :=
                hStot.fac _ ⟨s⟩
              rw [hfac]
              have hj : Φ.map (ιZ s.1) ≫ m = t.ι.app ⟨s.1⟩ := hm ⟨s.1⟩
              have h := congrArg (Φ.map (Sigma.ι (fun i : I s.1 ↦
                (representableProjective A).obj (P s.1 i)) s.2) ≫ ·) hj
              rw [← Category.assoc, ← Φ.map_comp] at h
              dsimp only [ιZ] at h
              rwa [Sigma.ι_comp_desc] at h }
      let cQ : Cocone (Discrete.functor Q) := colimit.cocone (Discrete.functor Q)
      have hcQ : IsColimit cQ := colimit.isColimit (Discrete.functor Q)
      let α : Discrete.functor Q ⟶ Discrete.functor Z :=
        Discrete.natTrans fun ⟨j⟩ ↦ (ret j).i
      let β : Discrete.functor Z ⟶ Discrete.functor Q :=
        Discrete.natTrans fun ⟨j⟩ ↦ (ret j).r
      have hαβ : α ≫ β = 𝟙 _ := NatTrans.ext (funext fun ⟨j⟩ ↦ (ret j).retract)
      let iMap : cQ.pt ⟶ Ztot := hcQ.desc (Cofan.mk Ztot fun j ↦ (ret j).i ≫ ιZ j)
      let rMap : Ztot ⟶ cQ.pt :=
        hZ_col.desc (Cofan.mk cQ.pt fun j ↦ (ret j).r ≫ cQ.ι.app ⟨j⟩)
      have hir : iMap ≫ rMap = 𝟙 cQ.pt := by
        refine hcQ.hom_ext fun ⟨j⟩ ↦ ?_
        have h1 : cQ.ι.app ⟨j⟩ ≫ iMap = (ret j).i ≫ ιZ j := hcQ.fac _ ⟨j⟩
        have h2 : ιZ j ≫ rMap = (ret j).r ≫ cQ.ι.app ⟨j⟩ := hZ_col.fac _ ⟨j⟩
        rw [Category.comp_id, ← Category.assoc, h1, Category.assoc, h2, ← Category.assoc,
          (ret j).retract]
        exact Category.id_comp _
      have hΦcQ : IsColimit (Φ.mapCocone cQ) :=
        isColimit_of_retract hΦZ_col
          (Functor.whiskerRight α Φ) (Functor.whiskerRight β Φ)
          (by rw [← Functor.whiskerRight_comp, hαβ]; ext; exact Φ.map_id _)
          (Φ.map iMap) (Φ.map rMap) (by rw [← Φ.map_comp, hir]; exact Φ.map_id _)
          (fun ⟨j⟩ ↦ by
            dsimp only [Functor.mapCocone_ι_app, Functor.whiskerRight_app, α, Cofan.mk_ι_app]
            rw [← Φ.map_comp, ← Φ.map_comp]
            exact congrArg Φ.map (hcQ.fac _ ⟨j⟩))
          (fun ⟨j⟩ ↦ by
            dsimp only [Functor.mapCocone_ι_app, Functor.whiskerRight_app, β, Cofan.mk_ι_app]
            rw [← Φ.map_comp, ← Φ.map_comp]
            exact congrArg Φ.map (hZ_col.fac _ ⟨j⟩))
      let eD : D ≅ Discrete.functor Q := Discrete.natIso fun _ ↦ Iso.refl _
      let cD : Cocone D := (Cocone.precompose eD.hom).obj cQ
      have hcD : IsColimit cD := (IsColimit.precomposeHomEquiv eD cQ).2 hcQ
      refine preservesColimit_of_preserves_colimit_cocone hcD ?_
      have hiso : (Cocone.precompose (Functor.isoWhiskerRight eD Φ).hom).obj (Φ.mapCocone cQ) ≅
          Φ.mapCocone cD :=
        Cocone.ext (Iso.refl _) fun ⟨j⟩ ↦ by
          dsimp [cD, eD]
          rw [Category.comp_id, ← Φ.map_comp]
      exact IsColimit.ofIsoColimit
        ((IsColimit.precomposeHomEquiv (Functor.isoWhiskerRight eD Φ) (Φ.mapCocone cQ)).2 hΦcQ)
        hiso
    have hΦ_pres : CategoryTheory.Limits.PreservesColimitsOfShape (Discrete J) Φ :=
      preservesColimitsOfShape_of_equiv (Discrete.equivalence (equivShrink J).symm) Φ
    -- Transport `PreservesColimitsOfShape` along the equivalence `nerveHomotopyCategoryFunctor`.
    let eN : (cnerve (PresheafProj A)).HomotopyCategory ≌ PresheafProj A :=
      (nerveHomotopyCategoryFunctor (PresheafProj A)).asEquivalence
    have hToInv : toNerveHo (PresheafProj A) ⋙ eN.functor ≅ 𝟭 (PresheafProj A) :=
      NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ by
        change (nerveHomotopyCategoryFunctor (PresheafProj A)).map (homMk (nerve.edgeMk f)) ≫
          𝟙 _ = 𝟙 _ ≫ f
        rw [nerveHomotopyCategoryFunctor_map, nerve.homEquiv_edgeMk, Category.id_comp,
          Category.comp_id]
    have hToIso : toNerveHo (PresheafProj A) ≅ eN.inverse :=
      (Functor.rightUnitor _).symm ≪≫
        Functor.isoWhiskerLeft (toNerveHo (PresheafProj A)) eN.unitIso ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight hToInv eN.inverse ≪≫
        Functor.leftUnitor _
    have hcomp : eN.functor ⋙ Φ ≅ mapHomotopyCategory (ψ₀ A) :=
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight
          (Functor.isoWhiskerLeft eN.functor hToIso ≪≫ eN.unitIso.symm)
          (mapHomotopyCategory (ψ₀ A)) ≪≫
        Functor.leftUnitor _
    exact preservesColimitsOfShape_of_natIso hcomp
  exact preservesColimitsOfShape_discrete_of_homotopyCategory hProdPres

end BaseComparison

section MainEquivalence

variable (A : Type u) [SmallCategory A] [Abelian A] [EnoughProjectives A]
  [Abelian (ProductPreservingPresheaves A)]
  (M : (fullChainComplexDGCategory
    (boundedBelow (isProjective (ProductPreservingPresheaves A)).FullSubcategory)).NerveModel)

/-- Any geometric-realization-preserving extension `ψ` of `ψ₀ A` along the degree-zero inclusion
is fully faithful. -/
private theorem isFullyFaithful_connective_extension
    {j₀ : (cnerve (PresheafProj A) : SSet.{u + 1}) ⟶
      (fullSubcategory M.toSSet M.connective : SSet.{u + 1})}
    (hj : M.IsDegreeZeroInclusion (j₀ ≫ (fullSubcategory M.toSSet M.connective).ι))
    {ψ : (fullSubcategory M.toSSet M.connective : SSet.{u + 1}) ⟶ ProdPres A}
    (hψ_geom : HigherAlgebra.Limits.PreservesColimitsOfShape simplicialObjectShape.{u + 1} ψ)
    (hψ_comp : AreHomotopic (j₀ ≫ ψ) (ψ₀ A)) :
    SimplicialMap.IsFullyFaithful ψ := by
  have : HasCoproducts.{u} (ProductPreservingPresheaves A) :=
    hasCoproducts_productPreservingPresheaves A
  have : EnoughProjectives (ProductPreservingPresheaves A) :=
    enoughProjectives_productPreservingPresheaves A
  have : HasCoproducts.{u} (PresheafProj A) := hasCoproducts_isProjective
  have := isClosedUnderCoproducts_isProjective (B := ProductPreservingPresheaves A) WalkingPair
  have : HasFiniteBiproducts (PresheafProj A) := .of_hasFiniteCoproducts
  have : HasBinaryBiproducts (PresheafProj A) := .of_hasBinaryCoproducts
  have := M.quasicategory
  have hS := M.isStable_of_projective
  let C_conn : SSet.{u + 1} := fullSubcategory M.toSSet M.connective
  let : C_conn.Quasicategory := fullSubcategory_quasicategory _
  let : (ProdPres A).Quasicategory := fullSubcategory_quasicategory _
  have hψ_yoneda : AreHomotopic ((uliftNerveMap (representableProjective A) ≫ j₀) ≫ ψ)
      (productPreservingYoneda (cnerve (Aproj A))) := by
    rw [Category.assoc]
    exact (hψ_comp.comp_left (uliftNerveMap (representableProjective A))).trans
      (areHomotopic_representableProjective_comp_ψ₀ A)
  have hψ_fincop (J : Type (u + 1)) [Finite J] :
      HigherAlgebra.Limits.PreservesColimitsOfShape (cnerve (Discrete J)) ψ :=
    (NerveModel.preservesFiniteCoproducts_iff_restrict_degreeZero hj hψ_geom).2
      (fun J' _ ↦
        have : Small.{u} J' := Countable.toSmall J'
        HigherAlgebra.Limits.PreservesColimitsOfShape.of_areHomotopic
          hψ_comp.symm (preservesCoproducts_ψ₀ A J')) J
  have hConn_fincop (J : Type (u + 1)) [Finite J] :
      HigherAlgebra.Limits.HasColimitsOfShape (cnerve (Discrete J)) C_conn := by
    have : Small.{u} J := Countable.toSmall J
    let eJ : Discrete J ≌ Discrete (ULift.{u + 1} (Shrink.{u} J)) :=
      Discrete.equivalence ((equivShrink J).trans Equiv.ulift.symm)
    let eN : cnerve (Discrete J) ≅ cnerve (Discrete (ULift.{u + 1} (Shrink.{u} J))) :=
      { hom := CategoryTheory.nerveMap eJ.functor
        inv := CategoryTheory.nerveMap eJ.inverse
        hom_inv_id := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun s ↦
          CategoryTheory.Functor.ext
            (fun i ↦ Discrete.ext ((equivShrink J).symm_apply_apply (s.obj i).as))
            (fun _ _ _ ↦ Subsingleton.elim _ _))
        inv_hom_id := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun s ↦
          CategoryTheory.Functor.ext
            (fun i ↦ Discrete.ext
              (ULift.ext ((equivShrink J).apply_symm_apply (s.obj i).as.down)))
            (fun _ _ _ ↦ Subsingleton.elim _ _)) }
    have : IsIso eN.hom := Iso.isIso_hom eN
    intro p
    obtain ⟨c, hc, hcol⟩ :=
      hasColimitsOfShape_connective_coproduct (M := M) (Shrink.{u} J) (eN.inv ≫ p)
    refine ⟨simplicialRightConeFunctor.map eN.hom ≫ c, ?_,
      (isCofinal_of_isIso eN.hom).isColimitDiagram_reindex_iff c |>.2 hcol⟩
    change simplicialJoinInl _ _ ≫ simplicialJoinBifunctor.map (eN.hom ×ₘ 𝟙 Δ[0]) ≫ c = p
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, hc, ← Category.assoc,
      Iso.hom_inv_id, Category.id_comp]
  have hψ_pushout : HigherAlgebra.Limits.PreservesColimitsOfShape (Λ[2, 0] : SSet.{u + 1}) ψ :=
    preservesColimitsOfShape_of_finite ψ hConn_fincop hψ_fincop hψ_geom (Λ[2, 0] : SSet.{u + 1})
  have hj₀_ff : SimplicialMap.IsFullyFaithful j₀ :=
    (NerveModel.IsDegreeZeroInclusion.isFullyFaithful hj).of_comp
      (isFullyFaithful_fullSubcategory_ι M.connective)
  have hj₀ψ_ff : SimplicialMap.IsFullyFaithful (j₀ ≫ ψ) :=
    (isFullyFaithful_ψ₀ A).of_areHomotopic hψ_comp.symm
  have hStage0 (s t : (cnerve (PresheafProj A)) _⦋0⦌) :
      W (mapR ψ (j₀.app (op ⦋0⦌) s) (j₀.app (op ⦋0⦌) t)) := by
    have h1 := simplicialGeometricWeakEquivalences_of_homotopyInverse
      ((SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap
        j₀).1 hj₀_ff s t)
    have h2 := simplicialGeometricWeakEquivalences_of_homotopyInverse
      ((SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap
        (j₀ ≫ ψ)).1 hj₀ψ_ff s t)
    rw [LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp] at h2
    exact (geometric_iff_of_square (b := 𝟙 _) (Category.comp_id _) h1
      (simplicialGeometricWeakEquivalences.id_mem _)).1 h2
  have hGen : IsGeneratedUnderColimits (fun K : SSet.{u + 1} ↦ K = simplicialObjectShape.{u + 1})
      j₀ := isGeneratedUnderColimits_simplicialObjectShape_degreeZero hj
  -- Stage 1: `mapR ψ (j₀ (representableProjective P)) y` is a geometric equivalence.
  have hStage1 (P : Aproj A) (y : C_conn _⦋0⦌) :
      W (mapR ψ (j₀.app (op ⦋0⦌) (nerveVertex ((representableProjective A).obj P))) y) := by
    let p₀ : (cnerve (PresheafProj A)) _⦋0⦌ := nerveVertex ((representableProjective A).obj P)
    have hCp_conn : CorepresentedPreservesColimits
        (fun K : SSet.{u + 1} ↦ K = simplicialObjectShape.{u + 1})
        (j₀.app (op ⦋0⦌) p₀) := by
      rintro K rfl q hq
      refine (isColimitDiagram_compactTestCone_comp_iff
        (isFullyFaithful_fullSubcategory_ι M.connective) (j₀.app (op ⦋0⦌) p₀) q).1 ?_
      have hqι : IsColimitDiagram (q ≫ (fullSubcategory M.toSSet M.connective).ι) :=
        (IsTStructure.isTruncationPair_left hS
          M.isTStructure_of_projective).preservesColimitsOfShape_left_ι hS q hq
      exact M.isTStructure_of_projective.isColimitDiagram_compactTestCone hS
        (NerveModel.IsDegreeZeroInclusion.subsingleton_hom hj p₀)
        PresheafSimplicialResolution.indexIso hqι
        fun v ↦ (mem_fullSubcategory_obj_zero _ _).1 (q.app (op ⦋0⦌) v).2
    have hCp_ProdPres : CorepresentedPreservesColimits
        (fun K : SSet.{u + 1} ↦ K = simplicialObjectShape.{u + 1})
        (ψ.app (op ⦋0⦌) (j₀.app (op ⦋0⦌) p₀)) := by
      have hY : CorepresentedPreservesColimits smallSiftedShapes.{u}
          ((productPreservingYoneda (cnerve (Aproj A))).app (op ⦋0⦌)
            (ULift.up (nerveVertex P))) :=
        corepresentedPreservesColimits_productPreservingYoneda (ULift.up (nerveVertex P))
      have hY' : CorepresentedPreservesColimits
          (fun K : SSet.{u + 1} ↦ K = simplicialObjectShape.{u + 1})
          ((productPreservingYoneda (cnerve (Aproj A))).app (op ⦋0⦌)
            (ULift.up (nerveVertex P))) :=
        hY.mono fun K (hK : K = simplicialObjectShape.{u + 1}) ↦
          hK ▸ smallSiftedShapes_simplicialObjectShape
      obtain ⟨e⟩ := hψ_yoneda.nonempty_vertex_iso (ULift.up (nerveVertex P))
      have hv : ((uliftNerveMap (representableProjective A) ≫ j₀) ≫ ψ).app (op ⦋0⦌)
          (ULift.up (nerveVertex P)) =
          ψ.app (op ⦋0⦌) (j₀.app (op ⦋0⦌) p₀) := by
        change ψ.app (op ⦋0⦌) (j₀.app (op ⦋0⦌)
          ((uliftNerveMap (representableProjective A)).app (op ⦋0⦌)
            (ULift.up (nerveVertex P)))) = _
        congr 2
        exact ComposableArrows.ext₀ rfl
      rw [hv] at e
      exact hY'.of_retract (Retract.ofIso e)
    refine hGen
      (fun z ↦ W (mapR ψ (j₀.app (op ⦋0⦌) p₀) (SSet.HomotopyCategory.objEquiv z)))
      (fun t ↦ hStage0 p₀ t) (fun K hK q hq hk ↦ ?_) (hmk y)
    have hK' : K = simplicialObjectShape.{u + 1} := hK
    subst hK'
    exact geometric_rightMappingSpaceMap_of_compact_colimit ψ q (j₀.app (op ⦋0⦌) p₀)
      ((fixedSource_colimit_lift_iff _ q).1 (hCp_conn rfl q hq))
      ((fixedSource_colimit_lift_iff _ (q ≫ ψ)).1
        (hCp_ProdPres rfl (q ≫ ψ) (hψ_geom q hq))) hk
  -- Stage 2a: `mapR ψ (j₀ Z) y` for any `u`-small coproduct `Z` of representables (incl. `0`).
  have hStage2a (I : Type u) (P : I → Aproj A) (Z : PresheafProj A)
      (cZ : Cofan fun i : I ↦ (representableProjective A).obj (P i)) (hcZ : IsColimit cZ)
      (hZ : cZ.pt = Z) (y : C_conn _⦋0⦌) :
      W (mapR ψ (j₀.app (op ⦋0⦌) (nerveVertex Z)) y) := by
    subst hZ
    let F : Discrete (ULift.{u + 1} I) ⥤ PresheafProj A :=
      Discrete.functor fun i ↦ (representableProjective A).obj (P i.down)
    let s : Cocone F :=
      { pt := cZ.pt
        ι :=
          { app := fun ⟨i⟩ ↦ cZ.inj i.down
            naturality := fun {i j} h ↦ by
              cases i; cases j; cases Discrete.eq_of_hom h; simp } }
    have hs : IsColimit s :=
      { desc := fun t ↦ Cofan.IsColimit.desc hcZ fun i ↦ t.ι.app ⟨ULift.up i⟩
        fac := fun t ⟨⟨i⟩⟩ ↦ Cofan.IsColimit.fac hcZ _ i
        uniq := fun t m hm ↦ Cofan.IsColimit.hom_ext hcZ m _ fun i ↦
          (hm ⟨ULift.up i⟩).trans
            (Cofan.IsColimit.fac hcZ (fun i ↦ t.ι.app ⟨ULift.up i⟩) i).symm }
    let c := colimitConeNerve s
    have hc_diag := colimitConeNerve_diag s
    have hc_apex := colimitConeNerve_apex s
    have hc_col := isColimitDiagram_colimitConeNerve s hs
    have hcj₀ : IsColimitDiagram (c ≫ j₀) := preservesCoproducts_degreeZero hj I c hc_col
    have hcj₀ψ : IsColimitDiagram ((c ≫ j₀) ≫ ψ) := by
      rw [Category.assoc]
      exact HigherAlgebra.Limits.PreservesColimitsOfShape.of_areHomotopic
        hψ_comp.symm (preservesCoproducts_ψ₀ A (ULift.{u + 1} I)) c hc_col
    have hapex : colimitConeApex (c ≫ j₀) = j₀.app (op ⦋0⦌) (nerveVertex cZ.pt) :=
      (SSet.yonedaEquiv_comp (simplicialJoinInr _ _ ≫ c) j₀).symm.trans
        (congrArg (j₀.app (op ⦋0⦌)) hc_apex)
    rw [← hapex]
    refine geometric_rightMappingSpaceMap_of_colimit ψ (c ≫ j₀) y hcj₀ hcj₀ψ fun k ↦ ?_
    have hk : (simplicialRightConeDiagram.app _ ≫ c ≫ j₀).app (op ⦋0⦌) k =
        j₀.app (op ⦋0⦌) (nerveVertex
          ((representableProjective A).obj (P (k.obj 0).as.down))) := by
      rw [← Category.assoc, hc_diag]
      exact congrArg (j₀.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
    rw [hk]
    exact hStage1 (P (k.obj 0).as.down) y
  -- Stage 2b: `mapR ψ (j₀ Q) y` for every `Q : PresheafProj A` and `y`.
  have hStage2b (Q : PresheafProj A) (y : C_conn _⦋0⦌) :
      W (mapR ψ (j₀.app (op ⦋0⦌) (nerveVertex Q)) y) := by
    obtain ⟨I, P, ⟨e⟩⟩ := exists_eilenbergSwindle_representableProjective A Q
    let Wobj : PresheafProj A := ∐ fun i : I ↦ (representableProjective A).obj (P i)
    obtain ⟨q, hq_col, hq_apex, hq_vert⟩ := exists_splitCofiber_pushout_degreeZero hj Q Wobj e
    rw [← hq_apex]
    refine geometric_rightMappingSpaceMap_of_colimit ψ q y hq_col
      (hψ_pushout q hq_col) fun k ↦ ?_
    rcases hq_vert k with hk | hk
    · rw [hk]
      exact hStage2a I P Wobj
        (Cofan.mk Wobj (Sigma.ι fun i : I ↦ (representableProjective A).obj (P i)))
        (coproductIsCoproduct _) rfl y
    · rw [hk]
      let c0 : Cofan (fun i : PEmpty.{u + 1} ↦ (representableProjective A).obj (PEmpty.elim i)) :=
        Cofan.mk (0 : PresheafProj A) fun i : PEmpty.{u + 1} ↦ PEmpty.elim i
      have hc0 : IsColimit c0 :=
        Cofan.IsColimit.mk c0 (fun _ ↦ 0) (fun _ i ↦ PEmpty.elim i)
          (fun _ _ _ ↦ (isZero_zero (PresheafProj A)).eq_of_src _ _)
      exact hStage2a PEmpty.{u + 1} PEmpty.elim 0 c0 hc0 rfl y
  -- Stage 3: `mapR ψ x y` for all `x, y : C_conn _⦋0⦌`.
  refine (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap
    ψ).2 fun x y ↦ ?_
  let := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
  let := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex
    (ψ.app (op ⦋0⦌) x) (ψ.app (op ⦋0⦌) y)
  refine (geometric_iff_homotopyInverse _).1 ?_
  refine hGen (fun z ↦ W (mapR ψ (SSet.HomotopyCategory.objEquiv z) y))
    (fun s ↦ ?_) (fun K hK q hq hk ↦ ?_) (hmk x)
  · have hs : s = nerveVertex (s.obj 0) := ComposableArrows.ext₀ rfl
    rw [hs]
    exact hStage2b (s.obj 0) y
  · have hK' : K = simplicialObjectShape.{u + 1} := hK
    subst hK'
    exact geometric_rightMappingSpaceMap_of_colimit ψ q y hq (hψ_geom q hq) hk

/-- A fully faithful extension `ψ` of `ψ₀ A` preserving geometric realizations is essentially
surjective onto `P_Σ(N(Aproj))`. -/
private theorem essSurj_connective_extension
    {j₀ : (cnerve (PresheafProj A) : SSet.{u + 1}) ⟶
      (fullSubcategory M.toSSet M.connective : SSet.{u + 1})}
    {ψ : (fullSubcategory M.toSSet M.connective : SSet.{u + 1}) ⟶ ProdPres A}
    (hψ_geom : HigherAlgebra.Limits.PreservesColimitsOfShape simplicialObjectShape.{u + 1} ψ)
    (hψ_comp : AreHomotopic (j₀ ≫ ψ) (ψ₀ A))
    (hψ_ff : SimplicialMap.IsFullyFaithful ψ) :
    (mapHomotopyCategory ψ).EssSurj := by
  have : HasCoproducts.{u} (ProductPreservingPresheaves A) :=
    hasCoproducts_productPreservingPresheaves A
  have : EnoughProjectives (ProductPreservingPresheaves A) :=
    enoughProjectives_productPreservingPresheaves A
  have : HasCoproducts.{u} (PresheafProj A) := hasCoproducts_isProjective
  have := M.quasicategory
  have hS := M.isStable_of_projective
  let C_conn : SSet.{u + 1} := fullSubcategory M.toSSet M.connective
  let : C_conn.Quasicategory := fullSubcategory_quasicategory _
  let : (ProdPres A).Quasicategory := fullSubcategory_quasicategory _
  let : (printedPresheaves (cnerve (Aproj A))).Quasicategory := quasicategory_ihom _ _
  have hConn_geom : HigherAlgebra.Limits.HasColimitsOfShape simplicialObjectShape.{u + 1} C_conn :=
    IsTStructure.hasColimitsOfShape_simplicialObjectShape_left hS M.isTStructure_of_projective
      M.isLeftComplete_coconnective
  have hψ_yoneda : AreHomotopic ((uliftNerveMap (representableProjective A) ≫ j₀) ≫ ψ)
      (productPreservingYoneda (cnerve (Aproj A))) := by
    rw [Category.assoc]
    exact (hψ_comp.comp_left (uliftNerveMap (representableProjective A))).trans
      (areHomotopic_representableProjective_comp_ψ₀ A)
  obtain ⟨L, hL⟩ := isReflectiveSubcategory_productPreservingPresheafObjects
    (admitsFiniteCoproducts_nerve (Aproj A))
  have hιL : AreHomotopic (printedYonedaEmbedding (cnerve (Aproj A)) ≫ L)
      (productPreservingYoneda (cnerve (Aproj A))) := by
    have := (areHomotopic_ι_comp_reflector hL).comp_left
      (productPreservingYoneda (cnerve (Aproj A)))
    rwa [Category.comp_id, ← Category.assoc, productPreservingYoneda_ι] at this
  refine ⟨fun y ↦ ?_⟩
  induction y using SSet.HomotopyCategory.rec with | mk y₀ =>
  obtain ⟨r⟩ := PresheafSimplicialResolution.exists_printedPresheaf_simplicialResolution
    (cnerve (Aproj A)) y₀.1
  let q : simplicialRightCone simplicialObjectShape.{u + 1} ⟶ ProdPres A :=
    simplicialRightConeFunctor.map PresheafSimplicialResolution.indexIso.inv ≫ r.cone ≫ L
  have hq_col : IsColimitDiagram q :=
    ((isCofinal_of_isIso PresheafSimplicialResolution.indexIso.inv).isColimitDiagram_reindex_iff
      (r.cone ≫ L)).2 (hL.isColimitDiagram_comp r.cone r.isColimit)
  have hq_apex : colimitConeApex q = L.app (op ⦋0⦌) y₀.1 := by
    have hp : simplicialRightConePoint.app simplicialObjectShape.{u + 1} ≫
        simplicialRightConeFunctor.map PresheafSimplicialResolution.indexIso.inv =
        simplicialRightConePoint.app (simplexCategoryNerve.{u + 1}).op :=
      (simplicialRightConePoint.naturality _).symm.trans (Category.id_comp _)
    change SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫ q) = _
    dsimp only [q]
    rw [← Category.assoc, hp, ← Category.assoc, r.apex, SSet.const_comp, SSet.yonedaEquiv_const]
  have hq_vert (k : simplicialObjectShape.{u + 1} _⦋0⦌) :
      (mapHomotopyCategory ψ).essImage
        (hmk ((simplicialJoinInl _ _ ≫ q).app (op ⦋0⦌) k)) := by
    let n : ℕ := (AsSmall.down.obj (k.obj 0)).unop.len
    have hk : k = nerveVertex (PresheafSimplicialResolution.degree n) := by
      refine ComposableArrows.ext₀ ?_
      change k.obj 0 = AsSmall.up.obj (op ⦋(AsSmall.down.obj (k.obj 0)).unop.len⦌)
      rcases k.obj 0 with ⟨⟨⟨m⟩⟩⟩
      rfl
    have hvk : (simplicialJoinInl _ _ ≫ q).app (op ⦋0⦌) k =
        L.app (op ⦋0⦌) ((simplicialRightConeDiagram.app _ ≫ r.cone).app (op ⦋0⦌)
          (PresheafSimplicialResolution.degreeVertex n)) := by
      have hn : simplicialRightConeDiagram.app simplicialObjectShape.{u + 1} ≫
          simplicialRightConeFunctor.map PresheafSimplicialResolution.indexIso.inv =
          PresheafSimplicialResolution.indexIso.inv ≫ simplicialRightConeDiagram.app _ :=
        (simplicialRightConeDiagram.naturality _).symm
      change (simplicialRightConeDiagram.app _ ≫ q).app (op ⦋0⦌) k = _
      dsimp only [q]
      rw [← Category.assoc, hn, Category.assoc, ← Category.assoc]
      rw [hk]
      rfl
    rw [hvk]
    obtain ⟨I, hI, a, c, hc_diag, hc_apex, hc_col⟩ := r.degreeCoproduct n
    let := hI
    let I₀ : Type u := Shrink.{u} I
    let eI : I ≃ I₀ := equivShrink I
    let P : I₀ → Aproj A :=
      fun j ↦ (a.app (op ⦋0⦌) (discreteVertex (eI.symm j))).down.obj 0
    let F₀ : Discrete I₀ ⥤ PresheafProj A :=
      Discrete.functor fun j ↦ (representableProjective A).obj (P j)
    let F : Discrete I ⥤ PresheafProj A :=
      Discrete.functor fun i ↦
        (representableProjective A).obj ((a.app (op ⦋0⦌) (discreteVertex i)).down.obj 0)
    let eF : F ≅ (Discrete.equivalence eI).functor ⋙ F₀ :=
      Discrete.natIso fun ⟨i⟩ ↦ eqToIso (congrArg
        (fun x ↦
          (representableProjective A).obj ((a.app (op ⦋0⦌) (discreteVertex x)).down.obj 0))
        (eI.symm_apply_apply i).symm)
    let s₀ : Cocone F₀ := colimit.cocone F₀
    let sZ : Cocone F :=
      (Cocone.precompose eF.hom).obj (s₀.whisker (Discrete.equivalence eI).functor)
    have hsZ : IsColimit sZ :=
      (IsColimit.precomposeHomEquiv eF _).2
        (IsColimit.whiskerEquivalence (colimit.isColimit F₀) (Discrete.equivalence eI))
    let cZ := colimitConeNerve sZ
    have hcZ_diag := colimitConeNerve_diag sZ
    have hcZ_apex := colimitConeNerve_apex sZ
    have hcZ_col := isColimitDiagram_colimitConeNerve sZ hsZ
    have hcZ_ψ : IsColimitDiagram (cZ ≫ j₀ ≫ ψ) :=
      HigherAlgebra.Limits.PreservesColimitsOfShape.of_areHomotopic
        hψ_comp.symm (preservesCoproducts_ψ₀ A I) cZ hcZ_col
    have hcL : IsColimitDiagram (c ≫ L) := hL.isColimitDiagram_comp c hc_col
    have hbase_eq : simplicialRightConeDiagram.app _ ≫ cZ =
        a ≫ uliftNerveMap (representableProjective A) := by
      rw [hcZ_diag]
      refine (ProductPreservingLocalization.isConstant_nerve_discrete I).hom_ext fun w ↦ ?_
      have hw : discreteVertex (w.obj 0).as = w :=
        CategoryTheory.Functor.ext
          (fun i ↦ congrArg w.obj (Subsingleton.elim (α := Fin 1) 0 i))
          (fun _ _ _ ↦ Subsingleton.elim _ _)
      rw [← hw]
      exact ComposableArrows.ext₀ rfl
    have hbase_hom : AreHomotopic (simplicialRightConeDiagram.app _ ≫ cZ ≫ j₀ ≫ ψ)
        (simplicialRightConeDiagram.app _ ≫ c ≫ L) := by
      have hL_eq : simplicialRightConeDiagram.app _ ≫ cZ ≫ j₀ ≫ ψ =
          a ≫ (uliftNerveMap (representableProjective A) ≫ j₀) ≫ ψ := by
        rw [← Category.assoc, ← Category.assoc, hbase_eq]
        simp only [Category.assoc]
      have hR_eq : simplicialRightConeDiagram.app _ ≫ c ≫ L =
          a ≫ printedYonedaEmbedding (cnerve (Aproj A)) ≫ L := by
        rw [← Category.assoc, hc_diag, Category.assoc]
      rw [hL_eq, hR_eq]
      exact (hψ_yoneda.comp_left a).trans (hιL.symm.comp_left a)
    obtain ⟨eApex⟩ := hcZ_ψ.nonempty_apex_iso hcL hbase_hom
    have haZ : colimitConeApex (cZ ≫ j₀ ≫ ψ) =
        ψ.app (op ⦋0⦌) (j₀.app (op ⦋0⦌) (nerveVertex sZ.pt)) := by
      have h1 : colimitConeApex (cZ ≫ j₀ ≫ ψ) =
          (j₀ ≫ ψ).app (op ⦋0⦌) (colimitConeApex cZ) :=
        (SSet.yonedaEquiv_comp (simplicialJoinInr _ _ ≫ cZ) (j₀ ≫ ψ)).symm
      rw [h1, hcZ_apex]
      rfl
    have haL : colimitConeApex (c ≫ L) =
        L.app (op ⦋0⦌) ((simplicialRightConeDiagram.app _ ≫ r.cone).app (op ⦋0⦌)
          (PresheafSimplicialResolution.degreeVertex n)) := by
      change SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫ c ≫ L) = _
      rw [← Category.assoc, hc_apex, SSet.const_comp, SSet.yonedaEquiv_const]
    refine ⟨hmk (j₀.app (op ⦋0⦌) (nerveVertex sZ.pt)), ⟨?_⟩⟩
    exact eqToIso (congrArg hmk haZ.symm) ≪≫ eApex ≪≫ eqToIso (congrArg hmk haL)
  have hEssApex := hψ_ff.mem_essImage_of_isColimitDiagram hConn_geom hψ_geom q hq_col hq_vert
  obtain ⟨eFix⟩ := (areHomotopic_ι_comp_reflector hL).nonempty_vertex_iso y₀
  have hApexEq : SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ q) =
      ((productPreservingPresheaves (cnerve (Aproj A))).ι ≫ L).app (op ⦋0⦌) y₀ := hq_apex
  obtain ⟨x, ⟨hx⟩⟩ := hEssApex
  exact ⟨x, ⟨hx ≪≫ eqToIso (congrArg hmk hApexEq) ≪≫ eFix⟩⟩

/-- **Main equivalence theorem.** Let `A` be a small abelian category with enough projective
objects, let `ProductPreservingPresheaves A` be the category of finite-product-preserving
presheaves on the projective objects of `A`, equipped with an abelian structure, and let `M` be a
differential graded nerve model of bounded below chain complexes of projective objects of
`ProductPreservingPresheaves A`. For any degree-zero inclusion `ι` of the projective objects of
`ProductPreservingPresheaves A` into the connective part of `M`, there exists a categorical
equivalence `ψ` from the connective part of `M` to
`productPreservingPresheaves (nerve (isProjective A).FullSubcategory)` such that
`uliftNerveMap (representableProjective A) ≫ ι ≫ ψ` is homotopic to
`productPreservingYoneda (nerve (isProjective A).FullSubcategory)`. -/
theorem exists_equivalence_connective_productPreservingPresheaves
    {ι : (CategoryTheory.nerve (isProjective (ProductPreservingPresheaves A)).FullSubcategory :
        SSet.{u + 1}) ⟶
      (fullSubcategory M.toSSet M.connective : SSet.{u + 1})}
    (hι : M.IsDegreeZeroInclusion (ι ≫ (fullSubcategory M.toSSet M.connective).ι)) :
    ∃ ψ : (fullSubcategory M.toSSet M.connective : SSet.{u + 1}) ⟶
        (productPreservingPresheaves (cnerve (isProjective A).FullSubcategory) : SSet.{u + 1}),
      SSet.categoricalEquivalences ψ ∧
      AreHomotopic ((uliftNerveMap (representableProjective A) ≫ ι) ≫ ψ)
        (productPreservingYoneda (cnerve (isProjective A).FullSubcategory)) := by
  have : EnoughProjectives (ProductPreservingPresheaves A) :=
    enoughProjectives_productPreservingPresheaves A
  have := M.quasicategory
  let C_conn : SSet.{u + 1} := fullSubcategory M.toSSet M.connective
  let : C_conn.Quasicategory := fullSubcategory_quasicategory _
  let : (ProdPres A).Quasicategory := fullSubcategory_quasicategory _
  have hProdPres_geom : HigherAlgebra.Limits.HasColimitsOfShape simplicialObjectShape.{u + 1}
      (ProdPres A) :=
    hasColimitsOfShape_productPreservingPresheaves_realization (Aproj A)
  let R := (fullSubcategory ((ihom C_conn).obj (ProdPres A)) fun X ↦
    HigherAlgebra.Limits.PreservesColimitsOfShape simplicialObjectShape.{u + 1}
      ((SSet.functionSpaceVertexEquiv C_conn (ProdPres A)).symm
        (SSet.HomotopyCategory.objEquiv X))).ι ≫ (MonoidalClosed.pre ι).app (ProdPres A)
  have hR_eq : SSet.categoricalEquivalences R :=
    NerveModel.categoricalEquivalences_restrict_degreeZero hι hProdPres_geom
  have hR_ess : (mapHomotopyCategory R).EssSurj :=
    ((categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse R).1 hR_eq).1
  obtain ⟨v, ⟨hv_iso⟩⟩ := hR_ess.mem_essImage
    (hmk (SSet.functionSpaceVertexEquiv (cnerve (PresheafProj A)) (ProdPres A) (ψ₀ A)))
  let v₀ := SSet.HomotopyCategory.objEquiv v
  let ψ : C_conn ⟶ ProdPres A := (SSet.functionSpaceVertexEquiv C_conn (ProdPres A)).symm v₀.1
  have hψ_geom : HigherAlgebra.Limits.PreservesColimitsOfShape simplicialObjectShape.{u + 1} ψ :=
    (mem_fullSubcategory_obj_zero _ _).1 v₀.2
  have hψ_comp : AreHomotopic (ι ≫ ψ) (ψ₀ A) := by
    rw [areHomotopic_iff_functionSpaceIsoClass_eq]
    apply Quotient.sound
    have h1 : R.app (op ⦋0⦌) v₀ =
        SSet.functionSpaceVertexEquiv _ (ProdPres A) (ι ≫ ψ) := by
      dsimp only [R, ψ]
      rw [← SSet.functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply]
      rfl
    exact ⟨eqToIso (congrArg hmk h1.symm) ≪≫ hv_iso⟩
  have hψ_yoneda : AreHomotopic ((uliftNerveMap (representableProjective A) ≫ ι) ≫ ψ)
      (productPreservingYoneda (cnerve (Aproj A))) := by
    rw [Category.assoc]
    exact (hψ_comp.comp_left (uliftNerveMap (representableProjective A))).trans
      (areHomotopic_representableProjective_comp_ψ₀ A)
  have hψ_ff := isFullyFaithful_connective_extension A M hι hψ_geom hψ_comp
  have hψ_ess := essSurj_connective_extension A M hψ_geom hψ_comp hψ_ff
  refine ⟨ψ, ?_, hψ_yoneda⟩
  exact (categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse ψ).2
    ⟨hψ_ess,
      (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap
        ψ).1 hψ_ff⟩

end MainEquivalence

end

end HigherAlgebra.DGCategory.ConnectivePresheaves
