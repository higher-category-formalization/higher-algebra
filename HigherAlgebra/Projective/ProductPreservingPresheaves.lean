module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Limits.Indization.Category
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Limits.Yoneda
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import HigherAlgebra.Projective.RightExactExtension
import Mathlib.CategoryTheory.Abelian.Indization
import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Indization.FilteredColimits
import Mathlib.CategoryTheory.Limits.Preserves.Opposites
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.ObjectProperty.Equivalence
import Mathlib.CategoryTheory.ObjectProperty.Opposite
import Mathlib.CategoryTheory.Preadditive.Projective.Preserves

/-!
# Projective objects of finite-product-preserving presheaves

Let `A` be a small abelian category with enough projective objects, `Aproj` its full subcategory
of projective objects, and `ProductPreservingPresheaves A` the full subcategory of
`Aprojᵒᵖ ⥤ Type u` spanned by the functors preserving finite products.

We establish:
- the equivalence `Ind A ≌ ProductPreservingPresheaves A` identifying `Ind.yoneda` on projectives
  with the Yoneda functor `representableProductPreserving A`,
- projectivity of representable presheaves, enough projectives, and small coproducts in
  `ProductPreservingPresheaves A`,
- closure of projective objects under arbitrary coproducts (`isClosedUnderCoproducts_isProjective`),
- every projective object of `ProductPreservingPresheaves A` is a retract of a small coproduct of
  representables and satisfies an Eilenberg swindle `Q ⊞ W ≅ W`,
- a fully faithful coproduct-preserving functor `projectiveToInd` from the projective objects of
  `ProductPreservingPresheaves A` to `Ind Aproj`, sending representables to `Ind.yoneda`.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite Functor

universe u v

namespace HigherAlgebra.ProjectiveObjects

noncomputable section

section IndEquivalence

variable (A : Type u) [SmallCategory A]

private abbrev prodPreserving (C : Type u) [SmallCategory C] :
    ObjectProperty (Cᵒᵖ ⥤ Type u) :=
  fun F ↦ PreservesFiniteProducts F

/-- The full subcategory of finite-product-preserving presheaves on the projective objects of
`A`. -/
abbrev ProductPreservingPresheaves [Abelian A] : Type (u + 1) :=
  ObjectProperty.FullSubcategory
    (fun F : (isProjective A).FullSubcategoryᵒᵖ ⥤ Type u ↦ PreservesFiniteProducts F)

/-- The Yoneda functor from the projective objects of `A` into `ProductPreservingPresheaves A`. -/
@[expose] def representableProductPreserving [Abelian A] :
    (isProjective A).FullSubcategory ⥤ ProductPreservingPresheaves A :=
  ObjectProperty.lift
    (fun F : (isProjective A).FullSubcategoryᵒᵖ ⥤ Type u ↦ PreservesFiniteProducts F)
    yoneda fun _ ↦ inferInstance

private instance isClosedUnderIsomorphisms_prodPreserving (C : Type u) [SmallCategory C] :
    (prodPreserving C).IsClosedUnderIsomorphisms :=
  ⟨fun e h ↦ by
    let : PreservesFiniteProducts _ := h
    exact ⟨fun _ ↦ preservesLimitsOfShape_of_natIso e⟩⟩

private def leftOpEquivalence (C : Type u) [SmallCategory C]
    (P : ObjectProperty (C ⥤ (Type u)ᵒᵖ))
    (Q : ObjectProperty (Cᵒᵖ ⥤ Type u)) [Q.IsClosedUnderIsomorphisms]
    (h : ∀ F, Q F.leftOp ↔ P F) :
    P.FullSubcategoryᵒᵖ ≌ Q.FullSubcategory :=
  P.opEquivalence.symm.trans
    ((Functor.leftOpRightOpEquiv C (Type u)).symm.leftOp.congrFullSubcategory
      (by ext F; exact h F.unop))

private def leftExactOpEquivalence :
    (A ⥤ᵣ (Type u)ᵒᵖ)ᵒᵖ ≌ (Aᵒᵖ ⥤ₗ Type u) :=
  leftOpEquivalence A _ _ fun F ↦ by
    change PreservesFiniteLimits F.leftOp ↔ PreservesFiniteColimits F
    exact ⟨fun _ ↦ preservesFiniteColimits_of_leftOp F,
      fun _ ↦ preservesFiniteLimits_leftOp F⟩

private def productPreservingOpEquivalence (C : Type u) [SmallCategory C] :
    (ObjectProperty.FullSubcategory
      (fun F : C ⥤ (Type u)ᵒᵖ ↦ PreservesFiniteCoproducts F))ᵒᵖ ≌
      (prodPreserving C).FullSubcategory :=
  leftOpEquivalence C _ _ fun F ↦ by
    change PreservesFiniteProducts F.leftOp ↔ PreservesFiniteCoproducts F
    exact ⟨fun _ ↦ preservesFiniteCoproducts_rightOp F.leftOp,
      fun _ ↦ preservesFiniteProducts_leftOp F⟩

variable [Abelian A]

private abbrev restriction :
    Ind A ⥤ (isProjective A).FullSubcategoryᵒᵖ ⥤ Type u :=
  Ind.inclusion A ⋙ (Functor.whiskeringLeft _ _ (Type u)).obj (isProjective A).ι.op

private theorem preservesFiniteProducts_restriction (X : Ind A) :
    PreservesFiniteProducts ((restriction A).obj X) := by
  let : PreservesFiniteLimits ((Ind.inclusion A).obj X) :=
    (isIndObject_iff_preservesFiniteLimits _).mp X.isIndObject_inclusion_obj
  change PreservesFiniteProducts ((isProjective A).ι.op ⋙ (Ind.inclusion A).obj X)
  infer_instance

/-- The equivalence `Ind A ≌ ProductPreservingPresheaves A` given by restricting Ind-objects to
projective objects. -/
def indEquivalenceProductPreserving [EnoughProjectives A] :
    Ind A ≌ ProductPreservingPresheaves A := by
  haveI : (rightExactRestriction A (Type u)ᵒᵖ).IsEquivalence :=
    isEquivalence_rightExactRestriction
  let e := (Ind.leftExactFunctorEquivalence A).trans
    ((leftExactOpEquivalence A).symm.trans
      (((rightExactRestriction A (Type u)ᵒᵖ).asEquivalence.op).trans
        (productPreservingOpEquivalence (isProjective A).FullSubcategory)))
  haveI : ((prodPreserving _).lift (restriction A)
      (preservesFiniteProducts_restriction A)).IsEquivalence := by
    change e.functor.IsEquivalence
    infer_instance
  exact ((prodPreserving _).lift (restriction A)
    (preservesFiniteProducts_restriction A)).asEquivalence

private def indEquivalenceYonedaIso [EnoughProjectives A] :
    (isProjective A).ι ⋙ Ind.yoneda ⋙ (indEquivalenceProductPreserving A).functor ≅
      representableProductPreserving A := by
  refine NatIso.ofComponents (fun P ↦ ObjectProperty.isoMk _ ?_) fun {P Q} f ↦ ?_
  · refine Functor.isoWhiskerLeft (isProjective A).ι.op
      (Ind.yonedaCompInclusion.app P.obj) ≪≫ ?_
    exact NatIso.ofComponents
      (fun X ↦ ((isProjective A).fullyFaithfulι.homEquiv (X := X.unop) (Y := P)).symm.toIso)
      fun {X Y} g ↦ by
        ext h
        apply (isProjective A).fullyFaithfulι.map_injective
        change (isProjective A).ι.map
            ((isProjective A).fullyFaithfulι.preimage (g.unop.hom ≫ h)) =
          (isProjective A).ι.map
            (g.unop ≫ (isProjective A).fullyFaithfulι.preimage h)
        rw [Functor.FullyFaithful.map_preimage, Functor.map_comp,
          Functor.FullyFaithful.map_preimage]
        rfl
  · apply ObjectProperty.hom_ext
    ext X h
    apply (isProjective A).fullyFaithfulι.map_injective
    have hnat := congrArg (fun η : _ ⟶ yoneda.obj Q.obj ↦ η.app (op X.unop.obj) h)
      (Ind.yonedaCompInclusion.hom.naturality f.hom)
    change (isProjective A).ι.map ((isProjective A).fullyFaithfulι.preimage
        ((Ind.yonedaCompInclusion.app Q.obj).hom.app (op X.unop.obj)
          (((Ind.inclusion A).map (Ind.yoneda.map f.hom)).app (op X.unop.obj) h))) =
      (isProjective A).ι.map ((isProjective A).fullyFaithfulι.preimage
        ((Ind.yonedaCompInclusion.app P.obj).hom.app (op X.unop.obj) h) ≫ f)
    rw [Functor.FullyFaithful.map_preimage, Functor.map_comp,
      Functor.FullyFaithful.map_preimage]
    exact hnat

private def coyonedaIndIso (P : A) :
    coyoneda.obj (op (Ind.yoneda.obj P)) ≅
      Ind.inclusion A ⋙ (evaluation Aᵒᵖ (Type u)).obj (op P) :=
  NatIso.ofComponents (fun X ↦ Equiv.toIso
    (Ind.inclusion.fullyFaithful.homEquiv.trans
      (((Ind.yonedaCompInclusion.app P).symm.homCongr (Iso.refl _)).trans yonedaEquiv)))
    (fun f ↦ by
      ext g
      change yonedaEquiv ((Ind.yonedaCompInclusion.app P).inv ≫ (Ind.inclusion A).map (g ≫ f)) =
        ((Ind.inclusion A).map f).app (op P)
          (yonedaEquiv ((Ind.yonedaCompInclusion.app P).inv ≫ (Ind.inclusion A).map g))
      rw [Functor.map_comp, ← Category.assoc, yonedaEquiv_comp])

private theorem projective_indYoneda (P : A) [Projective P] :
    Projective (Ind.yoneda.obj P) := by
  rw [Projective.projective_iff_preservesEpimorphisms_coyoneda_obj]
  constructor
  intro X Y f hf
  let C := coyoneda.obj (op (Ind.yoneda.obj P))
  obtain ⟨I, _, _, F, G, φ, ⟨i⟩⟩ := Ind.exists_nonempty_arrow_mk_iso_ind_lim (f := f)
  have : Epi ((Ind.lim I).map φ) :=
    ((MorphismProperty.epimorphisms (Ind A)).arrow_mk_iso_iff i).1 hf
  have : Epi ((Ind.lim I).map (image.ι φ)) := by
    have h : Epi ((Ind.lim I).map (factorThruImage φ) ≫ (Ind.lim I).map (image.ι φ)) := by
      rw [← Functor.map_comp, image.fac]
      infer_instance
    exact epi_of_epi ((Ind.lim I).map (factorThruImage φ)) _
  have : IsIso ((Ind.lim I).map (image.ι φ)) := isIso_of_mono_of_epi _
  let E := (evaluation Aᵒᵖ (Type u)).obj (op P)
  let e : Ind.lim I ⋙ C ≅ (Functor.whiskeringRight I A (Type u)).obj
      (coyoneda.obj (op P)) ⋙ colim :=
    isoWhiskerLeft _ (coyonedaIndIso A P) ≪≫
      (Functor.associator _ _ _).symm ≪≫ isoWhiskerRight Ind.limCompInclusion E ≪≫
      Functor.associator _ _ _ ≪≫ isoWhiskerLeft _ (preservesColimitNatIso E) ≪≫
      (Functor.associator _ _ _).symm ≪≫ isoWhiskerRight (whiskeringRightObjCompIso _ _) _
  let : (coyoneda.obj (op P)).PreservesEpimorphisms :=
    (Projective.projective_iff_preservesEpimorphisms_coyoneda_obj P).1 inferInstance
  have : Epi ((Ind.lim I ⋙ C).map (factorThruImage φ)) := by
    apply ((MorphismProperty.epimorphisms (Type u)).arrow_mk_iso_iff
      (Arrow.isoOfNatIso e (Arrow.mk (factorThruImage φ)))).2
    let W := (Functor.whiskeringRight I A (Type u)).obj (coyoneda.obj (op P))
    have : Epi (W.map (factorThruImage φ)) := by
      refine (NatTrans.epi_iff_epi_app _).2 fun j ↦ ?_
      have : Epi ((factorThruImage φ).app j) :=
        (NatTrans.epi_iff_epi_app _).1 inferInstance j
      exact (coyoneda.obj (op P)).map_epi _
    change Epi (colim.map (W.map (factorThruImage φ)))
    exact colim.map_epi _
  have : IsIso ((Ind.lim I ⋙ C).map (image.ι φ)) :=
    inferInstanceAs (IsIso (C.map ((Ind.lim I).map (image.ι φ))))
  apply ((MorphismProperty.epimorphisms (Type u)).arrow_mk_iso_iff
    (C.mapArrow.mapIso i)).2
  change Epi ((Ind.lim I ⋙ C).map φ)
  rw [← image.fac φ, Functor.map_comp]
  exact epi_comp _ _

/-- Every representable presheaf on the projective objects of `A` is projective in
`ProductPreservingPresheaves A`. -/
theorem projective_representableProductPreserving [EnoughProjectives A]
    (P : (isProjective A).FullSubcategory) :
    Projective ((representableProductPreserving A).obj P) := by
  have : Projective P.obj := P.property
  have : Projective (Ind.yoneda.obj P.obj) := projective_indYoneda A P.obj
  have hP : Projective ((indEquivalenceProductPreserving A).functor.obj (Ind.yoneda.obj P.obj)) :=
    Functor.projective_obj (indEquivalenceProductPreserving A).functor _
  exact Projective.of_iso ((indEquivalenceYonedaIso A).app P) hP

/-- The Yoneda embedding from the projective objects of `A` to the projective objects of
`ProductPreservingPresheaves A`. -/
@[expose] def representableProjective [EnoughProjectives A] :
    (isProjective A).FullSubcategory ⥤
      (isProjective (ProductPreservingPresheaves A)).FullSubcategory :=
  (isProjective (ProductPreservingPresheaves A)).lift (representableProductPreserving A)
    (projective_representableProductPreserving A)

private theorem exists_epi_coproduct_indYoneda [EnoughProjectives A] (X : Ind A) :
    ∃ (I : Type u) (P : I → (isProjective A).FullSubcategory)
      (f : (∐ fun i : I ↦ Ind.yoneda.obj (P i).obj) ⟶ X), Epi f := by
  let D := X.presentation.F
  let cover (i : X.presentation.I) := (EnoughProjectives.presentation (D.obj i)).some
  let P (i : X.presentation.I) : (isProjective A).FullSubcategory :=
    ⟨(cover i).p, (cover i).projective⟩
  let π : (∐ fun i ↦ Ind.yoneda.obj (P i).obj) ⟶ colimit (D ⋙ Ind.yoneda) :=
    Sigma.desc fun i ↦ Ind.yoneda.map (cover i).f ≫ colimit.ι (D ⋙ Ind.yoneda) i
  have : Epi π := by
    constructor
    intro Y g h w
    apply colimit.hom_ext
    intro i
    have hi := congrArg (fun k ↦ Sigma.ι (fun i ↦ Ind.yoneda.obj (P i).obj) i ≫ k) w
    simp only [π, Category.assoc, Sigma.ι_comp_desc_assoc] at hi
    exact (cancel_epi (Ind.yoneda.map (cover i).f)).mp hi
  exact ⟨X.presentation.I, P, π ≫ X.colimitPresentationCompYoneda.hom, epi_comp _ _⟩

/-- `ProductPreservingPresheaves A` has enough projective objects. -/
theorem enoughProjectives_productPreservingPresheaves [EnoughProjectives A] :
    EnoughProjectives (ProductPreservingPresheaves A) := by
  have : EnoughProjectives (Ind A) := ⟨fun X ↦ by
    obtain ⟨I, P, f, hf⟩ := exists_epi_coproduct_indYoneda A X
    have : ∀ i : I, Projective (Ind.yoneda.obj (P i).obj) := fun i ↦ by
      have : Projective (P i).obj := (P i).property
      exact projective_indYoneda A (P i).obj
    exact ⟨{ p := ∐ fun i : I ↦ Ind.yoneda.obj (P i).obj, f := f }⟩⟩
  exact (indEquivalenceProductPreserving A).enoughProjectives_iff.mp inferInstance

/-- `ProductPreservingPresheaves A` has all `u`-small coproducts. -/
theorem hasCoproducts_productPreservingPresheaves [EnoughProjectives A] :
    HasCoproducts.{u} (ProductPreservingPresheaves A) :=
  fun _ ↦ Adjunction.hasColimitsOfShape_of_equivalence
    (indEquivalenceProductPreserving A).inverse

private theorem hasFiniteCoproducts_productPreservingPresheaves [EnoughProjectives A] :
    HasFiniteCoproducts (ProductPreservingPresheaves A) :=
  ⟨fun _ ↦ Adjunction.hasColimitsOfShape_of_equivalence
    (indEquivalenceProductPreserving A).inverse⟩

private theorem hasFilteredColimits_productPreservingPresheaves [EnoughProjectives A] :
    HasFilteredColimitsOfSize.{u, u} (ProductPreservingPresheaves A) :=
  ⟨fun _ _ _ ↦ Adjunction.hasColimitsOfShape_of_equivalence
    (indEquivalenceProductPreserving A).inverse⟩

end IndEquivalence

section CoproductsAndSwindle

/-- Projective objects are closed under coproducts of any size. -/
theorem isClosedUnderCoproducts_isProjective {B : Type*} [Category* B] (J : Type v) :
    (isProjective B).IsClosedUnderColimitsOfShape (Discrete J) := by
  have : (isProjective B).IsClosedUnderIsomorphisms :=
    ⟨fun e _ ↦ Projective.of_iso e inferInstance⟩
  refine ObjectProperty.IsClosedUnderColimitsOfShape.mk' ?_
  rintro _ ⟨F, hF⟩
  refine ⟨fun {E X} f e he ↦ ?_⟩
  have hlift : ∀ j : J, ∃ g : F.obj ⟨j⟩ ⟶ E, g ≫ e = colimit.ι F ⟨j⟩ ≫ f :=
    fun j ↦ by
      have : Projective (F.obj ⟨j⟩) := hF ⟨j⟩
      exact ⟨Projective.factorThru (colimit.ι F ⟨j⟩ ≫ f) e,
        Projective.factorThru_comp _ _⟩
  choose g hg using hlift
  let s : Cocone F :=
    { pt := E
      ι :=
        { app := fun ⟨j⟩ ↦ g j
          naturality := fun {j k} h ↦ by
            cases j; cases k; cases Discrete.eq_of_hom h; simp } }
  refine ⟨colimit.desc F s, colimit.hom_ext fun j ↦ ?_⟩
  cases j with | mk j =>
  erw [colimit.ι_desc_assoc s ⟨j⟩ e]
  exact hg j

/-- Projective objects of a category with `u`-small coproducts have `u`-small coproducts. -/
theorem hasCoproducts_isProjective {B : Type (u + 1)} [Category.{u} B] [HasCoproducts.{u} B] :
    HasCoproducts.{u} (isProjective B).FullSubcategory :=
  fun J ↦
    have := isClosedUnderCoproducts_isProjective (B := B) J
    inferInstance

variable (A : Type u) [SmallCategory A] [Abelian A] [EnoughProjectives A]

/-- Every projective object of `ProductPreservingPresheaves A` is a retract of a `u`-small
coproduct of representables. -/
theorem exists_retract_coproduct_representableProjective
    (Q : (isProjective (ProductPreservingPresheaves A)).FullSubcategory) :
    have : HasCoproducts.{u} (ProductPreservingPresheaves A) :=
      hasCoproducts_productPreservingPresheaves A
    have : HasCoproducts.{u} (isProjective (ProductPreservingPresheaves A)).FullSubcategory :=
      hasCoproducts_isProjective
    ∃ (I : Type u) (P : I → (isProjective A).FullSubcategory),
      Nonempty (Retract Q (∐ fun i : I ↦ (representableProjective A).obj (P i))) := by
  have : HasCoproducts.{u} (ProductPreservingPresheaves A) :=
    hasCoproducts_productPreservingPresheaves A
  have : HasCoproducts.{u} (isProjective (ProductPreservingPresheaves A)).FullSubcategory :=
    hasCoproducts_isProjective
  obtain ⟨I, P, f, hf⟩ :=
    exists_epi_coproduct_indYoneda A ((indEquivalenceProductPreserving A).inverse.obj Q.obj)
  let Z : (isProjective (ProductPreservingPresheaves A)).FullSubcategory :=
    ∐ fun i : I ↦ (representableProjective A).obj (P i)
  have hZiso :
      (indEquivalenceProductPreserving A).functor.obj
        (∐ fun i : I ↦ Ind.yoneda.obj (P i).obj) ≅ Z.obj := by
    have := isClosedUnderCoproducts_isProjective (B := ProductPreservingPresheaves A) I
    let e1 : (indEquivalenceProductPreserving A).functor.obj
        (∐ fun i : I ↦ Ind.yoneda.obj (P i).obj) ≅
        ∐ fun i : I ↦
          (indEquivalenceProductPreserving A).functor.obj (Ind.yoneda.obj (P i).obj) :=
      PreservesCoproduct.iso (indEquivalenceProductPreserving A).functor _
    let e2 : (∐ fun i : I ↦
        (indEquivalenceProductPreserving A).functor.obj (Ind.yoneda.obj (P i).obj)) ≅
        ∐ fun i : I ↦ (representableProductPreserving A).obj (P i) :=
      Sigma.mapIso fun i ↦ (indEquivalenceYonedaIso A).app (P i)
    let e3 : (∐ fun i : I ↦ (representableProductPreserving A).obj (P i)) ≅ Z.obj :=
      (PreservesCoproduct.iso (isProjective (ProductPreservingPresheaves A)).ι
        (fun i : I ↦ (representableProjective A).obj (P i))).symm
    exact e1 ≪≫ e2 ≪≫ e3
  let π : Z.obj ⟶ Q.obj :=
    hZiso.inv ≫ (indEquivalenceProductPreserving A).functor.map f ≫
      (indEquivalenceProductPreserving A).counitIso.hom.app Q.obj
  have : Epi π := epi_comp _ _
  have : Projective Q.obj := Q.property
  refine ⟨I, P, ⟨⟨ObjectProperty.homMk (Projective.factorThru (𝟙 Q.obj) π),
    ObjectProperty.homMk π, ObjectProperty.hom_ext _ (Projective.factorThru_comp _ _)⟩⟩⟩

/-- Eilenberg swindle for any projective object of `ProductPreservingPresheaves A`: there is a
`u`-small coproduct `W` of representables with `Q ⊞ W ≅ W`. -/
theorem exists_eilenbergSwindle_representableProjective [Abelian (ProductPreservingPresheaves A)]
    (Q : (isProjective (ProductPreservingPresheaves A)).FullSubcategory) :
    have : HasCoproducts.{u} (ProductPreservingPresheaves A) :=
      hasCoproducts_productPreservingPresheaves A
    have : HasCoproducts.{u} (isProjective (ProductPreservingPresheaves A)).FullSubcategory :=
      hasCoproducts_isProjective
    have := isClosedUnderCoproducts_isProjective
      (B := ProductPreservingPresheaves A) WalkingPair
    have : HasBinaryBiproducts (isProjective (ProductPreservingPresheaves A)).FullSubcategory :=
      .of_hasBinaryCoproducts
    ∃ (I : Type u) (P : I → (isProjective A).FullSubcategory),
      Nonempty (Q ⊞ (∐ fun i : I ↦ (representableProjective A).obj (P i)) ≅
        ∐ fun i : I ↦ (representableProjective A).obj (P i)) := by
  have : HasCoproducts.{u} (ProductPreservingPresheaves A) :=
    hasCoproducts_productPreservingPresheaves A
  have : HasCoproducts.{u} (isProjective (ProductPreservingPresheaves A)).FullSubcategory :=
    hasCoproducts_isProjective
  have := isClosedUnderCoproducts_isProjective (B := ProductPreservingPresheaves A) WalkingPair
  have : HasBinaryBiproducts (isProjective (ProductPreservingPresheaves A)).FullSubcategory :=
    .of_hasBinaryCoproducts
  obtain ⟨I, P, ⟨ret⟩⟩ := exists_retract_coproduct_representableProjective A Q
  let Z : (isProjective (ProductPreservingPresheaves A)).FullSubcategory :=
    ∐ fun i : I ↦ (representableProjective A).obj (P i)
  let Kobj : ProductPreservingPresheaves A := kernel ret.r.hom
  let kι : Kobj ⟶ Z.obj := kernel.ι ret.r.hom
  let kπ : Z.obj ⟶ Kobj := kernel.lift ret.r.hom (𝟙 Z.obj - ret.r.hom ≫ ret.i.hom) (by
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc]
    have h : ret.i.hom ≫ ret.r.hom = 𝟙 Q.obj := congrArg (fun g ↦ g.hom) ret.retract
    rw [h, Category.comp_id, sub_self])
  have hk_ret : kι ≫ kπ = 𝟙 Kobj := by
    apply equalizer.hom_ext
    change (kι ≫ kπ) ≫ kernel.ι ret.r.hom = 𝟙 Kobj ≫ kernel.ι ret.r.hom
    rw [Category.assoc, kernel.lift_ι, Preadditive.comp_sub, Category.comp_id,
      kernel.condition_assoc, zero_comp, sub_zero, Category.id_comp]
  have hKproj : Projective Kobj :=
    have : Projective Z.obj := Z.property
    Retract.projective ⟨kι, kπ, hk_ret⟩
  let K : (isProjective (ProductPreservingPresheaves A)).FullSubcategory := ⟨Kobj, hKproj⟩
  have hQK : Q ⊞ K ≅ Z :=
    { hom := biprod.desc ret.i (ObjectProperty.homMk kι)
      inv := biprod.lift ret.r (ObjectProperty.homMk kπ)
      hom_inv_id := by
        apply biprod.hom_ext'
        · apply biprod.hom_ext
          · simp only [biprod.inl_desc_assoc, Category.assoc, biprod.lift_fst, biprod.inl_fst,
              Category.comp_id]
            exact ret.retract
          · simp only [biprod.inl_desc_assoc, Category.assoc, biprod.lift_snd, biprod.inl_snd,
              Category.comp_id]
            apply ObjectProperty.hom_ext
            apply equalizer.hom_ext
            change (ret.i.hom ≫ kπ) ≫ kernel.ι ret.r.hom = 0 ≫ kernel.ι ret.r.hom
            rw [Category.assoc, kernel.lift_ι, Preadditive.comp_sub, Category.comp_id, zero_comp]
            have h : ret.i.hom ≫ ret.r.hom = 𝟙 Q.obj := congrArg (fun g ↦ g.hom) ret.retract
            rw [← Category.assoc, h, Category.id_comp, sub_self]
        · apply biprod.hom_ext
          · simp only [biprod.inr_desc_assoc, Category.assoc, biprod.lift_fst, biprod.inr_fst,
              Category.comp_id]
            exact ObjectProperty.hom_ext _ (kernel.condition ret.r.hom)
          · simp only [biprod.inr_desc_assoc, Category.assoc, biprod.lift_snd, biprod.inr_snd,
              Category.comp_id]
            exact ObjectProperty.hom_ext _ hk_ret
      inv_hom_id := by
        rw [biprod.lift_desc]
        apply ObjectProperty.hom_ext
        change ret.r.hom ≫ ret.i.hom + kπ ≫ kι = 𝟙 Z.obj
        have h1 : kπ ≫ kι = 𝟙 Z.obj - ret.r.hom ≫ ret.i.hom := kernel.lift_ι _ _ _
        rw [h1, add_sub_cancel] }
  let W : (isProjective (ProductPreservingPresheaves A)).FullSubcategory :=
    ∐ fun p : ULift.{u} ℕ × I ↦ (representableProjective A).obj (P p.2)
  let eW1 : W ≅ ∐ fun _ : ULift.{u} ℕ ↦ Z :=
    { hom := Sigma.desc fun p ↦
        Sigma.ι (fun i : I ↦ (representableProjective A).obj (P i)) p.2 ≫
          Sigma.ι (fun _ : ULift.{u} ℕ ↦ Z) p.1
      inv := Sigma.desc fun n ↦ Sigma.desc fun i ↦
        Sigma.ι (fun p : ULift.{u} ℕ × I ↦ (representableProjective A).obj (P p.2)) (n, i)
      hom_inv_id := by
        apply Sigma.hom_ext
        intro ⟨n, i⟩
        simp [W]
      inv_hom_id := by
        apply Sigma.hom_ext
        intro n
        apply Sigma.hom_ext
        intro i
        simp [W] }
  let eW2 : (∐ fun _ : ULift.{u} ℕ ↦ Z) ≅
      (∐ fun _ : ULift.{u} ℕ ↦ Q) ⊞ (∐ fun _ : ULift.{u} ℕ ↦ K) :=
    (Sigma.mapIso fun _ ↦ hQK.symm) ≪≫
    { hom := Sigma.desc fun n ↦
        biprod.desc
          (Sigma.ι (fun _ : ULift.{u} ℕ ↦ Q) n ≫ biprod.inl)
          (Sigma.ι (fun _ : ULift.{u} ℕ ↦ K) n ≫ biprod.inr)
      inv := biprod.desc
        (Sigma.desc fun n ↦ biprod.inl ≫ Sigma.ι (fun _ : ULift.{u} ℕ ↦ Q ⊞ K) n)
        (Sigma.desc fun n ↦ biprod.inr ≫ Sigma.ι (fun _ : ULift.{u} ℕ ↦ Q ⊞ K) n)
      hom_inv_id := by
        apply Sigma.hom_ext
        intro n
        apply biprod.hom_ext' <;> simp
      inv_hom_id := by
        apply biprod.hom_ext' <;> (apply Sigma.hom_ext; intro n; simp) }
  let eShift : Q ⊞ (∐ fun _ : ULift.{u} ℕ ↦ Q) ≅ ∐ fun _ : ULift.{u} ℕ ↦ Q :=
    { hom := biprod.desc
        (Sigma.ι (fun _ : ULift.{u} ℕ ↦ Q) ⟨0⟩)
        (Sigma.desc fun n ↦ Sigma.ι (fun _ : ULift.{u} ℕ ↦ Q) ⟨n.down + 1⟩)
      inv := Sigma.desc fun n ↦ match n with
        | ⟨0⟩ => biprod.inl
        | ⟨k + 1⟩ => Sigma.ι (fun _ : ULift.{u} ℕ ↦ Q) ⟨k⟩ ≫ biprod.inr
      hom_inv_id := by
        apply biprod.hom_ext'
        · simp
        · apply Sigma.hom_ext
          intro ⟨k⟩
          simp
      inv_hom_id := by
        apply Sigma.hom_ext
        rintro ⟨_ | k⟩ <;> simp }
  let eW := eW1 ≪≫ eW2
  refine ⟨ULift.{u} ℕ × I, fun p ↦ P p.2, ⟨?_⟩⟩
  exact (biprod.mapIso (Iso.refl Q) eW) ≪≫
    (biprod.associator Q _ _).symm ≪≫
    (biprod.mapIso eShift (Iso.refl _)) ≪≫
    eW.symm

end CoproductsAndSwindle

section ToInd

variable {C : Type u} [SmallCategory C]

/-- A retract of an Ind-object is an Ind-object, via the sequential colimit of its idempotent. -/
private theorem isIndObject_of_retract {F G : Cᵒᵖ ⥤ Type u} (ret : Retract F G)
    (hG : IsIndObject G) : IsIndObject F := by
  let e : G ⟶ G := ret.r ≫ ret.i
  have he : e ≫ e = e := by
    simp only [e, Category.assoc, ← Category.assoc ret.i, ret.retract, Category.id_comp]
  let D : ULift.{u} ℕ ⥤ Cᵒᵖ ⥤ Type u :=
    { obj := fun _ ↦ G
      map := fun {m n} _ ↦ if m = n then 𝟙 G else e
      map_id := fun m ↦ by simp
      map_comp := fun {m n k} f g ↦ by
        by_cases hmn : m = n
        · subst hmn
          simp
        · by_cases hnk : n = k
          · subst hnk
            simp [hmn]
          · have hmk : m ≠ k := fun h ↦ by
              subst h
              exact hmn (le_antisymm (leOfHom f) (leOfHom g))
            simp [hmn, hnk, hmk, he] }
  let c : Cocone D :=
    { pt := F
      ι :=
        { app := fun _ ↦ ret.r
          naturality := fun {m n} f ↦ by
            dsimp [D]
            split_ifs
            · simp
            · simp [e, Category.assoc, ret.retract] } }
  have hc : IsColimit c :=
    { desc := fun s ↦ ret.i ≫ s.ι.app ⟨0⟩
      fac := fun s ⟨n⟩ ↦ by
        have h0 : e ≫ s.ι.app ⟨n + 1⟩ = s.ι.app ⟨n⟩ := by
          have := s.w (homOfLE (show (⟨n⟩ : ULift.{u} ℕ) ≤ ⟨n + 1⟩ from Nat.le_succ n))
          have hne : (⟨n⟩ : ULift.{u} ℕ) ≠ ⟨n + 1⟩ := fun h ↦
            Nat.succ_ne_self n (congrArg ULift.down h).symm
          simpa [D, hne] using this
        have h0n : s.ι.app ⟨0⟩ = s.ι.app ⟨n⟩ := by
          have h01 : e ≫ s.ι.app ⟨n + 1⟩ = s.ι.app ⟨0⟩ := by
            have := s.w
              (homOfLE (show (⟨0⟩ : ULift.{u} ℕ) ≤ ⟨n + 1⟩ from Nat.zero_le _))
            have hne : (⟨0⟩ : ULift.{u} ℕ) ≠ ⟨n + 1⟩ := fun h ↦
              Nat.succ_ne_zero n (congrArg ULift.down h).symm
            simpa [D, hne] using this
          exact h01.symm.trans h0
        have he0 : e ≫ s.ι.app ⟨0⟩ = s.ι.app ⟨0⟩ := by
          have h1 : e ≫ s.ι.app ⟨1⟩ = s.ι.app ⟨0⟩ := by
            have := s.w (homOfLE (show (⟨0⟩ : ULift.{u} ℕ) ≤ ⟨1⟩ from Nat.zero_le 1))
            have hne : (⟨0⟩ : ULift.{u} ℕ) ≠ ⟨1⟩ := fun h ↦
              Nat.one_ne_zero (congrArg ULift.down h).symm
            simpa [D, hne] using this
          rw [← h1, ← Category.assoc, he]
        change ret.r ≫ ret.i ≫ s.ι.app ⟨0⟩ = s.ι.app ⟨n⟩
        rw [← Category.assoc]
        exact he0.trans h0n
      uniq := fun s m hm ↦ by
        calc m = 𝟙 F ≫ m := (Category.id_comp m).symm
          _ = (ret.i ≫ ret.r) ≫ m := by rw [ret.retract]
          _ = ret.i ≫ ret.r ≫ m := Category.assoc _ _ _
          _ = ret.i ≫ s.ι.app ⟨0⟩ := by rw [hm ⟨0⟩] }
  have : IsFiltered (ULift.{u} ℕ) :=
    { cocone_objs := fun ⟨m⟩ ⟨n⟩ ↦ ⟨⟨max m n⟩, homOfLE (le_max_left m n),
        homOfLE (le_max_right m n), trivial⟩
      cocone_maps := fun _ _ _ _ ↦ ⟨_, 𝟙 _, Subsingleton.elim _ _⟩
      nonempty := ⟨⟨0⟩⟩ }
  exact (IsIndObject.iff_of_iso (hc.coconePointUniqueUpToIso (colimit.isColimit D)).inv).1
    (isIndObject_colimit (ULift.{u} ℕ) D fun _ ↦ hG)

private theorem preservesFiniteProducts_colimit_of_filtered {K : Type u} [SmallCategory K]
    [IsFiltered K] (F : K ⥤ Cᵒᵖ ⥤ Type u) [∀ k, PreservesFiniteProducts (F.obj k)] :
    PreservesFiniteProducts (colimit F) := by
  refine ⟨fun n ↦ ?_⟩
  have : PreservesLimitsOfShape (Discrete (Fin n)) F.flip :=
    preservesLimitsOfShape_of_evaluation F.flip (Discrete (Fin n)) fun k ↦
      inferInstanceAs (PreservesLimitsOfShape (Discrete (Fin n)) (F.obj k))
  have : PreservesLimitsOfShape (Discrete (Fin n)) (colim : (K ⥤ Type u) ⥤ Type u) :=
    inferInstance
  have : PreservesLimitsOfShape (Discrete (Fin n)) (F.flip ⋙ colim) := inferInstance
  exact preservesLimitsOfShape_of_natIso (colimitIsoFlipCompColim F).symm

private theorem preservesFiniteProducts_of_isIndObject {F : Cᵒᵖ ⥤ Type u}
    (hF : IsIndObject F) : PreservesFiniteProducts F := by
  let P := hF.presentation
  have : ∀ k : P.I, PreservesFiniteProducts ((P.F ⋙ yoneda).obj k) := fun k ↦
    inferInstanceAs (PreservesFiniteProducts (yoneda.obj (P.F.obj k)))
  have hcol := preservesFiniteProducts_colimit_of_filtered (P.F ⋙ yoneda)
  let e : colimit (P.F ⋙ yoneda) ≅ F :=
    (P.coconeIsColimit.coconePointUniqueUpToIso (colimit.isColimit _)).symm
  refine ⟨fun n ↦ ?_⟩
  have : PreservesLimitsOfShape (Discrete (Fin n)) (colimit (P.F ⋙ yoneda)) := hcol.preserves n
  exact preservesLimitsOfShape_of_natIso e

variable (A : Type u) [SmallCategory A] [Abelian A] [EnoughProjectives A]

private theorem preservesFiniteCoproducts_representable :
    PreservesFiniteCoproducts (representableProductPreserving A) := by
  have : PreservesFiniteCoproducts ((isProjective A).ι ⋙ Ind.yoneda ⋙
      (indEquivalenceProductPreserving A).functor) := by
    have : PreservesFiniteCoproducts (isProjective A).ι :=
      ⟨fun _ ↦ inferInstance⟩
    have : PreservesFiniteColimits (Ind.yoneda (C := A)) := inferInstance
    have : PreservesFiniteCoproducts (Ind.yoneda (C := A)) :=
      ⟨fun _ ↦ inferInstance⟩
    infer_instance
  exact ⟨fun _ ↦ preservesColimitsOfShape_of_natIso (indEquivalenceYonedaIso A)⟩

private instance isClosedUnderColimitsOfShape_prodPreserving (J : Type u) [SmallCategory J]
    [IsFiltered J] :
    (prodPreserving (isProjective A).FullSubcategory).IsClosedUnderColimitsOfShape J := by
  refine ObjectProperty.IsClosedUnderColimitsOfShape.mk' ?_
  rintro _ ⟨F, hF⟩
  have : ∀ j : J, PreservesFiniteProducts (F.obj j) := hF
  exact preservesFiniteProducts_colimit_of_filtered F

private theorem isIndObject_coproduct_representable (I : Type u)
    (P : I → (isProjective A).FullSubcategory) :
    have : HasCoproducts.{u} (ProductPreservingPresheaves A) :=
      hasCoproducts_productPreservingPresheaves A
    IsIndObject (∐ fun i : I ↦ (representableProductPreserving A).obj (P i)).obj := by
  have : HasCoproducts.{u} (ProductPreservingPresheaves A) :=
    hasCoproducts_productPreservingPresheaves A
  have : HasFilteredColimitsOfSize.{u, u} (ProductPreservingPresheaves A) :=
    hasFilteredColimits_productPreservingPresheaves A
  have : PreservesFiniteCoproducts (representableProductPreserving A) :=
    preservesFiniteCoproducts_representable A
  let Aproj := (isProjective A).FullSubcategory
  let F : Finset I ⥤ Aproj :=
    { obj := fun s ↦ ∐ fun i : s ↦ P i.1
      map := fun {s t} h ↦ Sigma.desc fun i ↦
        Sigma.ι (fun j : t ↦ P j.1) ⟨i.1, leOfHom h i.2⟩
      map_id := fun s ↦ by
        apply Sigma.hom_ext
        intro ⟨i, hi⟩
        simp
      map_comp := fun {s t r} h₁ h₂ ↦ by
        apply Sigma.hom_ext
        intro ⟨i, hi⟩
        simp }
  have hcomp_inv : ∀ (s : Finset I) (i : s),
      Sigma.ι (fun j : s ↦ (representableProductPreserving A).obj (P j.1)) i ≫
        (PreservesCoproduct.iso (representableProductPreserving A) (fun j : s ↦ P j.1)).inv =
        (representableProductPreserving A).map (Sigma.ι (fun j : s ↦ P j.1) i) := fun s i ↦ by
    rw [PreservesCoproduct.inv_hom]
    simp [sigmaComparison]
  have hcomp_ι : ∀ (s : Finset I) (i : s),
      (representableProductPreserving A).map (Sigma.ι (fun j : s ↦ P j.1) i) ≫
        (PreservesCoproduct.iso (representableProductPreserving A) (fun j : s ↦ P j.1)).hom =
        Sigma.ι (fun j : s ↦ (representableProductPreserving A).obj (P j.1)) i := fun s i ↦ by
    rw [← Iso.eq_comp_inv]
    exact (hcomp_inv s i).symm
  let c : Cocone (F ⋙ representableProductPreserving A) :=
    { pt := ∐ fun i : I ↦ (representableProductPreserving A).obj (P i)
      ι :=
        { app := fun s ↦
            (PreservesCoproduct.iso (representableProductPreserving A)
              (fun i : s ↦ P i.1)).hom ≫
              Sigma.desc fun i ↦
                Sigma.ι (fun j : I ↦ (representableProductPreserving A).obj (P j)) i.1
          naturality := fun {s t} h ↦ by
            dsimp [F]
            rw [Category.comp_id, ← Category.assoc]
            apply (cancel_epi (PreservesCoproduct.iso (representableProductPreserving A)
              (fun i : s ↦ P i.1)).inv).1
            rw [Iso.inv_hom_id_assoc]
            apply Sigma.hom_ext
            intro ⟨i, hi⟩
            rw [← Category.assoc, hcomp_inv s ⟨i, hi⟩, ← Category.assoc, ← Category.assoc,
              ← Functor.map_comp, Sigma.ι_comp_desc, hcomp_ι t ⟨i, leOfHom h hi⟩,
              Sigma.ι_comp_desc, Sigma.ι_comp_desc] } }
  have hc : IsColimit c :=
    { desc := fun u ↦ Sigma.desc fun i ↦
        (representableProductPreserving A).map (Sigma.ι (fun j : ({i} : Finset I) ↦ P j.1)
          ⟨i, Finset.mem_singleton_self i⟩) ≫
          u.ι.app {i}
      fac := fun u s ↦ by
        apply (cancel_epi (PreservesCoproduct.iso (representableProductPreserving A)
          (fun i : s ↦ P i.1)).inv).1
        dsimp [c]
        rw [← Category.assoc, ← Category.assoc, ← PreservesCoproduct.inv_hom,
          Iso.inv_hom_id, Category.id_comp]
        apply Sigma.hom_ext
        intro ⟨i, hi⟩
        rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc, ← Category.assoc,
          PreservesCoproduct.inv_hom]
        have h1 : Sigma.ι (fun j : s ↦ (representableProductPreserving A).obj (P j.1))
              ⟨i, hi⟩ ≫
            sigmaComparison (representableProductPreserving A) (fun j : s ↦ P j.1) =
            (representableProductPreserving A).map
              (Sigma.ι (fun j : s ↦ P j.1) ⟨i, hi⟩) := by
          simp [sigmaComparison]
        rw [h1]
        have hsub : ({i} : Finset I) ≤ s := Finset.singleton_subset_iff.2 hi
        have hw := u.w (homOfLE hsub)
        rw [← hw, ← Category.assoc]
        dsimp only [Functor.comp_map]
        rw [← Functor.map_comp]
        dsimp [F]
        rw [Sigma.ι_comp_desc]
      uniq := fun u m hm ↦ by
        apply Sigma.hom_ext
        intro i
        rw [Sigma.ι_comp_desc]
        have h := congrArg ((representableProductPreserving A).map
          (Sigma.ι (fun j : ({i} : Finset I) ↦ P j.1)
            ⟨i, Finset.mem_singleton_self i⟩) ≫ ·) (hm {i})
        dsimp [c] at h
        rw [← Category.assoc, ← Category.assoc,
          hcomp_ι {i} ⟨i, Finset.mem_singleton_self i⟩,
          Sigma.ι_comp_desc] at h
        exact h }
  have hc' : IsColimit ((prodPreserving _).ι.mapCocone c) :=
    isColimitOfPreserves (prodPreserving _).ι hc
  exact IsIndObject.mk (IndObjectPresentation.ofCocone
    (I := Finset I) (F := F) ((prodPreserving _).ι.mapCocone c) hc')

private theorem isIndObject_of_projective
    (Q : (isProjective (ProductPreservingPresheaves A)).FullSubcategory) :
    IsIndObject Q.obj.obj := by
  have : HasCoproducts.{u} (ProductPreservingPresheaves A) :=
    hasCoproducts_productPreservingPresheaves A
  have : HasCoproducts.{u} (isProjective (ProductPreservingPresheaves A)).FullSubcategory :=
    hasCoproducts_isProjective
  obtain ⟨I, P, ⟨ret⟩⟩ := exists_retract_coproduct_representableProjective A Q
  have := isClosedUnderCoproducts_isProjective (B := ProductPreservingPresheaves A) I
  let ret' := ret.map ((isProjective (ProductPreservingPresheaves A)).ι ⋙ (prodPreserving _).ι)
  have hZ : ((isProjective (ProductPreservingPresheaves A)).ι ⋙ (prodPreserving _).ι).obj
      (∐ fun i : I ↦ (representableProjective A).obj (P i)) ≅
      (∐ fun i : I ↦ (representableProductPreserving A).obj (P i)).obj :=
    (prodPreserving _).ι.mapIso
      (PreservesCoproduct.iso (isProjective (ProductPreservingPresheaves A)).ι
        (fun i : I ↦ (representableProjective A).obj (P i)))
  have hG : IsIndObject (((isProjective (ProductPreservingPresheaves A)).ι ⋙
      (prodPreserving _).ι).obj (∐ fun i : I ↦ (representableProjective A).obj (P i))) :=
    (IsIndObject.iff_of_iso hZ.hom).2 (isIndObject_coproduct_representable A I P)
  exact isIndObject_of_retract ret' hG

/-- The fully faithful functor from projective objects of `ProductPreservingPresheaves A` into
`Ind (isProjective A).FullSubcategory`. -/
def projectiveToInd :
    (isProjective (ProductPreservingPresheaves A)).FullSubcategory ⥤
      Ind (isProjective A).FullSubcategory :=
  ObjectProperty.lift (IsIndObject (C := (isProjective A).FullSubcategory))
    ((isProjective (ProductPreservingPresheaves A)).ι ⋙ (prodPreserving _).ι)
    (isIndObject_of_projective A) ⋙
    (Ind.equivalence _).inverse

/-- `projectiveToInd A` is fully faithful. -/
def fullyFaithful_projectiveToInd : (projectiveToInd A).FullyFaithful :=
  (Functor.FullyFaithful.ofCompFaithful
    (G := ObjectProperty.ι (IsIndObject (C := (isProjective A).FullSubcategory)))
    ((isProjective (ProductPreservingPresheaves A)).fullyFaithfulι.comp
      (prodPreserving _).fullyFaithfulι)).comp
    (Ind.equivalence _).symm.fullyFaithfulFunctor

private def projectiveToIndCompInclusionIso :
    projectiveToInd A ⋙ Ind.inclusion (isProjective A).FullSubcategory ≅
      (isProjective (ProductPreservingPresheaves A)).ι ⋙ (prodPreserving _).ι :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (Functor.isoWhiskerLeft _ (Ind.equivalence _).counitIso)
      (ObjectProperty.ι (IsIndObject (C := (isProjective A).FullSubcategory)))

private def representableProjectiveCompInclusionIso :
    representableProjective A ⋙ (isProjective (ProductPreservingPresheaves A)).ι ⋙
      (prodPreserving _).ι ≅ yoneda :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ by
    dsimp [representableProjective, representableProductPreserving]
    simp
    rfl

/-- `projectiveToInd A` identifies `representableProjective A` with `Ind.yoneda`. -/
def representableProjectiveCompProjectiveToIndIso :
    representableProjective A ⋙ projectiveToInd A ≅ Ind.yoneda :=
  let e : (representableProjective A ⋙ projectiveToInd A) ⋙
        Ind.inclusion (isProjective A).FullSubcategory ≅
      Ind.yoneda ⋙ Ind.inclusion (isProjective A).FullSubcategory :=
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (representableProjective A) (projectiveToIndCompInclusionIso A) ≪≫
      representableProjectiveCompInclusionIso A ≪≫
      Ind.yonedaCompInclusion.symm
  NatIso.ofComponents (fun P ↦ Ind.inclusion.fullyFaithful.preimageIso (e.app P))
    fun {P Q} f ↦ Ind.inclusion.fullyFaithful.map_injective (by
      simp only [Functor.map_comp, Functor.FullyFaithful.preimageIso_hom,
        Functor.FullyFaithful.map_preimage]
      exact e.hom.naturality f)

private theorem preservesColimitsOfShape_projectiveToInd (J : Type v) [Category.{v} J]
    [PreservesColimitsOfShape J (isProjective (ProductPreservingPresheaves A)).ι] :
    PreservesColimitsOfShape J (projectiveToInd A) := by
  let incA : Ind (isProjective A).FullSubcategory ⥤ ProductPreservingPresheaves A :=
    (prodPreserving _).lift (Ind.inclusion _) fun X ↦
      preservesFiniteProducts_of_isIndObject X.isIndObject_inclusion_obj
  have hincA : incA.FullyFaithful :=
    Functor.FullyFaithful.ofCompFaithful (G := (prodPreserving _).ι) Ind.inclusion.fullyFaithful
  have hcomp : projectiveToInd A ⋙ incA ≅ (isProjective (ProductPreservingPresheaves A)).ι :=
    NatIso.ofComponents (fun Q ↦ (prodPreserving _).fullyFaithfulι.preimageIso
      ((projectiveToIndCompInclusionIso A).app Q)) fun {Q R} f ↦
        (prodPreserving _).fullyFaithfulι.map_injective (by
          simp only [Functor.map_comp, Functor.FullyFaithful.preimageIso_hom]
          exact (projectiveToIndCompInclusionIso A).hom.naturality f)
  refine ⟨fun {K} ↦ ⟨fun {c} hc ↦ ⟨?_⟩⟩⟩
  have hcA : IsColimit ((isProjective (ProductPreservingPresheaves A)).ι.mapCocone c) :=
    isColimitOfPreserves (isProjective (ProductPreservingPresheaves A)).ι hc
  let liftCocone (s : Cocone (K ⋙ projectiveToInd A)) :
      Cocone (K ⋙ (isProjective (ProductPreservingPresheaves A)).ι) :=
    { pt := incA.obj s.pt
      ι :=
        { app := fun j ↦ hcomp.inv.app (K.obj j) ≫ incA.map (s.ι.app j)
          naturality := fun {i j} g ↦ by
            simp only [Functor.comp_map, Functor.const_obj_map]
            have hnat := hcomp.inv.naturality (K.map g)
            dsimp only [Functor.comp_map] at hnat
            rw [← Category.assoc, hnat, Category.assoc, ← Functor.map_comp]
            have hw : (projectiveToInd A).map (K.map g) ≫ s.ι.app j = s.ι.app i := by
              simpa using s.w g
            rw [hw]
            simp } }
  refine
    { desc := fun s ↦ hincA.preimage (hcomp.hom.app c.pt ≫ hcA.desc (liftCocone s))
      fac := fun s j ↦ hincA.map_injective (by
        rw [Functor.map_comp, Functor.FullyFaithful.map_preimage]
        have hnat := hcomp.hom.naturality (c.ι.app j)
        dsimp only [Functor.comp_map, Functor.mapCocone_ι_app, Functor.const_obj_obj] at hnat ⊢
        rw [← Category.assoc, hnat, Category.assoc]
        change hcomp.hom.app (K.obj j) ≫
          ((isProjective (ProductPreservingPresheaves A)).ι.mapCocone c).ι.app j ≫
            hcA.desc (liftCocone s) = _
        rw [hcA.fac]
        simp [liftCocone])
      uniq := fun s m hm ↦ hincA.map_injective (by
        rw [Functor.FullyFaithful.map_preimage]
        change incA.map m = (hcomp.app c.pt).hom ≫ hcA.desc (liftCocone s)
        rw [← Iso.inv_comp_eq]
        refine hcA.uniq (liftCocone s) (hcomp.inv.app c.pt ≫ incA.map m) fun j ↦ ?_
        have hnat := hcomp.inv.naturality (c.ι.app j)
        dsimp only [Functor.comp_map, Functor.mapCocone_ι_app,
          Functor.const_obj_obj] at hnat hm ⊢
        rw [← Category.assoc, hnat, Category.assoc, ← Functor.map_comp, hm j]) }

/-- `projectiveToInd A` preserves all `u`-small coproducts. -/
theorem preservesCoproducts_projectiveToInd (I : Type u) :
    PreservesColimitsOfShape (Discrete I) (projectiveToInd A) := by
  have : HasCoproducts.{u} (ProductPreservingPresheaves A) :=
    hasCoproducts_productPreservingPresheaves A
  have := isClosedUnderCoproducts_isProjective (B := ProductPreservingPresheaves A) I
  exact preservesColimitsOfShape_projectiveToInd A (Discrete I)

end ToInd

end

end HigherAlgebra.ProjectiveObjects
