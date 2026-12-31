module

public import HASpec.Ch01.S03.S03.I013
import HigherAlgebra.Projective.RightExactExtension
import Mathlib.CategoryTheory.Abelian.Indization
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Preserves.Opposites
import Mathlib.CategoryTheory.ObjectProperty.Equivalence
import Mathlib.CategoryTheory.ObjectProperty.Opposite

open CategoryTheory CategoryTheory.Limits HigherAlgebra.ProjectiveObjects Opposite Functor

universe u

namespace HABook

private noncomputable def leftOpEquivalence (C : Type u) [SmallCategory C]
    (P : ObjectProperty (C ⥤ (Type u)ᵒᵖ))
    (Q : ObjectProperty (Cᵒᵖ ⥤ Type u)) [Q.IsClosedUnderIsomorphisms]
    (h : ∀ F, Q F.leftOp ↔ P F) :
    P.FullSubcategoryᵒᵖ ≌ Q.FullSubcategory :=
  P.opEquivalence.symm.trans
    ((Functor.leftOpRightOpEquiv C (Type u)).symm.leftOp.congrFullSubcategory
      (by ext F; exact h F.unop))

variable (A : Type u) [SmallCategory A]

private noncomputable def leftExactOpEquivalence :
    (A ⥤ᵣ (Type u)ᵒᵖ)ᵒᵖ ≌ (Aᵒᵖ ⥤ₗ Type u) :=
  leftOpEquivalence A _ _ fun F ↦ by
    change PreservesFiniteLimits F.leftOp ↔ PreservesFiniteColimits F
    exact ⟨fun _ ↦ preservesFiniteColimits_of_leftOp F,
      fun _ ↦ preservesFiniteLimits_leftOp F⟩

private abbrev productPreserving : ObjectProperty (Aᵒᵖ ⥤ Type u) :=
  fun F ↦ PreservesFiniteProducts F

private noncomputable def productPreservingOpEquivalence :
    (ObjectProperty.FullSubcategory
      (fun F : A ⥤ (Type u)ᵒᵖ ↦ PreservesFiniteCoproducts F))ᵒᵖ ≌
      (productPreserving A).FullSubcategory := by
  letI : (productPreserving A).IsClosedUnderIsomorphisms :=
    ⟨fun e h ↦ by
      let : PreservesFiniteProducts _ := h
      exact ⟨fun n ↦ preservesLimitsOfShape_of_natIso e⟩⟩
  exact leftOpEquivalence A _ _ fun F ↦ by
    change PreservesFiniteProducts F.leftOp ↔ PreservesFiniteCoproducts F
    exact ⟨fun _ ↦ preservesFiniteCoproducts_rightOp F.leftOp,
      fun _ ↦ preservesFiniteProducts_leftOp F⟩

variable [Abelian A]

private noncomputable abbrev restriction :
    Ind A ⥤ (isProjective A).FullSubcategoryᵒᵖ ⥤ Type u :=
  Ind.inclusion A ⋙ (Functor.whiskeringLeft _ _ (Type u)).obj (isProjective A).ι.op

private theorem preservesFiniteProducts_restriction (X : Ind A) :
    PreservesFiniteProducts ((restriction A).obj X) := by
  let : PreservesFiniteLimits ((Ind.inclusion A).obj X) :=
    (isIndObject_iff_preservesFiniteLimits _).mp X.isIndObject_inclusion_obj
  change PreservesFiniteProducts ((isProjective A).ι.op ⋙ (Ind.inclusion A).obj X)
  infer_instance

private theorem restriction_isEquivalence
    (h : (rightExactRestriction A (Type u)ᵒᵖ).IsEquivalence) :
    ((productPreserving _).lift (restriction A) (preservesFiniteProducts_restriction A)).IsEquivalence := by
  have := h
  let e := (Ind.leftExactFunctorEquivalence A).trans
    ((leftExactOpEquivalence A).symm.trans
      (((rightExactRestriction A (Type u)ᵒᵖ).asEquivalence.op).trans
        (productPreservingOpEquivalence (isProjective A).FullSubcategory)))
  change e.functor.IsEquivalence
  infer_instance

private noncomputable def coyonedaIndIso (P : A) :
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
  -- Factor the presenting natural transformation through its image. The mono
  -- remains mono under the filtered colimit and is epi since the composite is epi.
  have hm : (Ind.lim I : (I ⥤ A) ⥤ Ind A).PreservesMonomorphisms := inferInstance
  have : Epi ((Ind.lim I).map (image.ι φ)) := by
    have h : Epi ((Ind.lim I).map (factorThruImage φ) ≫ (Ind.lim I).map (image.ι φ)) := by
      rw [← Functor.map_comp, image.fac]
      infer_instance
    exact epi_of_epi ((Ind.lim I).map (factorThruImage φ)) _
  have : IsIso ((Ind.lim I).map (image.ι φ)) := isIso_of_mono_of_epi _
  let E := (evaluation Aᵒᵖ (Type u)).obj (op P)
  -- Computing maps out of the representable on this filtered colimit amounts
  -- to applying `Hom(P, -)` at each stage and taking the colimit in sets.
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

private theorem enoughProjectives_ind [EnoughProjectives A] : EnoughProjectives (Ind A) := by
  refine ⟨fun X ↦ ?_⟩
  let D := X.presentation.F
  let cover (i : X.presentation.I) := (EnoughProjectives.presentation (D.obj i)).some
  let P (i : X.presentation.I) := Ind.yoneda.obj (cover i).p
  have (i : X.presentation.I) : Projective (P i) :=
    projective_indYoneda A (cover i).p
  let π : ∐ P ⟶ colimit (D ⋙ Ind.yoneda) :=
    Sigma.desc fun i ↦ Ind.yoneda.map (cover i).f ≫ colimit.ι (D ⋙ Ind.yoneda) i
  have : Epi π := by
    constructor
    intro Y g h w
    apply colimit.hom_ext
    intro i
    have hi := congrArg (fun k ↦ Sigma.ι P i ≫ k) w
    simp only [π, Category.assoc, Sigma.ι_comp_desc_assoc] at hi
    exact (cancel_epi (Ind.yoneda.map (cover i).f)).mp hi
  exact ⟨{ p := ∐ P
           f := π ≫ X.colimitPresentationCompYoneda.hom }⟩

/-- HA Proposition 1.3.3.13. Restriction to projectives identifies the Ind-category
with the finite-product-preserving presheaves, which are abelian and have enough projectives. -/
public theorem projectiveIndCompletion : HASpec.projectiveIndCompletion.{u} := by
  intro A _ _ _
  let θ := (productPreserving _).lift (restriction A) (preservesFiniteProducts_restriction A)
  have : θ.IsEquivalence := restriction_isEquivalence A isEquivalence_rightExactRestriction
  refine ⟨⟨preservesFiniteProducts_restriction A, this⟩, ?_, ?_⟩
  · let e := θ.asEquivalence.symm
    let := Preadditive.ofFullyFaithful e.fullyFaithfulFunctor
    let : HasFiniteProducts (productPreserving (isProjective A).FullSubcategory).FullSubcategory :=
      ⟨fun _ ↦ Adjunction.hasLimitsOfShape_of_equivalence e.functor⟩
    exact ⟨abelianOfEquivalence e.functor⟩
  · exact θ.asEquivalence.enoughProjectives_iff.mp (enoughProjectives_ind A)

end HABook
