module

public import HigherAlgebra.Nerve.SmallKanExtensions
public import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
import HigherAlgebra.Limits.KanExtensionGluing
import HigherAlgebra.Quasicategories.HomotopyExtension
import HigherToposTheory.Chapter4.ConcreteJoin
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter6.StronglySaturatedReflections
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms

/-!
# Colimits of semisimplicial objects

A semisimplicial object of a quasicategory `C` is a functor `X` on the opposite of the category of
finite nonempty ordinals and injective maps. An augmentation of `X` is an extension `W` of `X` to
the category with one more object, the empty ordinal. It is a colimit of `X` if it is a left Kan
extension of `X` (`IsColimitOf`). We compare this with the notion of a colimit cone on the nerve
of the index category (`isColimitOf_iff`), and deduce the following rules.

* A categorical equivalence preserves colimits, and `X` has a colimit if its image has one.
* Two colimits of `X` give homotopic cones.
* Colimits in functor quasicategories are formed at each vertex.
* The inclusion of a full subcategory reflects colimits.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherToposTheory
open HigherAlgebra HigherAlgebra.Nerve HigherAlgebra.Quasicategories
open HigherAlgebra.Limits
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open HigherToposTheory.PointwiseKanExtension
open SSet (mapHomotopyCategory Edge)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.SemiSimplicial

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]

/-- The objects different from the cone point. -/
abbrev notStar (J : Type) [SmallCategory J] : ObjectProperty (WithInitial J)ᵒᵖ :=
  fun a ↦ a ≠ op WithInitial.star

/-- The category `J` is the full subcategory of the objects different from the cone point. -/
theorem isFullInclusion_withInitialIncl (J : Type) [SmallCategory J] :
    IsFullInclusion (smallFunctor.{u} (WithInitial.incl (C := J)).op)
      (smallProperty (notStar J)) :=
  isFullInclusion_smallFunctor
    (fun _ _ h ↦ unop_injective (WithInitial.of.inj (op_injective h))) fun ⟨a⟩ ↦ by
      cases a with
      | of a => exact ⟨fun _ ↦ ⟨op a, rfl⟩, fun _ h ↦ by cases h⟩
      | star => exact ⟨fun h ↦ (h rfl).elim, fun ⟨a, h⟩ ↦ by cases h⟩

/-- The arrow from an object to the cone point. -/
abbrev toStar {J : Type} [SmallCategory J] (a : Jᵒᵖ) :
    (WithInitial.incl (C := J)).op.obj a ⟶ op WithInitial.star :=
  (WithInitial.starInitial.to _).op

/-- There is only one arrow to the cone point. -/
theorem toStar_ext {J : Type} [SmallCategory J] {a : (WithInitial J)ᵒᵖ}
    (f g : a ⟶ op WithInitial.star) : f = g :=
  Quiver.Hom.unop_inj (WithInitial.starInitial.hom_ext _ _)

/-- A functor `W` on the opposite of the category of finite ordinals and injections exhibits its
value at the empty ordinal as the colimit of the semisimplicial object `X`. -/
abbrev IsColimitOf (W : smallNerve.{u} (WithInitial SemiSimplexCategory)ᵒᵖ ⟶ C)
    (X : smallNerve.{u} SemiSimplexCategoryᵒᵖ ⟶ C) : Prop :=
  smallNerveMap WithInitial.incl.op ≫ W = X ∧
    IsPointwiseLeftKan (smallProperty (notStar SemiSimplexCategory)) W

/-- The semisimplicial objects over the cone point. -/
abbrev semiToStar : AsSmall.{u} SemiSimplexCategoryᵒᵖ ⥤
    CostructuredArrow (smallFunctor.{u} (WithInitial.incl (C := SemiSimplexCategory)).op)
      (AsSmall.up.obj (op WithInitial.star)) where
  obj a := .mk (Y := a) (AsSmall.up.map (toStar _))
  map f := CostructuredArrow.homMk f (ULift.ext (toStar_ext _ _))

private theorem hasInitialFactorizations_semiToStar :
    HasInitialFactorizations (smallProperty (notStar SemiSimplexCategory)) semiToStar.{u} := by
  rintro ⟨⟨a⟩⟩ ha ⟨f⟩
  cases a with
  | star => exact (ha rfl).elim
  | of a =>
    refine ⟨⟨op a⟩, 𝟙 _, ULift.ext (toStar_ext _ _), ?_⟩
    rintro ⟨n'⟩ ⟨g'⟩ _
    let F := (WithInitial.incl (C := SemiSimplexCategory)).op
    obtain ⟨l, hl⟩ : ∃ l : op a ⟶ n', F.map l = g' := ⟨(show n'.unop ⟶ a from g'.unop).op, rfl⟩
    refine ⟨⟨l⟩, ULift.ext ((Category.id_comp (F.map l)).trans hl), fun k hk ↦ ?_⟩
    have := congrArg ULift.down hk
    exact ULift.ext (F.map_injective
      (((Category.id_comp (F.map (ULift.down k))).symm.trans this).trans hl.symm))

/-- The right cone on the semisimplicial index category as a map to the category with a cone point.
An augmented semisimplicial object `W` gives the cone `semiConeMap ≫ W`. -/
noncomputable abbrev semiConeMap :
    simplicialRightCone (smallNerve.{u} SemiSimplexCategoryᵒᵖ) ⟶
      smallNerve.{u} (WithInitial SemiSimplexCategory)ᵒᵖ :=
  costructuredCone semiToStar.{u}

omit [C.Quasicategory] in
/-- The base of the cone given by an augmented semisimplicial object. -/
theorem inl_semiConeMap (W : smallNerve.{u} (WithInitial SemiSimplexCategory)ᵒᵖ ⟶ C) :
    simplicialRightConeDiagram.app _ ≫ semiConeMap ≫ W =
      smallNerveMap WithInitial.incl.op ≫ W := by
  rw [← Category.assoc]
  exact congrArg (· ≫ W) (inl_costructuredCone semiToStar.{u})

/-- An augmented semisimplicial object is a colimit if and only if its cone is a colimit cone. -/
theorem isColimitOf_iff {W : smallNerve.{u} (WithInitial SemiSimplexCategory)ᵒᵖ ⟶ C}
    {X : smallNerve.{u} SemiSimplexCategoryᵒᵖ ⟶ C} :
    IsColimitOf W X ↔
      smallNerveMap WithInitial.incl.op ≫ W = X ∧ IsColimitDiagram (semiConeMap ≫ W) := by
  refine and_congr_right fun _ ↦ ?_
  rw [isPointwiseLeftKan_iff_isLeftKanAt_of_not]
  refine Iff.trans ⟨fun h ↦ h (op WithInitial.star)
    fun h ↦ h rfl, fun h d hd ↦ ?_⟩ (isColimitDiagram_inducedCommaCone_iff
      (P := smallProperty (notStar SemiSimplexCategory)) (j := smallFunctor WithInitial.incl.op)
      (fun _ ↦ by intro h; cases h) hasInitialFactorizations_semiToStar W)
  obtain ⟨d⟩ := d
  cases d with
  | star => exact h
  | of d => exact (hd (by intro h; cases h)).elim

/-- A colimit cone gives a colimit in the sense of `IsColimitOf`. -/
theorem exists_isColimitOf_of_cone {X : smallNerve.{u} SemiSimplexCategoryᵒᵖ ⟶ C}
    {c : simplicialRightCone (smallNerve.{u} SemiSimplexCategoryᵒᵖ) ⟶ C}
    (hX : simplicialRightConeDiagram.app _ ≫ c = X) (hc : IsColimitDiagram c) :
    ∃ W, IsColimitOf W X :=
  (isFullInclusion_withInitialIncl SemiSimplexCategory).exists_isPointwiseLeftKan X
    fun ⟨⟨a⟩⟩ ha ↦ by
      cases a with
      | of a => exact (ha (by intro h; cases h)).elim
      | star => exact ⟨_, _, semiToStar, hasInitialFactorizations_semiToStar, c, hX, hc⟩

/-- A categorical equivalence preserves and reflects colimits of semisimplicial objects. -/
theorem IsColimitOf.comp {E : C ⟶ D} (hE : SSet.categoricalEquivalences E)
    {W : smallNerve.{u} (WithInitial SemiSimplexCategory)ᵒᵖ ⟶ C}
    {X : smallNerve.{u} SemiSimplexCategoryᵒᵖ ⟶ C} (h : IsColimitOf W X) :
    IsColimitOf (W ≫ E) (X ≫ E) := by
  rw [isColimitOf_iff] at h ⊢
  refine ⟨congrArg (· ≫ E) h.1, ?_⟩
  exact (isColimitDiagram_comp_iff_of_categoricalEquivalences hE (semiConeMap ≫ W)).2 h.2

/-- A semisimplicial object has a colimit if its image under a categorical equivalence has one. -/
theorem exists_isColimitOf_of_comp {E : C ⟶ D} (hE : SSet.categoricalEquivalences E)
    {X : smallNerve.{u} SemiSimplexCategoryᵒᵖ ⟶ C}
    (h : ∃ W, IsColimitOf W (X ≫ E)) : ∃ W, IsColimitOf W X := by
  obtain ⟨W, hW⟩ := h
  obtain ⟨G, hG, hG'⟩ := (SSet.categoricalEquivalences_iff_exists_inverse E).1 hE
  have hG₁ : AreHomotopic (E ≫ G) (𝟙 C) := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hG
  have hG₂ : SSet.categoricalEquivalences G :=
    (SSet.categoricalEquivalences_iff_exists_inverse G).2 ⟨E, hG', hG⟩
  have h₁ := isColimitOf_iff.1 (hW.comp hG₂)
  have : Mono (simplicialRightConeDiagram.app (smallNerve.{u} SemiSimplexCategoryᵒᵖ)) := by
    change Mono (simplicialJoinInl (smallNerve.{u} SemiSimplexCategoryᵒᵖ) (Δ[0] : SSet.{u}))
    rw [← DiagramDecomposition.concreteJoinInl_comp_inv]
    infer_instance
  obtain ⟨c, hc, hc'⟩ := exists_areHomotopic_extension (simplicialRightConeDiagram.app _)
    (semiConeMap ≫ W ≫ G) (d := X) (by
      rw [inl_semiConeMap, h₁.1, Category.assoc]
      simpa using hG₁.comp_left X)
  exact exists_isColimitOf_of_cone hc ((isColimitDiagram_iff_of_areHomotopic hc').1 h₁.2)

/-- Two colimits of the same semisimplicial object give homotopic cones. -/
theorem areHomotopic_of_isColimitOf {X : smallNerve.{u} SemiSimplexCategoryᵒᵖ ⟶ C}
    {W W' : smallNerve.{u} (WithInitial SemiSimplexCategory)ᵒᵖ ⟶ C} (h : IsColimitOf W X)
    (h' : IsColimitOf W' X) : AreHomotopic (semiConeMap ≫ W) (semiConeMap ≫ W') := by
  rw [isColimitOf_iff] at h h'
  refine areHomotopic_of_isColimitDiagram_of_areHomotopic_base h.2 h'.2 ?_
  rw [inl_semiConeMap, inl_semiConeMap, h.1, h'.1]
  exact AreHomotopic.refl _

/-- Colimits of semisimplicial objects in functor quasicategories exist and are computed
pointwise. -/
theorem exists_isColimitOf_functor {Z : SSet.{u}}
    (X : smallNerve.{u} SemiSimplexCategoryᵒᵖ ⟶ (ihom Z).obj C)
    (h : ∀ z : Z _⦋0⦌, ∃ W, IsColimitOf W (X ≫ evalAtVertex z C)) :
    ∃ W, IsColimitOf W X ∧ ∀ z, IsColimitOf (W ≫ evalAtVertex z C) (X ≫ evalAtVertex z C) := by
  have hX (z : Z _⦋0⦌) : ∃ c : simplicialRightCone (smallNerve.{u} SemiSimplexCategoryᵒᵖ) ⟶ C,
      simplicialRightConeDiagram.app _ ≫ c = X ≫ evalAtVertex z C ∧ IsColimitDiagram c := by
    obtain ⟨W, hW⟩ := h z
    rw [isColimitOf_iff] at hW
    exact ⟨semiConeMap ≫ W, (inl_semiConeMap W).trans hW.1, hW.2⟩
  have : (functorSimplicialSet Z C).Quasicategory := functorSimplicialSet_quasicategory Z C
  obtain ⟨c, hc, hc'⟩ :=
    exists_colimitDiagram_functorSimplicialSet (S := Z) (D := C) X hX
  obtain ⟨W, hW⟩ := exists_isColimitOf_of_cone hc hc'
  refine ⟨W, hW, fun z ↦ ?_⟩
  replace hW := (isColimitOf_iff (C := functorSimplicialSet Z C)).1 hW
  rw [isColimitOf_iff]
  refine ⟨congrArg (· ≫ evalAtVertex z C) hW.1, ?_⟩
  refine (isColimitDiagram_functorSimplicialSet_iff (semiConeMap ≫ W) fun z ↦ ?_).1 hW.2 z
  obtain ⟨c', h₁, h₂⟩ := hX z
  refine ⟨c', h₁.trans ?_, h₂⟩
  exact congrArg (· ≫ evalAtVertex z C) (hW.1.symm.trans (inl_semiConeMap W).symm)

/-- A full subcategory reflects colimits of semisimplicial objects. -/
theorem isColimitOf_of_fullSubcategory (R : ObjectProperty C.HomotopyCategory)
    [(fullSubcategory C R : SSet.{u}).Quasicategory]
    {W : smallNerve.{u} (WithInitial SemiSimplexCategory)ᵒᵖ ⟶ (fullSubcategory C R : SSet.{u})}
    {X : smallNerve.{u} SemiSimplexCategoryᵒᵖ ⟶ (fullSubcategory C R : SSet.{u})}
    (h : IsColimitOf (W ≫ (fullSubcategory C R).ι) (X ≫ (fullSubcategory C R).ι)) :
    IsColimitOf W X := by
  rw [isColimitOf_iff] at h ⊢
  exact ⟨(cancel_mono (fullSubcategory C R).ι).1 h.1,
    isColimitDiagram_of_fullSubcategory R (semiConeMap ≫ W) h.2⟩

end HigherAlgebra.SemiSimplicial
