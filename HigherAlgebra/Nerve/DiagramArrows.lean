module

public import HigherAlgebra.Limits.NerveSquares
public import HigherAlgebra.Nerve.HomotopyDiagram
public import HigherAlgebra.Quasicategories.RepresentedMorphisms
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.AdjunctionCounits
public import HigherToposTheory.Chapter7.AbelianSheafCohomology
-- The components of `homotopyCategoryFunctorNerveMapIso` are not part of its interface.
import all HigherToposTheory.Chapter7.AbelianSheafCohomology

/-!
# Arrows of a diagram in the homotopy category

A map `F` from the nerve of a category `D` to a simplicial set `C` gives a functor from `D` to the
homotopy category of `C`. This file gives the rules for its values.

* `represents_comp` : an edge of the nerve goes to an arrow which represents the value of the
  functor at the corresponding arrow of `D`.
* `homotopyCategoryFunctorMap` : a transformation of diagrams gives a natural transformation.
* `IsComponent` : a morphism of the homotopy category is a component of a transformation.
* `represents_nerveSquare` : the edges of the image of a commutative square represent the images of
  its arrows.
-/

public section

open CategoryTheory MonoidalCategory Opposite
open CartesianMonoidalCategory (lift)
open HigherToposTheory.StronglySaturatedClasses
  (squareTopEdge squareBottomEdge squareLeftEdge squareRightEdge)
open HigherToposTheory.CohomologyProductFunctoriality (homotopyCategoryFunctor)
open HigherToposTheory.AbelianSheafCohomology (homotopyCategoryFunctorNerveMapIso)
open HigherToposTheory.SliceClassification (homEdge homEdge_naturality homEdge_yoneda
  homotopyPrecomp exists_homotopy_comp)
open HigherAlgebra.Limits HigherAlgebra.Quasicategories
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Nerve

variable {T D : Type u} [SmallCategory T] [SmallCategory D] {C : SSet.{u}} [C.Quasicategory]

/-- The image of an edge of the nerve represents the value of `homotopyCategoryFunctor F`. -/
theorem represents_symm_mk₁_comp (F : nerve D ⟶ C) {d d' : D} (f : d ⟶ d') :
    Represents (SSet.yonedaEquiv.symm (nerve.edgeMk f).edge ≫ F)
      ((homotopyCategoryFunctor F).map f) :=
  ⟨(nerve.edgeMk f).map F, SSet.yonedaEquiv_symm_comp _ _ |>.symm, rfl⟩

/-- If there is at most one arrow between two objects of `D`, then an edge of the nerve is
determined by its ends. Its image represents the value of `homotopyCategoryFunctor F` at the arrow
between them. -/
theorem represents_comp [Quiver.IsThin D] (F : nerve D ⟶ C) {d d' : D} (f : d ⟶ d')
    {a : (Δ[1] : SSet.{u}) ⟶ nerve D}
    (h₀ : (a.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)).obj 0 = d)
    (h₁ : (a.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1)).obj 0 = d') :
    Represents (a ≫ F) ((homotopyCategoryFunctor F).map f) := by
  obtain ⟨s, rfl⟩ := SSet.yonedaEquiv.symm.surjective a
  have k₀ := congrArg (fun x ↦ x.obj 0) (edge_app_zero (SSet.Edge.mk' s))
  have k₁ := congrArg (fun x ↦ x.obj 0) (edge_app_one (SSet.Edge.mk' s))
  obtain rfl : s = (nerve.edgeMk f).edge :=
    ComposableArrows.ext₁ (k₀.symm.trans h₀) (k₁.symm.trans h₁) (Subsingleton.elim _ _)
  exact represents_symm_mk₁_comp F f

omit [C.Quasicategory] in
/-- An arrow represents only one morphism, up to the equalities of its ends. -/
theorem _root_.HigherAlgebra.Quasicategories.Represents.comp_eqToHom {x y x' y' : C _⦋0⦌}
    {a : (Δ[1] : SSet.{u}) ⟶ C} {f : mk x ⟶ mk y} {f' : mk x' ⟶ mk y'} (h : Represents a f)
    (h' : Represents a f') (hx : mk x = mk x') (hy : mk y = mk y') :
    f ≫ eqToHom hy = eqToHom hx ≫ f' := by
  obtain ⟨⟨e, h₀, h₁⟩, he, rfl⟩ := h
  obtain ⟨⟨e', h₀', h₁'⟩, he', rfl⟩ := h'
  obtain rfl : e = e' := SSet.yonedaEquiv.symm.injective (he.trans he'.symm)
  subst h₀ h₁ h₀' h₁'
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]

/-- The components of the isomorphism `homotopyCategoryFunctorNerveMapIso` are given by equalities
of objects. -/
theorem exists_homotopyCategoryFunctorNerveMapIso_hom_app_eq (Φ : T ⥤ D) (F : nerve D ⟶ C)
    (a : T) : ∃ h, (homotopyCategoryFunctorNerveMapIso Φ F).hom.app a = eqToHom h :=
  have h : (nerveMap Φ).app (op ⦋0⦌) (nerveEquiv.symm a) = nerveEquiv.symm (Φ.obj a) :=
    ComposableArrows.ext₀ rfl
  ⟨congrArg (fun x ↦ mk (F.app (op ⦋0⦌) x)) h, rfl⟩

/-- The edges of the image of a commutative square represent the images of its arrows. -/
theorem represents_nerveSquare (F : nerve D ⟶ C) {W X Y Z : D} {f : W ⟶ X} {g : W ⟶ Y} {h : X ⟶ Z}
    {i : Y ⟶ Z} (s : CommSq f g h i) :
    Represents (squareTopEdge (nerveSquare s ≫ F)) ((homotopyCategoryFunctor F).map f) ∧
      Represents (squareLeftEdge (nerveSquare s ≫ F)) ((homotopyCategoryFunctor F).map g) ∧
      Represents (squareRightEdge (nerveSquare s ≫ F)) ((homotopyCategoryFunctor F).map h) ∧
      Represents (squareBottomEdge (nerveSquare s ≫ F)) ((homotopyCategoryFunctor F).map i) := by
  have key {a : (Δ[1] : SSet.{u}) ⟶ nerve D} {d d' : D} {k : d ⟶ d'}
      (ha : SSet.yonedaEquiv a = ComposableArrows.mk₁ k) :
      Represents (a ≫ F) ((homotopyCategoryFunctor F).map k) := by
    obtain rfl : SSet.yonedaEquiv.symm (nerve.edgeMk k).edge = a :=
      SSet.yonedaEquiv.symm_apply_eq.2 ha.symm
    exact represents_symm_mk₁_comp F k
  refine ⟨key (a := squareTopEdge (nerveSquare s)) ?_, key (a := squareLeftEdge (nerveSquare s)) ?_,
    key (a := squareRightEdge (nerveSquare s)) ?_, key (a := squareBottomEdge (nerveSquare s)) ?_⟩
  · exact ComposableArrows.ext₁ rfl rfl ((Category.comp_id f).trans
      ((Category.id_comp _).trans (Category.comp_id f)).symm)
  · exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp g).trans
      ((Category.id_comp _).trans (Category.comp_id g)).symm)
  · exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp h).trans
      ((Category.id_comp _).trans (Category.comp_id h)).symm)
  · exact ComposableArrows.ext₁ rfl rfl ((Category.comp_id i).trans
      ((Category.id_comp _).trans (Category.comp_id i)).symm)

/-! ### Transformations -/

section Transformation

variable {F G : nerve D ⟶ C}

/-- A transformation of diagrams gives a natural transformation of the functors to the homotopy
category. -/
@[expose] noncomputable def homotopyCategoryFunctorMap (α : SSet.Homotopy F G) :
    homotopyCategoryFunctor F ⟶ homotopyCategoryFunctor G where
  app d := homMk (homEdge α (nerveEquiv.symm d))
  naturality _ _ f := homEdge_naturality α (nerve.edgeMk f)

/-- The component of `homotopyCategoryFunctorMap α` at `d` is represented by the component of
`α`. -/
theorem represents_homotopyCategoryFunctorMap (α : SSet.Homotopy F G) (d : D) :
    Represents (lift (SSet.const (nerveEquiv.symm d)) (𝟙 _) ≫ α.h)
      ((homotopyCategoryFunctorMap α).app d) :=
  ⟨homEdge α (nerveEquiv.symm d), homEdge_yoneda α _, rfl⟩

private theorem isEquivalenceEdge_component {K L : SSet.{u}} {i : K ⟶ L}
    {F : L ⟶ C} {h : L ⊗ Δ[1] ⟶ C}
    (hh : i ▷ Δ[1] ≫ h = CartesianMonoidalCategory.fst _ _ ≫ i ≫ F) (k : K _⦋0⦌) :
    HigherToposTheory.IsEquivalenceEdge (lift (SSet.const (i.app (op ⦋0⦌) k)) (𝟙 Δ[1]) ≫ h) := by
  rw [← SSet.const_comp, ← CartesianMonoidalCategory.lift_whiskerRight, Category.assoc, hh,
    CartesianMonoidalCategory.lift_fst_assoc, SSet.const_comp]
  exact (represents_const _).isEquivalenceEdge_iff.2 inferInstance

/-- If the restriction of a transformation along a functor `Φ` is constant, then its components at
the objects `Φ a` are isomorphisms in the homotopy category. -/
theorem isIso_homotopyCategoryFunctorMap_app_of_constant (α : SSet.Homotopy F G)
    (Φ : T ⥤ D)
    (h : nerveMap Φ ▷ Δ[1] ≫ α.h = CartesianMonoidalCategory.fst _ _ ≫ nerveMap Φ ≫ F) (a : T) :
    IsIso ((homotopyCategoryFunctorMap α).app (Φ.obj a)) := by
  refine (represents_homotopyCategoryFunctorMap α (Φ.obj a)).isEquivalenceEdge_iff.1 ?_
  have e : nerveEquiv.symm (Φ.obj a) = (nerveMap Φ).app (op ⦋0⦌) (nerveEquiv.symm a) :=
    ComposableArrows.ext₀ rfl
  exact e ▸ isEquivalenceEdge_component h _

/-! ### Components -/

/-- The morphism `f` of the homotopy category is the component of the transformation `α` at `d`. -/
@[expose] def IsComponent (α : SSet.Homotopy F G) (d : D) {X Y : C _⦋0⦌} (f : mk X ⟶ mk Y) : Prop :=
  Represents (lift (SSet.const (nerveEquiv.symm d)) (𝟙 _) ≫ α.h) f

/-- The values of the natural transformation are the components. -/
theorem isComponent_app (α : SSet.Homotopy F G) (d : D) :
    IsComponent α d ((homotopyCategoryFunctorMap α).app d) :=
  represents_homotopyCategoryFunctorMap α d

namespace IsComponent

variable {α : SSet.Homotopy F G} {d : D} {X Y Z : C _⦋0⦌} {f f' : mk X ⟶ mk Y}

omit [C.Quasicategory] in
/-- The ends of a component are the values of the diagrams. -/
theorem ends_eq (h : IsComponent α d f) :
    F.app (op ⦋0⦌) (nerveEquiv.symm d) = X ∧ G.app (op ⦋0⦌) (nerveEquiv.symm d) = Y := by
  obtain ⟨e, he, -⟩ := h
  have he' : e.edge = (homEdge α (nerveEquiv.symm d)).edge :=
    SSet.yonedaEquiv.symm.injective (he.trans (homEdge_yoneda α _).symm)
  constructor
  · rw [← e.src_eq, he', SSet.Edge.src_eq]
  · rw [← e.tgt_eq, he', SSet.Edge.tgt_eq]

omit [C.Quasicategory] in
/-- A component is unique. -/
theorem unique (h : IsComponent α d f) (h' : IsComponent α d f') : f = f' :=
  Represents.unique h h'

/-- A component is the value of the natural transformation. -/
theorem app_eq {f : mk (F.app _ (nerveEquiv.symm d)) ⟶ mk (G.app _ (nerveEquiv.symm d))}
    (h : IsComponent α d f) : (homotopyCategoryFunctorMap α).app d = f :=
  (isComponent_app α d).unique h

/-- The components are natural in the object. -/
theorem comp_eq_comp {d d' : D} (φ : d ⟶ d') {X' Y' : C _⦋0⦌} {f : mk X ⟶ mk Y}
    {f' : mk X' ⟶ mk Y'} {a : mk X ⟶ mk X'} {b : mk Y ⟶ mk Y'} (h : IsComponent α d f)
    (h' : IsComponent α d' f')
    (ha : Represents (SSet.yonedaEquiv.symm (nerve.edgeMk φ).edge ≫ F) a)
    (hb : Represents (SSet.yonedaEquiv.symm (nerve.edgeMk φ).edge ≫ G) b) : a ≫ f' = f ≫ b := by
  obtain ⟨rfl, rfl⟩ := h.ends_eq
  obtain ⟨rfl, rfl⟩ := h'.ends_eq
  rw [← h.app_eq, ← h'.app_eq, ← (represents_symm_mk₁_comp F φ).unique ha,
    ← (represents_symm_mk₁_comp G φ).unique hb]
  exact (homotopyCategoryFunctorMap α).naturality φ

end IsComponent

omit [C.Quasicategory] in
/-- The components of the restriction along a functor `Φ`. -/
theorem isComponent_homotopyPrecomp_iff (Φ : T ⥤ D) (α : SSet.Homotopy F G) (a : T)
    {X Y : C _⦋0⦌} (f : mk X ⟶ mk Y) :
    IsComponent (homotopyPrecomp (nerveMap Φ) α) a f ↔ IsComponent α (Φ.obj a) f := by
  have e : (nerveMap Φ).app (op ⦋0⦌) (nerveEquiv.symm a) = nerveEquiv.symm (Φ.obj a) :=
    ComposableArrows.ext₀ rfl
  refine iff_of_eq (congrArg (Represents · f) ?_)
  change _ ≫ nerveMap Φ ▷ Δ[1] ≫ α.h = _
  rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight]
  exact congrArg (fun x ↦ lift x (𝟙 _) ≫ α.h) ((SSet.const_comp _ _).trans (congrArg _ e))

omit [C.Quasicategory] in
/-- Two transformations that agree after restriction have the same components. -/
theorem isComponent_iff_of_whiskerRight_eq {D' : Type u} [SmallCategory D'] {F' G' : nerve D' ⟶ C}
    {Φ : T ⥤ D} {Φ' : T ⥤ D'} {α : SSet.Homotopy F G} {β : SSet.Homotopy F' G'}
    (h : nerveMap Φ ▷ Δ[1] ≫ α.h = nerveMap Φ' ▷ Δ[1] ≫ β.h) (a : T) {X Y : C _⦋0⦌}
    (f : mk X ⟶ mk Y) : IsComponent α (Φ.obj a) f ↔ IsComponent β (Φ'.obj a) f := by
  rw [← isComponent_homotopyPrecomp_iff, ← isComponent_homotopyPrecomp_iff]
  exact iff_of_eq (congrArg (fun k ↦ Represents (lift _ (𝟙 _) ≫ k) f) h)

/-- Two transformations have a composite, and its components are the composites of the
components. -/
theorem exists_homotopy_isComponent_comp {H : nerve D ⟶ C} (α : SSet.Homotopy F G)
    (β : SSet.Homotopy G H) : ∃ γ : SSet.Homotopy F H, ∀ (d : D) {X Y Z : C _⦋0⦌}
      {f : mk X ⟶ mk Y} {g : mk Y ⟶ mk Z}, IsComponent α d f → IsComponent β d g →
        IsComponent γ d (f ≫ g) := by
  obtain ⟨γ, hγ⟩ := exists_homotopy_comp α β
  refine ⟨γ, fun d X Y Z f g hf hg ↦ ?_⟩
  obtain ⟨rfl, rfl⟩ := hf.ends_eq
  obtain ⟨-, rfl⟩ := hg.ends_eq
  obtain rfl := hf.app_eq
  obtain rfl := hg.app_eq
  exact ⟨homEdge γ _, homEdge_yoneda γ _, (hγ _).symm⟩

omit [C.Quasicategory] in
/-- The components of the constant transformation are the identities. -/
theorem isComponent_refl (F : nerve D ⟶ C) (d : D) :
    IsComponent (SSet.RelativeMorphism.Homotopy.refl _ : SSet.Homotopy F F) d
      (𝟙 (mk (F.app _ (nerveEquiv.symm d)))) := by
  obtain ⟨e, he, he'⟩ := represents_const (F.app _ (nerveEquiv.symm d))
  refine ⟨e, he.trans (Eq.trans ?_ (CartesianMonoidalCategory.lift_fst_assoc _ _ F).symm), he'⟩
  exact (SSet.const_comp _ _).symm

end Transformation

end HigherAlgebra.Nerve
