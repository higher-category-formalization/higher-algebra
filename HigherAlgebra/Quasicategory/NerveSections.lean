module

public import HigherAlgebra.Quasicategory.MapsOverSubcategory
public import HigherToposTheory.Chapter6.OrdinarySimplicialObjects
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import HigherToposTheory.Chapter4.NerveHomotopyTheorems

/-!
# Nerves of categories of lifts

Let `π : D ⥤ A` and `F : B ⥤ A` be functors of ordinary categories. The functors `G : B ⥤ D` with
`G ⋙ π = F` and the natural transformations over the identity of `F` form a category. It is the
fiber over `F` of the functor `(B ⥤ D) ⥤ (B ⥤ A)`. For a property `Q` of maps of nerves, let
`NerveLifts F π Q` be the full subcategory of the functors whose nerve has the property `Q`.

The nerve of this category is isomorphic to the simplicial set `mapsOverSubcomplex` of the maps from
the nerve of `B` to the nerve of `D` over the nerve of `A` with the property `Q`
(`exists_iso_mapsOverSubcomplex`). The reason is that the nerve of `B ⥤ D` is the simplicial set of
all maps from the nerve of `B` to the nerve of `D`, and that both sides contain the same simplices.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift)
open HigherToposTheory (nerveFunctorCategoryComparison)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {A B D : Type u} [SmallCategory A] [SmallCategory B] [SmallCategory D]

/-! ### Constant simplices -/

private lemma mk₀_map (b : B) {x y : Fin 1} (g : x ⟶ y) : (ComposableArrows.mk₀ b).map g ≍ 𝟙 b := by
  obtain rfl : x = 0 := Subsingleton.elim _ _
  obtain rfl : y = 0 := Subsingleton.elim _ _
  obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
  exact heq_of_eq (CategoryTheory.Functor.map_id _ _)

/-- An object as a vertex of the nerve. -/
private def vertex (b : B) : (nerve B) _⦋0⦌ := ComposableArrows.mk₀ b

/-- The simplices of a constant map to a nerve are constant functors. -/
private lemma const_vertex_app (b : B) {X : SSet.{u}} (n : SimplexCategoryᵒᵖ) (z : X.obj n) :
    (show Fin (n.unop.len + 1) ⥤ B from
      (SSet.const (vertex b) : X ⟶ nerve B).app n z) = (Functor.const _).obj b := by
  let g := (SimplexCategory.toCat.map (n.unop.const ⦋0⦌ 0)).toFunctor
  refine show g ⋙ ComposableArrows.mk₀ b = _ from ?_
  exact Functor.hext (fun _ ↦ rfl) fun i j f ↦ mk₀_map b (g.map f)

private lemma point_nerveMap (F : B ⥤ A) : functionSpaceDiagramPoint (nerveMap F) =
    SSet.const (vertex F) ≫ nerveFunctorCategoryComparison B A := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.const_comp, SSet.yonedaEquiv_const, ← Equiv.eq_symm_apply]
  exact (HigherToposTheory.nerveFunctorCategoryComparison_vertex F).symm

/-- Evaluation at an object, on nerves of functor categories. -/
theorem nerveFunctorCategoryComparison_comp_ev (b : B) :
    nerveFunctorCategoryComparison B D ≫
      lift (SSet.const (ComposableArrows.mk₀ b : (nerve B) _⦋0⦌)) (𝟙 _) ≫
        (ihom.ev (nerve B)).app (nerve D) = nerveMap ((evaluation B D).obj b) := by
  let c : (nerve B) _⦋0⦌ := vertex b
  have h₁ : nerveFunctorCategoryComparison B D ≫ lift (SSet.const c) (𝟙 _) =
      lift (SSet.const c) (𝟙 _) ≫ nerve B ◁ nerveFunctorCategoryComparison B D := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [SSet.comp_const]
    · simp
  have h₂ := HigherToposTheory.uncurry_nerveFunctorCategoryComparison B D
  rw [MonoidalClosed.uncurry_eq] at h₂
  change nerveFunctorCategoryComparison B D ≫ lift (SSet.const c) (𝟙 _) ≫ _ = _
  rw [← Category.assoc, h₁, Category.assoc, h₂]
  ext n s
  let s' : Fin (n.unop.len + 1) ⥤ (B ⥤ D) := s
  let k : Fin (n.unop.len + 1) ⥤ B := (SSet.const c : nerve (B ⥤ D) ⟶ _).app n s
  have hk : k = (Functor.const _).obj b := const_vertex_app b n s
  refine (congrArg ((nerveMap (HigherToposTheory.ordinaryDiagramEvaluation B D)).app n)
    (HigherToposTheory.nerveProdComparison_app B (B ⥤ D) n (k, s))).trans ?_
  change k.prod' s' ⋙ HigherToposTheory.ordinaryDiagramEvaluation B D =
    s' ⋙ (evaluation B D).obj b
  rw [hk]
  refine Functor.hext (fun _ ↦ rfl) fun i j f ↦ heq_of_eq ?_
  exact (HigherToposTheory.ordinaryDiagramEvaluation_map (𝟙 b) (s'.map f)).trans
    ((congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp _))

/-! ### The category of lifts -/

variable (F : B ⥤ A) (π : D ⥤ A) (Q : (nerve B ⟶ nerve D) → Prop)

/-- The property of a functor `G` with `G ⋙ π = F` that its nerve has the property `Q`. -/
def nerveLiftProperty : ObjectProperty (((Functor.whiskeringRight B D A).obj π).Fiber F) :=
  fun G ↦ Q (nerveMap (Functor.Fiber.fiberInclusion.obj G))

/-- The category of the functors `G : B ⥤ D` with `G ⋙ π = F` whose nerve has the property `Q`. Its
morphisms are the natural transformations over the identity of `F`. -/
abbrev NerveLifts : Type u := (nerveLiftProperty F π Q).FullSubcategory

/-- The functor that forgets that `G` is a lift of `F`. -/
def NerveLifts.forget : NerveLifts F π Q ⥤ (B ⥤ D) :=
  (nerveLiftProperty F π Q).ι ⋙ Functor.Fiber.fiberInclusion

variable {F π Q}

private lemma forget_comp : NerveLifts.forget F π Q ⋙ (Functor.whiskeringRight B D A).obj π =
    (Functor.const _).obj F :=
  congrArg ((nerveLiftProperty F π Q).ι ⋙ ·) Functor.Fiber.fiberInclusion_comp_eq_const

private lemma nerveMap_forget_comp :
    (nerveMap (NerveLifts.forget F π Q) ≫ nerveFunctorCategoryComparison B D) ≫
      (ihom (nerve B)).map (nerveMap π) =
        stdSimplex.isTerminalObj₀.from _ ≫ functionSpaceDiagramPoint (nerveMap F) := by
  rw [Category.assoc, ← HigherToposTheory.nerveFunctorCategoryComparison_natural, point_nerveMap,
    ← Category.assoc, ← Category.assoc, SSet.comp_const]
  refine congrArg (· ≫ _) ?_
  ext n s
  exact (congrArg (s ⋙ ·) forget_comp).trans (const_vertex_app F n s).symm

private instance (B D : Type u) [SmallCategory B] [SmallCategory D] :
    IsIso (nerveFunctorCategoryComparison B D) :=
  inferInstanceAs (IsIso (HigherToposTheory.nerveFunctorCategoryIso B D).hom)

private lemma injective_nerveMap_forget (n) :
    Function.Injective ((nerveMap (NerveLifts.forget F π Q)).app n) := by
  intro s t hst
  let s' : Fin (n.unop.len + 1) ⥤ NerveLifts F π Q := s
  let t' : Fin (n.unop.len + 1) ⥤ NerveLifts F π Q := t
  have h : s' ⋙ NerveLifts.forget F π Q = t' ⋙ NerveLifts.forget F π Q := hst
  have ho (i) : s'.obj i = t'.obj i :=
    ObjectProperty.FullSubcategory.ext
      (Functor.Fiber.fiberInclusion_obj_inj (Functor.congr_obj h i))
  have : (NerveLifts.forget F π Q).Faithful := Functor.Faithful.comp _ _
  refine show s' = t' from CategoryTheory.Functor.ext ho fun i j f ↦ ?_
  apply (NerveLifts.forget F π Q).map_injective
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, eqToHom_map, eqToHom_map]
  exact Functor.congr_hom h f

/-- A simplex of functors comes from a simplex of lifts if it gives a simplex of
`mapsOverSubcomplex`. -/
private lemma exists_forget_eq {n : SimplexCategoryᵒᵖ}
    (z : (mapsOverSubcomplex (nerveMap F) (nerveMap π) Q : SSet.{u}).obj n)
    (s : (nerve (B ⥤ D)).obj n) (hs : (nerveFunctorCategoryComparison B D).app n s =
      (mapsOverInclusion (nerveMap F) (nerveMap π) Q).app n z) :
    ∃ t, (nerveMap (NerveLifts.forget F π Q)).app n t = s := by
  let s' : Fin (n.unop.len + 1) ⥤ (B ⥤ D) := s
  have h₁ : s' ⋙ (Functor.whiskeringRight B D A).obj π = (Functor.const _).obj F := by
    have e₁ := ConcreteCategory.congr_hom (congr_app
      (HigherToposTheory.nerveFunctorCategoryComparison_natural (A := B) π) n) s
    have e₂ := ConcreteCategory.congr_hom (congr_app
      ((mapsOverInclusion_comp_map (nerveMap F) (nerveMap π) Q).trans
        (congrArg (_ ≫ ·) (point_nerveMap F))) n) z
    have e₃ := congrArg (((ihom (nerve B)).map (nerveMap π)).app n) hs
    have inj := (mono_iff_injective ((nerveFunctorCategoryComparison B A).app n)).1 inferInstance
    exact (show _ = _ from inj (e₁.trans (e₃.trans e₂))).trans (const_vertex_app F n _)
  have h₂ (i : Fin (n.unop.len + 1)) : Q (nerveMap (s'.obj i)) := by
    let v : ⦋0⦌ ⟶ n.unop := SimplexCategory.const _ _ i
    have e₁ := prop_of_mapsOverSubcomplex
      ((mapsOverSubcomplex (nerveMap F) (nerveMap π) Q : SSet.{u}).map v.op z)
    have e₂ := ConcreteCategory.congr_hom
      ((mapsOverInclusion (nerveMap F) (nerveMap π) Q).naturality v.op) z
    have e₃ := ConcreteCategory.congr_hom
      ((nerveFunctorCategoryComparison B D).naturality v.op) s
    have e₄ := congrArg (((ihom (nerve B)).obj (nerve D)).map v.op) hs
    have e₅ : (nerve (B ⥤ D)).map v.op s = nerveEquiv.symm (s'.obj i) := ComposableArrows.ext₀ rfl
    have e₆ := (e₂.trans (e₄.symm.trans e₃.symm)).trans
      (congrArg ((nerveFunctorCategoryComparison B D).app (op ⦋0⦌)) e₅)
    exact (congrArg Q ((congrArg _ e₆).trans
      (HigherToposTheory.nerveFunctorCategoryComparison_vertex (s'.obj i)))).mp e₁
  exact ⟨(nerveLiftProperty F π Q).lift (Functor.Fiber.inducedFunctor h₁) h₂, rfl⟩

variable (F π Q)

/-- The nerve of the category of lifts with the property `Q` is the simplicial set of maps of nerves
over the nerve of `A` with the property `Q`. The isomorphism is compatible with the comparison for
the category of all functors. -/
theorem exists_iso_mapsOverSubcomplex :
    ∃ L : nerve (NerveLifts F π Q) ≅ (mapsOverSubcomplex (nerveMap F) (nerveMap π) Q : SSet.{u}),
      L.hom ≫ mapsOverInclusion (nerveMap F) (nerveMap π) Q =
        nerveMap (NerveLifts.forget F π Q) ≫ nerveFunctorCategoryComparison B D := by
  obtain ⟨L, hL⟩ := exists_comp_mapsOverInclusion (a := nerveMap F) (p := nerveMap π) (Q := Q)
    (nerveMap (NerveLifts.forget F π Q) ≫ nerveFunctorCategoryComparison B D) nerveMap_forget_comp
    fun t ↦ by
      obtain ⟨G, rfl⟩ := nerveEquiv.symm.surjective t
      have h : (nerveMap (NerveLifts.forget F π Q)).app (op ⦋0⦌) (nerveEquiv.symm G) =
        nerveEquiv.symm ((NerveLifts.forget F π Q).obj G) := ComposableArrows.ext₀ rfl
      exact (congrArg Q ((congrArg (fun x ↦ (functionSpaceVertexEquiv _ _).symm
        ((nerveFunctorCategoryComparison B D).app (op ⦋0⦌) x)) h).trans
          (HigherToposTheory.nerveFunctorCategoryComparison_vertex _))).mpr G.property
  have hκ (n : SimplexCategoryᵒᵖ) :=
    (isIso_iff_bijective ((nerveFunctorCategoryComparison B D).app n)).1 inferInstance
  have hc (n : SimplexCategoryᵒᵖ) (t) :
      (mapsOverInclusion (nerveMap F) (nerveMap π) Q).app n (L.app n t) =
      (nerveFunctorCategoryComparison B D).app n ((nerveMap (NerveLifts.forget F π Q)).app n t) :=
    ConcreteCategory.congr_hom (congr_app hL n) t
  have hi (n : SimplexCategoryᵒᵖ) : IsIso (L.app n) := by
    rw [isIso_iff_bijective]
    refine ⟨fun s t h ↦ injective_nerveMap_forget n ((hκ n).1 ?_), fun z ↦ ?_⟩
    · rw [← hc, ← hc, h]
    · obtain ⟨s, hs⟩ := (hκ n).2 ((mapsOverInclusion (nerveMap F) (nerveMap π) Q).app n z)
      obtain ⟨t, rfl⟩ := exists_forget_eq z s hs
      exact ⟨t, (mono_iff_injective ((mapsOverInclusion (nerveMap F) (nerveMap π) Q).app n)).1
        inferInstance ((hc n t).trans hs)⟩
  have : IsIso L := NatIso.isIso_of_isIso_app L
  exact ⟨asIso L, hL⟩

end HigherAlgebra.Quasicategory
