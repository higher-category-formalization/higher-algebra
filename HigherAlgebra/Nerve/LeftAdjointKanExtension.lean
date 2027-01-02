module

public import HigherAlgebra.Adjunction.UniversalArrowComposition
public import HigherAlgebra.Quasicategory.CocartesianComposite
public import HigherAlgebra.Quasicategory.MapsOverRetraction
import HigherAlgebra.Nerve.MapsOverValues
import HigherAlgebra.Nerve.ReflectionRetraction
import HigherAlgebra.Nerve.UniversalArrowKanExtension
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherAlgebra.Quasicategory.NerveCommaObject
import HigherToposTheory.Chapter3.CartesianCocartesianKanBase
import HigherAlgebra.Quasicategories.MappingSpaceEquivalences
import HigherToposTheory.Chapter1.ReedyStage.Filtration
import HigherToposTheory.Chapter2.OrdinaryCorrespondences
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter4.WeakExponentialLimit.ModelPresentation

/-!
# Relative left Kan extensions along left adjoint functors

Let `i : P ⥤ L` be a functor with a right adjoint, given by universal arrows `ε x : i (T x) ⟶ x`,
and let `q : X ⟶ S` be a coCartesian fibration. We consider restriction along `i`, from the maps
`nerve L ⟶ X` over `S` to the maps `nerve P ⟶ X` over `S`. An edge `α` from `F` to the restriction
of `s` is universal if the composite of its value at `T x` and the value of `s` at `ε x` is
coCartesian for every `x` (`isUniversalArrowAt_of_hasCocartesianComposite`), and every `F` has such
an edge (`exists_universalArrow_of_isCocartesianFibration`).
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherAlgebra.Adjunction HigherAlgebra.Quasicategories
open HigherAlgebra.Quasicategory (HasCocartesianComposite comp_overEvaluation
  exists_isUnit_restriction exists_overMappingSpace_iso exists_overMappingSpace_precomp
  overMappingSpaceVertexEquiv_left_app overEvaluation homMk_overEvaluation_naturality
  isIso_homMk_of_overEvaluation isIso_homMk_overEvaluation_of_isCocartesianEdge
  overMappingSpace_hom_ext)
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration fullSubcategory nerveEdge
  nerveVertex overMappingSpace overMappingSpaceVertexEquiv)
open HigherToposTheory.OrdinaryCorrespondence (Collage Correspondence)
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom
  functionSpaceDiagramPoint)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Nerve

variable {P L : Type u} [SmallCategory P] [SmallCategory L]

private theorem comp_nerveVertex {C D : Type u} [SmallCategory C] [SmallCategory D] (H : C ⥤ D)
    (x : C) : (nerveMap H).app (op ⦋0⦌) (nerveVertex x) = nerveVertex (H.obj x) :=
  ComposableArrows.ext₀ rfl

/-- The edges of the homotopy of a strict reflection are the universal morphisms. -/
private theorem unit_nerveVertex {C D : Type u} [SmallCategory C] [SmallCategory D] {H : D ⥤ C}
    (R : StrictReflection H) (x : C) :
    R.reflectionHomotopy.unit (nerveVertex x) = nerveEdge (R.unit x) :=
  (Equiv.eq_symm_apply _).2
    (HigherToposTheory.WeakExponentialLimit.cylinderEdge_nerveNatTransCylinder _ _)

/-! ### The collage of a functor -/

section Collage

variable (i : P ⥤ L)

/-- The arrows `i p ⟶ x`. -/
private abbrev arrowsFrom : Correspondence P L := i.op.prod (𝟭 L) ⋙ Functor.hom L

/-- The inclusion of `P` in the collage. -/
private def sourceInclusion : P ⥤ Collage (arrowsFrom i) where
  obj := .inl
  map f := f

/-- The inclusion of `L` in the collage. -/
private def targetInclusion : L ⥤ Collage (arrowsFrom i) where
  obj := .inr
  map f := f

private instance : (sourceInclusion i).Full := ⟨fun f ↦ ⟨f, rfl⟩⟩

private instance : (sourceInclusion i).Faithful := ⟨fun h ↦ h⟩

private theorem sourceInclusion_injective : Function.Injective (sourceInclusion i).obj :=
  fun _ _ ↦ Sum.inl.inj

private instance : (targetInclusion i).Faithful := ⟨fun h ↦ h⟩

private theorem targetInclusion_injective : Function.Injective (targetInclusion i).obj :=
  fun _ _ ↦ Sum.inr.inj

/-- The arrow of the collage that corresponds to an arrow `i p ⟶ x`. -/
private def arrow {p : P} {x : L} (f : i.obj p ⟶ x) :
    (sourceInclusion i).obj p ⟶ (targetInclusion i).obj x := f

private theorem map_comp_arrow {p p' : P} {x : L} (g : p ⟶ p') (f : i.obj p' ⟶ x) :
    (sourceInclusion i).map g ≫ arrow i f = arrow i (i.map g ≫ f) := by
  change i.map g ≫ f ≫ 𝟙 _ = i.map g ≫ f
  rw [Category.comp_id]

private theorem arrow_comp_map {p : P} {x y : L} (f : i.obj p ⟶ x) (g : x ⟶ y) :
    arrow i f ≫ (targetInclusion i).map g = arrow i (f ≫ g) := by
  change i.map (𝟙 p) ≫ f ≫ g = f ≫ g
  rw [i.map_id, Category.id_comp]

/-- The category `L` is a reflective subcategory of the collage. -/
private def collageReflection : StrictReflection (targetInclusion i) where
  obj
    | .inl p => i.obj p
    | .inr x => x
  unit
    | .inl p => arrow i (𝟙 (i.obj p))
    | .inr x => 𝟙 x
  bijective
    | .inl p, z => by
      refine ⟨fun f g h ↦ ?_, fun f ↦ ⟨f, ?_⟩⟩
      · have h : arrow i _ ≫ (targetInclusion i).map f = arrow i _ ≫ (targetInclusion i).map g := h
        rw [arrow_comp_map, arrow_comp_map, Category.id_comp, Category.id_comp] at h
        exact h
      · exact (arrow_comp_map i _ _).trans (congrArg (arrow i) (Category.id_comp _))
    | .inr x, z => by
      refine ⟨fun f g h ↦ ?_, fun f ↦ ⟨f, Category.id_comp (X := x) f⟩⟩
      exact (Category.id_comp (X := x) f).symm.trans
        (h.trans (Category.id_comp (X := x) g))
  obj_obj _ := rfl
  unit_obj _ := rfl

private theorem sourceInclusion_comp_reflection :
    sourceInclusion i ⋙ (collageReflection i).functor = i := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun p p' g ↦ ?_
  refine Eq.trans ?_ ((Category.id_comp (X := i.obj p) _).trans
    (Category.comp_id (Y := i.obj p') _)).symm
  refine (collageReflection i).hom_ext (((collageReflection i).unit_lift _).trans ?_)
  refine (map_comp_arrow i g _).trans (Eq.trans ?_ (arrow_comp_map i (𝟙 _) (i.map g)).symm)
  exact congrArg (arrow i) ((Category.comp_id (Y := i.obj p') (i.map g)).trans
    (Category.id_comp (X := i.obj p) (i.map g)).symm)

private theorem objectsOf_nerveImage_iff (x : Collage (arrowsFrom i)) :
    objectsOf (Quasicategory.nerveImage (sourceInclusion i)) x ↔
      ∃ p, x = (sourceInclusion i).obj p :=
  exists_congr fun _ ↦ ⟨fun h ↦ congrArg nerveEquiv h, fun h ↦ by subst h; rfl⟩

private theorem isTerminalArrow_arrow {x : L} {p : P} {e : i.obj p ⟶ x}
    (he : ∀ (p' : P) (f : i.obj p' ⟶ x), ∃! g : p' ⟶ p, i.map g ≫ e = f) :
    IsTerminalArrow (Quasicategory.nerveImage (sourceInclusion i)) (arrow i e) where
  prop := (objectsOf_nerveImage_iff i _).2 ⟨p, rfl⟩
  existsUnique y hy f := by
    obtain ⟨p', rfl⟩ := (objectsOf_nerveImage_iff i _).1 hy
    refine (existsUnique_congr fun g ↦ ?_).2 (he p' f)
    exact Eq.congr_left (map_comp_arrow i g e)

private theorem isTerminalArrow_id (p : P) :
    IsTerminalArrow (Quasicategory.nerveImage (sourceInclusion i))
      (𝟙 ((sourceInclusion i).obj p)) where
  prop := (objectsOf_nerveImage_iff i _).2 ⟨p, rfl⟩
  existsUnique _ _ f := ⟨f, Category.comp_id f, fun g hg ↦ (Category.comp_id g).symm.trans hg⟩

end Collage

/-! ### Kan extensions -/

variable {S X : SSet.{u}}

variable [X.Quasicategory] [S.Quasicategory] {q : X ⟶ S} {i : P ⥤ L} {T : L → P}
  {ε : ∀ x, i.obj (T x) ⟶ x} {G : nerve L ⟶ S}

omit [X.Quasicategory] [S.Quasicategory] in
private theorem quasicategory_overMappingSpace [InnerFibration q] {K : SSet.{u}} (a : K ⟶ S) :
    (overMappingSpace (Over.mk a) (Over.mk q)).Quasicategory :=
  have : InnerFibration (Over.mk q).hom := ‹InnerFibration q›
  HigherToposTheory.PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ _

omit [X.Quasicategory] in
private theorem hpre {K₁ K₂ K₃ : SSet.{u}} (k : K₁ ⟶ K₂) (l : K₂ ⟶ K₃) :
    (pre l).app X ≫ (pre k).app X = (pre (k ≫ l)).app X :=
  (NatTrans.congr_app (pre_map k l) X).symm

omit [X.Quasicategory] [S.Quasicategory] in
/-- The two descriptions of the map that belongs to a vertex of a section space agree. -/
private theorem strictSectionVertexEquiv_val {K : SSet.{u}} (a : K ⟶ S)
    (x : (overMappingSpace (Over.mk a) (Over.mk q)) _⦋0⦌) :
    (HigherToposTheory.PointwiseKanExtension.strictSectionVertexEquiv q a x).val =
      (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk q) x).left := by
  have h : (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv q a _ (𝟙 _)).val =
      uncurry (𝟙 _ ≫ pullback.fst ((ihom K).map q) (functionSpaceDiagramPoint a)) := rfl
  refine (HigherToposTheory.PointwiseKanExtension.strictSectionVertexEquiv_parameter q a
    (𝟙 _) x).trans ?_
  rw [HigherToposTheory.PointwiseKanExtension.sectionSpaceParameterFamily_eq, h, Category.id_comp,
    Quasicategory.overMappingSpaceVertexEquiv_left_eq, ← Category.assoc]
  refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · rw [Category.assoc, CartesianMonoidalCategory.braiding_hom_fst,
      CartesianMonoidalCategory.lift_snd]
    exact (CartesianMonoidalCategory.lift_fst _ _).symm
  · simp

/-- Every map `F` on the nerve of `P` has an edge `α` to the restriction of a map `s` such that the
composites of the values of `α` with the values of `s` at the arrows `ε x` are coCartesian. The edge
`α` is a universal arrow for the restriction. -/
theorem exists_universalArrow_of_isCocartesianFibration (hq : IsCocartesianFibration q)
    (hε : ∀ x p (f : i.obj p ⟶ x), ∃! g : p ⟶ T x, i.map g ≫ ε x = f)
    [(overMappingSpace (Over.mk G) (Over.mk q)).Quasicategory]
    [(overMappingSpace (Over.mk (nerveMap i ≫ G)) (Over.mk q)).Quasicategory]
    {res : overMappingSpace (Over.mk G) (Over.mk q) ⟶
      overMappingSpace (Over.mk (nerveMap i ≫ G)) (Over.mk q)}
    (hres : res ≫ pullback.fst ((ihom _).map q) (functionSpaceDiagramPoint (nerveMap i ≫ G)) =
      pullback.fst ((ihom _).map q) (functionSpaceDiagramPoint G) ≫ (pre (nerveMap i)).app X)
    (F : (overMappingSpace (Over.mk (nerveMap i ≫ G)) (Over.mk q)) _⦋0⦌) :
    ∃ (s : (overMappingSpace (Over.mk G) (Over.mk q)) _⦋0⦌) (α : Edge F (res.app (op ⦋0⦌) s)),
      (∀ x, HasCocartesianComposite q
        (SSet.yonedaEquiv.symm α.edge ≫ overEvaluation _ q (nerveVertex (T x)))
        (nerveEdge (ε x) ≫ (overMappingSpaceVertexEquiv (Over.mk G) (Over.mk q) s).left)) ∧
      ∀ z, IsUniversalArrowAt res α z := by
  have : InnerFibration q :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  have hp := hq.categoricalFibrations
  let l := nerveMap (sourceInclusion i)
  let c := nerveMap (targetInclusion i)
  let R := (collageReflection i).reflectionHomotopy
  have hlr : l ≫ R.retraction = nerveMap i :=
    congrArg nerveMap (sourceInclusion_comp_reflection i)
  let Pr := Quasicategory.nerveImage (sourceInclusion i)
  obtain ⟨k, hk⟩ := Quasicategory.exists_nerve_iso_fullSubcategory _ (sourceInclusion_injective i)
  -- the left Kan extension to the collage
  let F' := (overMappingSpaceVertexEquiv (Over.mk (nerveMap i ≫ G)) (Over.mk q) F).left
  have hF' : F' ≫ q = nerveMap i ≫ G := Over.w (overMappingSpaceVertexEquiv _ _ F)
  have ht (d : Collage (arrowsFrom i)) : ∃ (a : Collage (arrowsFrom i)) (e : a ⟶ d),
      IsTerminalArrow Pr e := by
    obtain p | x := d
    · exact ⟨_, _, isTerminalArrow_id i p⟩
    · exact ⟨_, _, isTerminalArrow_arrow i (hε x)⟩
  choose t e he using ht
  obtain ⟨S₀, hS₀⟩ := exists_isPointwiseRelativeLeftKanExtension_of_isTerminalArrow hq he
    (F₀ := k.inv ≫ F') (G := R.retraction ≫ G) (by
      rw [Category.assoc, hF', ← hlr, Iso.inv_comp_eq, ← Category.assoc k.hom, hk,
        Category.assoc])
  have hlS : l ≫ S₀ = F' := by
    refine (congrArg (· ≫ S₀) hk).symm.trans ((Category.assoc _ _ _).trans ?_)
    rw [hS₀.prefix_eq, Iso.hom_inv_id_assoc]
  have hcocart (x : L) : IsCocartesianEdge q (nerveEdge (arrow i (ε x)) ≫ S₀) :=
    (isRelativeColimitDiagram_inducedCommaCone_iff (isTerminalArrow_arrow i (hε x)) S₀).1
      (hS₀.pointwise _)
  have : Mono (nerveMap (targetInclusion i)) :=
    HigherToposTheory.ReedyStage.mono_nerveMap_of_obj_injective _ (targetInclusion_injective i)
  have hcR : c ≫ R.retraction = 𝟙 _ := R.comp_retraction
  -- the restriction maps
  have := quasicategory_overMappingSpace (q := q) (R.retraction ≫ G)
  obtain ⟨cK, hcK, -⟩ := exists_overMappingSpace_precomp (p := q) c (a := G)
    (b := R.retraction ≫ G) (by rw [← Category.assoc, hcR, Category.id_comp])
  obtain ⟨rK, hrK, -⟩ := exists_overMappingSpace_precomp (p := q) R.retraction
    (a := R.retraction ≫ G) (b := G) rfl
  obtain ⟨lK, hlK, -⟩ := exists_overMappingSpace_precomp (p := q) l (a := nerveMap i ≫ G)
    (b := R.retraction ≫ G) (by rw [← Category.assoc, hlr])
  obtain rfl : rK ≫ lK = res := overMappingSpace_hom_ext (by
    rw [Category.assoc, hlK, ← Category.assoc, hrK, Category.assoc, hres, hpre, hlr])
  let S₁ : (overMappingSpace (Over.mk (R.retraction ≫ G)) (Over.mk q)) _⦋0⦌ :=
    (overMappingSpaceVertexEquiv _ _).symm (Over.homMk S₀ hS₀.base_eq)
  have hS₁ : (overMappingSpaceVertexEquiv (Over.mk (R.retraction ≫ G)) (Over.mk q) S₁).left = S₀ :=
    congrArg (fun g : Over.mk (R.retraction ≫ G) ⟶ Over.mk q ↦ g.left) (Equiv.apply_symm_apply _ _)
  have hF₁ : lK.app (op ⦋0⦌) S₁ = F := by
    apply (overMappingSpaceVertexEquiv (Over.mk (nerveMap i ≫ G)) (Over.mk q)).injective
    apply Over.OverMorphism.ext
    rw [overMappingSpaceVertexEquiv_left_app hlK, hS₁]
    exact hlS
  clear_value F'
  subst hF₁
  have hη := exists_isUnit_restriction (p := q) (a := G) R
    (StrictReflection.homotopy_comp_retraction _) rfl hcK hrK
  obtain ⟨η, hη, hη'⟩ := hη
  have hl (z) : LeanFormalizations.Quasicategories.HasSimplicialHomotopyInverse
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap lK S₁ z) := by
    obtain ⟨c', hc'⟩ := exists_overMappingSpace_iso (p := q) k (a := nerveMap i ≫ G)
      (b := (fullSubcategory _ Pr).ι ≫ R.retraction ≫ G)
      (by rw [← Category.assoc, hk, ← Category.assoc, hlr])
    let r := LeanFormalizations.Quasicategories.sectionSpaceRestriction
      (fullSubcategory (nerve (Collage (arrowsFrom i))) Pr).ι q (R.retraction ≫ G)
    have : (LeanFormalizations.Quasicategories.sectionSpace q
        ((fullSubcategory _ Pr).ι ≫ R.retraction ≫ G)).Quasicategory :=
      quasicategory_overMappingSpace (q := q) ((fullSubcategory _ Pr).ι ≫ R.retraction ≫ G)
    obtain rfl : r ≫ c'.hom = lK := overMappingSpace_hom_ext (by
      rw [Category.assoc, hc', hlK, ← Category.assoc]
      refine (congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans ?_
      rw [Category.assoc, hpre, hk])
    refine hasSimplicialHomotopyInverse_rightMappingSpaceMap_comp
      (hasSimplicialHomotopyInverse_rightMappingSpaceMap_of_geometric
        (HigherToposTheory.simplicialGeometricWeakEquivalences_of_trivialKanFibrations
          (open HigherToposTheory.PointwiseKanExtension in
            trivialKanFibrations_rightMappingSpaceRestriction_of_pointwise
            Pr q _ hp S₁ z ?_)))
      (hasSimplicialHomotopyInverse_rightMappingSpaceMap_of_isIso _ _ _)
    have h : (HigherToposTheory.PointwiseKanExtension.strictSectionVertexEquiv q _ S₁).val = S₀ :=
      (strictSectionVertexEquiv_val _ _).trans hS₁
    rw [h]
    refine ⟨rfl, hS₀.base_eq, hS₀.pointwise⟩
  refine ⟨cK.app _ S₁, (η.component S₁).map lK, fun x ↦ ?_, fun z ↦ ?_⟩
  · have h₁ := Quasicategory.hasCocartesianComposite_map (q := q) (f := arrow i (𝟙 (i.obj (T x))))
      (g := (targetInclusion i).map (ε x)) (h := arrow i (ε x))
      ((arrow_comp_map i _ _).trans (congrArg (arrow i) (Category.id_comp _))) S₀ (hcocart x)
    convert h₁ using 1
    · rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc, comp_overEvaluation hlK]
      refine (hη' S₁ _).trans ?_
      rw [hS₁, comp_nerveVertex]
      exact congrArg (· ≫ S₀) (unit_nerveVertex _ _)
    · rw [overMappingSpaceVertexEquiv_left_app hcK, hS₁, ← Category.assoc,
        Quasicategory.nerveEdge_comp_nerveMap]
  · exact (isUniversalArrowAt_comp_iff (g := lK) (g' := rK) (y := S₁) (v := η.component S₁)
      ((isUniversalArrowAt_iff_of_isIso (u := Edge.id _) (by
        rw [SSet.HomotopyCategory.homMk_id]
        infer_instance)).2 (hl _))
      (Edge.CompStruct.idComp _)).2 (hη S₁ z)

/-- An edge `α` from `F` to the restriction of `s` is a universal arrow for the restriction if the
composites of its values with the values of `s` at the arrows `ε x` are coCartesian. -/
theorem isUniversalArrowAt_of_hasCocartesianComposite (hq : IsCocartesianFibration q)
    (hε : ∀ x p (f : i.obj p ⟶ x), ∃! g : p ⟶ T x, i.map g ≫ ε x = f)
    [(overMappingSpace (Over.mk G) (Over.mk q)).Quasicategory]
    [(overMappingSpace (Over.mk (nerveMap i ≫ G)) (Over.mk q)).Quasicategory]
    {res : overMappingSpace (Over.mk G) (Over.mk q) ⟶
      overMappingSpace (Over.mk (nerveMap i ≫ G)) (Over.mk q)}
    (hres : res ≫ pullback.fst ((ihom _).map q) (functionSpaceDiagramPoint (nerveMap i ≫ G)) =
      pullback.fst ((ihom _).map q) (functionSpaceDiagramPoint G) ≫ (pre (nerveMap i)).app X)
    {F : (overMappingSpace (Over.mk (nerveMap i ≫ G)) (Over.mk q)) _⦋0⦌}
    {s : (overMappingSpace (Over.mk G) (Over.mk q)) _⦋0⦌} {α : Edge F (res.app (op ⦋0⦌) s)}
    (hα : ∀ x, HasCocartesianComposite q
        (SSet.yonedaEquiv.symm α.edge ≫ overEvaluation _ q (nerveVertex (T x)))
        (nerveEdge (ε x) ≫ (overMappingSpaceVertexEquiv (Over.mk G) (Over.mk q) s).left))
    (z : (overMappingSpace (Over.mk G) (Over.mk q)) _⦋0⦌) : IsUniversalArrowAt res α z := by
  have : InnerFibration q :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  obtain ⟨s', α', hα', hu⟩ := exists_universalArrow_of_isCocartesianFibration hq hε hres F
  obtain ⟨φ, hφ⟩ := (HigherToposTheory.bijective_homMk_comp_map_of_universalArrow res α' hu
    (HomotopyCategory.mk s)).2 (homMk α)
  obtain ⟨h, rfl⟩ := exists_edge_of_homotopyCategory_hom φ
  obtain ⟨τ⟩ := Quasicategory.nonempty_compStruct_iff (e := α') (f := h.map res) (g := α) |>.2 hφ
  refine (hu z).of_target τ (isIso_homMk_of_overEvaluation h fun v ↦ ?_)
  obtain ⟨x, rfl⟩ : ∃ x, nerveVertex x = v := ⟨nerveEquiv v, nerveEquiv.symm_apply_apply v⟩
  refine isIso_homMk_overEvaluation_of_isCocartesianEdge h _ ?_
  have hev : res ≫ overEvaluation (nerveMap i ≫ G) q (nerveVertex (T x)) =
      overEvaluation G q (nerveVertex (i.obj (T x))) := by
    rw [comp_overEvaluation hres, comp_nerveVertex]
  -- the composites for a map `t` with an edge `β` from `F`
  have key (t) (β : Edge F (res.app (op ⦋0⦌) t)) (hβ : HasCocartesianComposite q
        (SSet.yonedaEquiv.symm β.edge ≫ overEvaluation _ q (nerveVertex (T x)))
        (nerveEdge (ε x) ≫ (overMappingSpaceVertexEquiv (Over.mk G) (Over.mk q) t).left)) :
      ∃ (b : Edge ((overEvaluation _ q (nerveVertex (T x))).app (op ⦋0⦌) F)
          ((overEvaluation G q (nerveVertex (i.obj (T x)))).app (op ⦋0⦌) t))
        (k : Edge ((overEvaluation G q (nerveVertex (i.obj (T x)))).app (op ⦋0⦌) t)
          ((overEvaluation G q (nerveVertex x)).app (op ⦋0⦌) t))
        (c : Edge _ _), b.edge = (β.map (overEvaluation _ q (nerveVertex (T x)))).edge ∧
        SSet.yonedaEquiv.symm k.edge =
          nerveEdge (ε x) ≫ (overMappingSpaceVertexEquiv (Over.mk G) (Over.mk q) t).left ∧
        homMk b ≫ homMk k = homMk c ∧ IsCocartesianEdge q (SSet.yonedaEquiv.symm c.edge) := by
    let k := valueMap t (ε x)
    have hk := yonedaEquiv_symm_valueMap t (ε x)
    let b := (β.map (overEvaluation _ q (nerveVertex (T x)))).ofEq rfl
      (ConcreteCategory.congr_hom (congr_app hev (op ⦋0⦌)) t)
    obtain ⟨c, hc⟩ := exists_edge_of_homotopyCategory_hom (homMk b ≫ homMk k)
    refine ⟨b, k, c, rfl, hk, hc.symm, (Quasicategory.hasCocartesianComposite_iff hc.symm).1 ?_⟩
    rw [hk]
    convert hβ using 1
    exact (SSet.yonedaEquiv_symm_comp β.edge (overEvaluation _ q (nerveVertex (T x)))).symm
  obtain ⟨b', k', c', hb', hk', hc', hq'⟩ := key s' α' (hα' x)
  obtain ⟨b, k, c, hb, hk, hc, hq₁⟩ := key s α (hα x)
  have hn : homMk k' ≫ homMk (h.map (overEvaluation G q (nerveVertex x))) =
      homMk (h.map (overEvaluation G q (nerveVertex (i.obj (T x))))) ≫ homMk k :=
    homMk_overEvaluation_naturality h (nerve.edgeMk (ε x)) hk' hk
  have hbb : homMk b' ≫ homMk (h.map (overEvaluation G q (nerveVertex (i.obj (T x))))) = homMk b :=
    HomotopyCategory.homMk_comp_homMk ((τ.map (overEvaluation _ q (nerveVertex (T x)))).ofEq
      hb'.symm (ConcreteCategory.congr_hom (congr_app hev (op ⦋1⦌)) h.edge) hb.symm)
  obtain ⟨τ'⟩ := Quasicategory.nonempty_compStruct_iff.2
    (show homMk c' ≫ homMk (h.map (overEvaluation G q (nerveVertex x))) = homMk c by
      rw [← hc', Category.assoc, hn]
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ homMk k) hbb).trans hc))
  exact (Quasicategory.isCocartesianEdge_iff_of_compStruct τ' hq').2 hq₁

end HigherAlgebra.Nerve
