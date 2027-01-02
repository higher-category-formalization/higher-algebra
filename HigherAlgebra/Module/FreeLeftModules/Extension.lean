module

public import HigherAlgebra.Module.FreeLeftModules.Pattern
public import HigherAlgebra.Quasicategory.MapsOverSubcategory
public import HigherAlgebra.Adjunction.UniversalArrowProduct
import HigherAlgebra.Nerve.LeftAdjointKanExtension
import HigherAlgebra.Operad.InertFamilySections
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.MapsOverCoproduct
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategories.MappingSpaceEquivalences
import HigherToposTheory.Chapter3.CartesianCocartesianKanBase
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory

/-!
# Free left modules as relative left Kan extensions

Let `H` be a pattern for free left modules with categories `i : P ⥤ L` and `C` (see
`FreeModulePattern`), and let `q : X ⟶ nerve L` be a coCartesian fibration of ∞-operads. We consider
maps of operads `M : nerve L ⟶ X` over `L` as modules. The restriction of `M` to `C` is the algebra
of `M`, and its value at the additional object is the underlying object of `M`.

Restriction from `L` to `C` and evaluation at the additional object are the composites of the
restriction `res` from `L` to `P` with functors `κ₁` and `κ₂`. On the maps on `P` which preserve
inert morphisms the pair of `κ₁` and `κ₂` is an equivalence. Hence an algebra `A` and an object `M₀`
give a map `F` on `P`. Its relative left Kan extension along `i` is the free module on `M₀`. We show
that it exists and that it is universal among the modules with a map of algebras from `A` and a map
of objects from `M₀` (`FreeModulePattern.exists_isFree_and_isUniversalArrowAt`). Here a module `M`
with an arrow from `M₀` to its underlying object is free (`FreeModulePattern.IsFree`) if it
satisfies the condition of a left Kan extension at the additional object.
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherAlgebra.Adjunction (IsUniversalArrowAt)
open HigherAlgebra.Quasicategories (bijective_mapHomotopyCategory_of_hasSimplicialHomotopyInverse)
open HigherAlgebra.Operad (IsInfinityOperad)
open HigherAlgebra.Nerve (WithIsolatedPoint valueMap restrictedValue)
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration nerveEdge nerveVertex
  overMappingSpace overMappingSpaceVertexEquiv)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse functionSpaceDiagramPoint
  rightMappingSpaceMap categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse
  exists_edge_of_homotopyCategory_hom isIso_toKanHomotopyCategory_map_iff_of_kan
  rightMappingSpaceMap_comp rightMappingSpace_kanComplex toKanHomotopyCategory)
open SSet.HomotopyCategory (homMk homMk_comp_homMk homMk_id)
open scoped Simplicial

universe u

namespace HigherAlgebra.Module

variable {C L P : Type u} [SmallCategory C] [SmallCategory L] [SmallCategory P]
  {r : L ⥤ FinitePointed.{u}} {i : P ⥤ L} {G : WithIsolatedPoint C ⥤ P}
  {X : SSet.{u}} [X.Quasicategory] {q : X ⟶ nerve L}

/-- The maps whose values at the families of the pattern are coCartesian. -/
private def FreeModulePattern.IsGood (H : FreeModulePattern r i G) (q : X ⟶ nerve L)
    (F : nerve P ⟶ X) : Prop :=
  ∀ x j, IsCocartesianEdge q (nerveEdge (H.f x j) ≫ F)

section Components

variable {a : nerve C ⟶ nerve L} {v : (nerve L) _⦋0⦌}
  {κ₁ : overMappingSpace (Over.mk (nerveMap i)) (Over.mk q) ⟶
    overMappingSpace (Over.mk a) (Over.mk q)}
  {κ₂ : overMappingSpace (Over.mk (nerveMap i)) (Over.mk q) ⟶
    pullback q (SSet.const v : (Δ[0] : SSet.{u}) ⟶ nerve L)}

private theorem FreeModulePattern.categoricalEquivalences_components (H : FreeModulePattern r i G)
    (hq : IsCocartesianFibration q) (hX : IsInfinityOperad (q ≫ nerveMap.{u, u} r))
    (ha : nerveMap (WithIsolatedPoint.incl C ⋙ G ⋙ i) = a)
    (hv : nerveVertex (i.obj (G.obj .isolated)) = v)
    (hκ₁ : κ₁ ≫ pullback.fst ((ihom _).map q) (functionSpaceDiagramPoint a) =
      pullback.fst ((ihom _).map q) (functionSpaceDiagramPoint (nerveMap i)) ≫
        (pre (nerveMap (WithIsolatedPoint.incl C ⋙ G))).app X)
    (hκ₂ : κ₂ ≫ pullback.fst _ _ = overEvaluation (nerveMap i) q (nerveVertex (G.obj .isolated))) :
    categoricalEquivalences ((mapsOverSubcomplex (nerveMap i) q (H.IsGood q)).ι ≫ lift κ₁ κ₂) := by
  have iq : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  have hv₀ : (nerveMap (G ⋙ i)).app (op ⦋0⦌) (nerveVertex .isolated) =
    nerveVertex (i.obj (G.obj .isolated)) := ComposableArrows.ext₀ rfl
  have hv' := hv₀.trans hv
  clear hv
  subst ha hv'
  have := H.nonempty_J
  obtain ⟨ρ, hρ, -⟩ := exists_overMappingSpace_precomp (p := q) (nerveMap G)
    (a := nerveMap (G ⋙ i)) (b := nerveMap i) rfl
  obtain ⟨f, hf, -⟩ := exists_overMappingSpace_precomp (p := q)
    (nerveMap (WithIsolatedPoint.incl C))
    (a := nerveMap (WithIsolatedPoint.incl C) ≫ nerveMap (G ⋙ i)) (b := nerveMap (G ⋙ i)) rfl
  let g : overMappingSpace (Over.mk (nerveMap (G ⋙ i))) (Over.mk q) ⟶ pullback q
      (SSet.const ((nerveMap (G ⋙ i)).app (op ⦋0⦌) (nerveVertex .isolated)) :
        (Δ[0] : SSet.{u}) ⟶ nerve L) :=
    pullback.lift (overEvaluation _ q (nerveVertex .isolated))
      (stdSimplex.isTerminalObj₀.from _) (by
      rw [overEvaluation_comp, SSet.comp_const])
  have hg : g ≫ pullback.fst _ _ = overEvaluation _ q (nerveVertex .isolated) :=
    pullback.lift_fst _ _ _
  have hi := isIso_lift_restriction_evaluation
    (WithIsolatedPoint.nonempty_isColimit_nerve C).some hf hg
  have hθ := Operad.categoricalEquivalences_restriction_of_inertFamily hq H.hasInertLifts
    H.hasSegalMappingSpaces hX G H.f H.existsUnique_f H.exists_f_eq_id
    (fun x j ↦ (H.isInertArrow_f x j).2) (fun x j ↦ (isInertArrow_iff.1 (H.isInertArrow_f x j)).1)
    H.elements H.f_elements (Q := H.IsGood q) (fun _ _ ↦ Iff.rfl)
    (θ := (mapsOverSubcomplex (nerveMap i) q (H.IsGood q)).ι ≫ ρ)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hρ).trans (Category.assoc _ _ _).symm))
  have h₁ : ρ ≫ f = κ₁ := by
    refine overMappingSpace_hom_ext ((Category.assoc _ _ _).trans ?_)
    refine (congrArg (ρ ≫ ·) hf).trans ((Category.assoc _ _ _).symm.trans ?_)
    refine (congrArg (· ≫ (pre (nerveMap (WithIsolatedPoint.incl C))).app X) hρ).trans
      ((Category.assoc _ _ _).trans (Eq.trans ?_ hκ₁.symm))
    exact congrArg (_ ≫ ·) (NatTrans.congr_app
      (pre_map (nerveMap (WithIsolatedPoint.incl C)) (nerveMap G)) X).symm
  have h₂ : ρ ≫ g = κ₂ := by
    refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, hg, comp_overEvaluation hρ, hκ₂]
    exact congrArg _ (ComposableArrows.ext₀ rfl)
  have h : ((mapsOverSubcomplex (nerveMap i) q (H.IsGood q)).ι ≫ ρ) ≫ lift f g =
      (mapsOverSubcomplex (nerveMap i) q (H.IsGood q)).ι ≫ lift κ₁ κ₂ := by
    rw [Category.assoc]
    exact congrArg (_ ≫ ·)
      ((CartesianMonoidalCategory.comp_lift _ _ _).trans (congrArg₂ lift h₁ h₂))
  exact h ▸ categoricalEquivalences.comp_mem _ _ hθ
    (@MorphismProperty.of_isIso _ _ categoricalEquivalences _ _ _ _ _ hi)

omit [X.Quasicategory] in
private theorem FreeModulePattern.isGood_iff (H : FreeModulePattern r i G)
    (F : (overMappingSpace (Over.mk (nerveMap i)) (Over.mk q)) _⦋0⦌) :
    H.IsGood q (overMappingSpaceVertexEquiv (Over.mk (nerveMap i)) (Over.mk q) F).left ↔
      ∀ x j, IsCocartesianEdge q (SSet.yonedaEquiv.symm (valueMap F (H.f x j)).edge) := by
  refine forall₂_congr fun x j ↦ ?_
  rw [Nerve.yonedaEquiv_symm_valueMap]

variable [(overMappingSpace (Over.mk (nerveMap i)) (Over.mk q)).Quasicategory]
  [(overMappingSpace (Over.mk a) (Over.mk q) ⊗
    pullback q (SSet.const v : (Δ[0] : SSet.{u}) ⟶ nerve L)).Quasicategory]

omit [(overMappingSpace (Over.mk (nerveMap i)) (Over.mk q)).Quasicategory] in
/-- Every pair of maps comes from a map with coCartesian values, up to an equivalence. -/
private theorem FreeModulePattern.exists_components (H : FreeModulePattern r i G)
    (h : categoricalEquivalences ((mapsOverSubcomplex (nerveMap i) q (H.IsGood q)).ι ≫ lift κ₁ κ₂))
    (y : (overMappingSpace (Over.mk a) (Over.mk q) ⊗
      pullback q (SSet.const v : (Δ[0] : SSet.{u}) ⟶ nerve L)) _⦋0⦌) :
    ∃ (F : (overMappingSpace (Over.mk (nerveMap i)) (Over.mk q)) _⦋0⦌)
      (β : Edge y ((lift κ₁ κ₂).app (op ⦋0⦌) F)), IsIso (homMk β) ∧
        ∀ x j, IsCocartesianEdge q (SSet.yonedaEquiv.symm (valueMap F (H.f x j)).edge) := by
  have iq : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  have := quasicategory_mapsOverSubcomplex (nerveMap i) q (H.IsGood q)
  have he := ((categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse _).1 h).1
  obtain ⟨F, ⟨e⟩⟩ := he.mem_essImage (HomotopyCategory.mk y)
  obtain ⟨β, hβ⟩ := exists_edge_of_homotopyCategory_hom e.inv
  refine ⟨(HomotopyCategory.objEquiv F).1, β, hβ ▸ (inferInstance : IsIso e.symm.hom),
    (H.isGood_iff _).1 ?_⟩
  exact (HigherToposTheory.mem_fullSubcategory_obj_zero _ _).1 (HomotopyCategory.objEquiv F).2

/-- The components determine the maps between maps with coCartesian values. -/
private theorem FreeModulePattern.hasSimplicialHomotopyInverse_components
    (H : FreeModulePattern r i G)
    (h : categoricalEquivalences ((mapsOverSubcomplex (nerveMap i) q (H.IsGood q)).ι ≫ lift κ₁ κ₂))
    {F F' : (overMappingSpace (Over.mk (nerveMap i)) (Over.mk q)) _⦋0⦌}
    (hF : ∀ x j, IsCocartesianEdge q (SSet.yonedaEquiv.symm (valueMap F (H.f x j)).edge))
    (hF' : ∀ x j, IsCocartesianEdge q (SSet.yonedaEquiv.symm (valueMap F' (H.f x j)).edge)) :
    HasSimplicialHomotopyInverse (rightMappingSpaceMap (lift κ₁ κ₂) F F') := by
  have iq : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  have := quasicategory_mapsOverSubcomplex (nerveMap i) q (H.IsGood q)
  let F₁ : (mapsOverSubcomplex (nerveMap i) q (H.IsGood q) : SSet.{u}) _⦋0⦌ :=
    ⟨F, (HigherToposTheory.mem_fullSubcategory_obj_zero _ _).2 ((H.isGood_iff _).2 hF)⟩
  let F₂ : (mapsOverSubcomplex (nerveMap i) q (H.IsGood q) : SSet.{u}) _⦋0⦌ :=
    ⟨F', (HigherToposTheory.mem_fullSubcategory_obj_zero _ _).2 ((H.isGood_iff _).2 hF')⟩
  have he := ((categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse _).1 h).2 F₁ F₂
  have hi : IsIso (rightMappingSpaceMap (mapsOverSubcomplex (nerveMap i) q (H.IsGood q)).ι F₁ F₂) :=
    HigherToposTheory.isIso_rightMappingSpaceMap_fullSubcategory_ι _ _ _
  have k₁ := rightMappingSpace_kanComplex F₁ F₂
  have k₂ := rightMappingSpace_kanComplex F F'
  have k₃ := rightMappingSpace_kanComplex ((lift κ₁ κ₂).app (op ⦋0⦌) F)
    ((lift κ₁ κ₂).app (op ⦋0⦌) F')
  rw [rightMappingSpaceMap_comp] at he
  have he' := (@isIso_toKanHomotopyCategory_map_iff_of_kan _ _ k₁ k₃ _).2 he
  replace he' := (congrArg IsIso (Functor.map_comp _ _ _)).mp he'
  have hi' := @Functor.map_isIso _ _ _ _ _ _ toKanHomotopyCategory _ hi
  exact (@isIso_toKanHomotopyCategory_map_iff_of_kan _ _ k₂ k₃ _).1
    (@IsIso.of_isIso_comp_left _ _ _ _ _ _ _ hi' he')

end Components

/-! ### CoCartesian edges and equivalences -/

section Edges

variable {S : SSet.{u}} [S.Quasicategory] {p : X ⟶ S} [InnerFibration p]

private theorem isCocartesianEdge_iff_of_comp {x y z : X _⦋0⦌} {e : Edge x y} {f : Edge y z}
    {g : Edge x z} (h : homMk e ≫ homMk f = homMk g)
    (he : IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge)) :
    IsCocartesianEdge p (SSet.yonedaEquiv.symm f.edge) ↔
      IsCocartesianEdge p (SSet.yonedaEquiv.symm g.edge) :=
  isCocartesianEdge_iff_of_compStruct (nonempty_compStruct_iff.2 h).some he

private theorem exists_inverse {x y : X _⦋0⦌} {e : Edge x y} (he : IsIso (homMk e)) :
    ∃ e' : Edge y x, homMk e ≫ homMk e' = 𝟙 _ ∧ homMk e' ≫ homMk e = 𝟙 _ := by
  obtain ⟨e', he'⟩ := exists_edge_of_homotopyCategory_hom (@inv _ _ _ _ (homMk e) he)
  exact ⟨e', (congrArg (homMk e ≫ ·) he').trans (@IsIso.hom_inv_id _ _ _ _ _ he),
    (congrArg (· ≫ homMk e) he').trans (@IsIso.inv_hom_id _ _ _ _ _ he)⟩

omit [X.Quasicategory] in
private theorem isIso_homMk_map {Y : SSet.{u}} (f : X ⟶ Y) {x y : X _⦋0⦌}
    {e : Edge x y} (he : IsIso (homMk e)) : IsIso (homMk (e.map f)) :=
  @Functor.map_isIso _ _ _ _ _ _ (mapHomotopyCategory f) _ he

private theorem isCocartesianEdge_of_comp_isIso {x y z : X _⦋0⦌} {e : Edge x y} {f : Edge y z}
    {g : Edge x z} (h : homMk e ≫ homMk f = homMk g) (hf : IsIso (homMk f))
    (hg : IsCocartesianEdge p (SSet.yonedaEquiv.symm g.edge)) :
    IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge) := by
  obtain ⟨f', h₁, h₂⟩ := exists_inverse hf
  have hf' : IsIso (homMk f') := ⟨_, h₂, h₁⟩
  refine (isCocartesianEdge_iff_of_comp (f := f') ?_ hg).1 (isCocartesianEdge_of_isIso_homMk p f')
  rw [← h, Category.assoc, h₁, Category.comp_id]

/-- The values of equivalent maps at a morphism are both coCartesian or both not. -/
private theorem isCocartesianEdge_valueMap_of_isIso {K : Type u} [SmallCategory K] {b : nerve K ⟶ S}
    [(overMappingSpace (Over.mk b) (Over.mk p)).Quasicategory]
    {F F' : (overMappingSpace (Over.mk b) (Over.mk p)) _⦋0⦌} {e : Edge F F'}
    (he : IsIso (homMk e)) {x y : K} {f : x ⟶ y}
    (h : IsCocartesianEdge p (SSet.yonedaEquiv.symm (valueMap F' f).edge)) :
    IsCocartesianEdge p (SSet.yonedaEquiv.symm (valueMap F f).edge) := by
  have h₁ := isIso_homMk_map (overEvaluation b p (nerveVertex x)) he
  have h₂ := isIso_homMk_map (overEvaluation b p (nerveVertex y)) he
  obtain ⟨d, ⟨τ⟩⟩ := exists_compStruct (e.map (overEvaluation b p (nerveVertex x))) (valueMap F' f)
  exact isCocartesianEdge_of_comp_isIso
    ((Nerve.homMk_valueMap_naturality e f).trans (homMk_comp_homMk τ)) h₂
    ((isCocartesianEdge_iff_of_comp (homMk_comp_homMk τ)
      (isCocartesianEdge_of_isIso_homMk p _)).1 h)

end Edges

/-! ### Extensions along the inclusion of the pattern -/

section Extension

variable {S : SSet.{u}} [S.Quasicategory] {p : X ⟶ S} {T : L → P} {ε : ∀ x, i.obj (T x) ⟶ x}
  {g : nerve L ⟶ S} {b : nerve P ⟶ S}
  [(overMappingSpace (Over.mk g) (Over.mk p)).Quasicategory]
  [(overMappingSpace (Over.mk b) (Over.mk p)).Quasicategory]
  {res : overMappingSpace (Over.mk g) (Over.mk p) ⟶ overMappingSpace (Over.mk b) (Over.mk p)}

private theorem exists_universalArrow (hb : nerveMap i ≫ g = b) (hp : IsCocartesianFibration p)
    (hε : ∀ x p (f : i.obj p ⟶ x), ∃! g : p ⟶ T x, i.map g ≫ ε x = f)
    (hres : res ≫ pullback.fst ((ihom _).map p) (functionSpaceDiagramPoint b) =
      pullback.fst ((ihom _).map p) (functionSpaceDiagramPoint g) ≫ (pre (nerveMap i)).app X)
    (F : (overMappingSpace (Over.mk b) (Over.mk p)) _⦋0⦌) :
    ∃ (s : (overMappingSpace (Over.mk g) (Over.mk p)) _⦋0⦌) (α : Edge F (res.app (op ⦋0⦌) s)),
      ∀ x, HasCocartesianComposite p
        (SSet.yonedaEquiv.symm α.edge ≫ overEvaluation _ p (nerveVertex (T x)))
        (nerveEdge (ε x) ≫ (overMappingSpaceVertexEquiv (Over.mk g) (Over.mk p) s).left) := by
  subst hb
  obtain ⟨s, α, h, -⟩ := Nerve.exists_universalArrow_of_isCocartesianFibration hp hε hres F
  exact ⟨s, α, h⟩

private theorem isUniversalArrowAt (hb : nerveMap i ≫ g = b) (hp : IsCocartesianFibration p)
    (hε : ∀ x p (f : i.obj p ⟶ x), ∃! g : p ⟶ T x, i.map g ≫ ε x = f)
    (hres : res ≫ pullback.fst ((ihom _).map p) (functionSpaceDiagramPoint b) =
      pullback.fst ((ihom _).map p) (functionSpaceDiagramPoint g) ≫ (pre (nerveMap i)).app X)
    {F : (overMappingSpace (Over.mk b) (Over.mk p)) _⦋0⦌}
    {s : (overMappingSpace (Over.mk g) (Over.mk p)) _⦋0⦌} {α : Edge F (res.app (op ⦋0⦌) s)}
    (hα : ∀ x, HasCocartesianComposite p
      (SSet.yonedaEquiv.symm α.edge ≫ overEvaluation _ p (nerveVertex (T x)))
      (nerveEdge (ε x) ≫ (overMappingSpaceVertexEquiv (Over.mk g) (Over.mk p) s).left))
    (z : (overMappingSpace (Over.mk g) (Over.mk p)) _⦋0⦌) : IsUniversalArrowAt res α z := by
  subst hb
  exact Nerve.isUniversalArrowAt_of_hasCocartesianComposite hp hε hres hα z

end Extension

/-! ### Free modules -/

section Main

variable {a : nerve C ⟶ nerve L} {v : (nerve L) _⦋0⦌}
  (res : overMappingSpace (Over.mk (𝟙 (nerve L))) (Over.mk q) ⟶
    overMappingSpace (Over.mk (nerveMap i)) (Over.mk q))
  (κ₁ : overMappingSpace (Over.mk (nerveMap i)) (Over.mk q) ⟶
    overMappingSpace (Over.mk a) (Over.mk q))
  (κ₂ : overMappingSpace (Over.mk (nerveMap i)) (Over.mk q) ⟶
    pullback q (SSet.const v : (Δ[0] : SSet.{u}) ⟶ nerve L))

variable (r) in
/-- A module `M` with an arrow `lam` from `M₀` to its underlying object, described by a map `F` on
`P` and an edge `arrow` from `F` to the restriction of `M`. The algebra of `F` is the algebra of `M`
and the object of `F` is `M₀`, and `arrow` is the identity on algebras and `lam` on objects. -/
structure ModuleSource (M : (overMappingSpace (Over.mk (𝟙 (nerve L))) (Over.mk q)) _⦋0⦌)
    {M₀ : (pullback q (SSet.const v : (Δ[0] : SSet.{u}) ⟶ nerve L)) _⦋0⦌}
    (lam : Edge M₀ ((res ≫ κ₂).app (op ⦋0⦌) M)) where
  /-- The map on `P`. -/
  F : (overMappingSpace (Over.mk (nerveMap i)) (Over.mk q)) _⦋0⦌
  /-- The map on `P` preserves inert morphisms. -/
  preservesInert : PreservesInert r i F
  /-- The edge to the restriction of `M`. -/
  arrow : Edge F (res.app (op ⦋0⦌) M)
  /-- The comparison of the algebras of `M` and `F`. -/
  β₁ : Edge ((res ≫ κ₁).app (op ⦋0⦌) M) (κ₁.app (op ⦋0⦌) F)
  /-- The comparison of `M₀` and the object of `F`. -/
  β₂ : Edge M₀ (κ₂.app (op ⦋0⦌) F)
  /-- The algebras of `M` and `F` are equivalent. -/
  isIso_β₁ : IsIso (homMk β₁)
  /-- The object of `F` is equivalent to `M₀`. -/
  isIso_β₂ : IsIso (homMk β₂)
  /-- The edge `arrow` is the identity on algebras. -/
  comp₁ : homMk β₁ ≫ homMk (arrow.map κ₁) = 𝟙 _
  /-- The edge `arrow` is `lam` on objects. -/
  comp₂ : homMk β₂ ≫ homMk (arrow.map κ₂) = homMk lam

variable {res κ₁ κ₂}
  (H : FreeModulePattern r i G) (hq : IsCocartesianFibration q)
  (hX : IsInfinityOperad (q ≫ nerveMap.{u, u} r))
  (ha : nerveMap (WithIsolatedPoint.incl C ⋙ G ⋙ i) = a)
  (hv : nerveVertex (i.obj (G.obj .isolated)) = v)
  (hres : res ≫ pullback.fst ((ihom _).map q) (functionSpaceDiagramPoint (nerveMap i)) =
    pullback.fst ((ihom _).map q) (functionSpaceDiagramPoint (𝟙 _)) ≫ (pre (nerveMap i)).app X)
  (hκ₁ : κ₁ ≫ pullback.fst ((ihom _).map q) (functionSpaceDiagramPoint a) =
    pullback.fst ((ihom _).map q) (functionSpaceDiagramPoint (nerveMap i)) ≫
      (pre (nerveMap (WithIsolatedPoint.incl C ⋙ G))).app X)
  (hκ₂ : κ₂ ≫ pullback.fst _ _ = overEvaluation (nerveMap i) q (nerveVertex (G.obj .isolated)))

omit [X.Quasicategory] in
private theorem isIso_homMk_of_edge_eq {x y x' y' : X _⦋0⦌} {e : Edge x y} {e' : Edge x' y'}
    (h : e.edge = e'.edge) (he : IsIso (homMk e)) : IsIso (homMk e') := by
  obtain rfl : x = x' := by rw [← e.src_eq, ← e'.src_eq, h]
  obtain rfl : y = y' := by rw [← e.tgt_eq, ← e'.tgt_eq, h]
  rwa [← Edge.ext h]

variable (κ₁) in
/-- The arrow `lam` exhibits `M` as the free module on `M₀`: for some description of the pair
`(M, lam)` by a map on `P`, the condition of a left Kan extension holds at the additional object. -/
@[expose] def FreeModulePattern.IsFree
    {M : (overMappingSpace (Over.mk (𝟙 (nerve L))) (Over.mk q)) _⦋0⦌}
    {M₀ : (pullback q (SSet.const v : (Δ[0] : SSet.{u}) ⟶ nerve L)) _⦋0⦌}
    (lam : Edge M₀ ((res ≫ κ₂).app (op ⦋0⦌) M)) : Prop :=
  ∃ S : ModuleSource r res κ₁ κ₂ M lam, H.IsCocartesianAt hres S.arrow (i.obj (G.obj .isolated))

omit [X.Quasicategory] in
/-- The value of an edge at an object of `C` is the value of its first component. -/
private theorem restrictedValue_edge
    {F : (overMappingSpace (Over.mk (nerveMap i)) (Over.mk q)) _⦋0⦌}
    {M : (overMappingSpace (Over.mk (𝟙 (nerve L))) (Over.mk q)) _⦋0⦌}
    (hκ₁ : κ₁ ≫ pullback.fst ((ihom _).map q) (functionSpaceDiagramPoint a) =
      pullback.fst ((ihom _).map q) (functionSpaceDiagramPoint (nerveMap i)) ≫
        (pre (nerveMap (WithIsolatedPoint.incl C ⋙ G))).app X)
    (α : Edge F (res.app (op ⦋0⦌) M)) (d : C) :
    ((α.map κ₁).map (overEvaluation a q (nerveVertex d))).edge =
      (restrictedValue hres α (G.obj (.of d))).edge := by
  apply SSet.yonedaEquiv.symm.injective
  rw [Nerve.yonedaEquiv_symm_restrictedValue, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp,
    Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc,
    Nerve.overEvaluation_restriction (i := WithIsolatedPoint.incl C ⋙ G) hκ₁ d]
  rfl

omit [X.Quasicategory] in
/-- The edge `arrow` is an equivalence on algebras. -/
private theorem ModuleSource.isIso_map
    {M : (overMappingSpace (Over.mk (𝟙 (nerve L))) (Over.mk q)) _⦋0⦌}
    {M₀ : (pullback q (SSet.const v : (Δ[0] : SSet.{u}) ⟶ nerve L)) _⦋0⦌}
    {lam : Edge M₀ ((res ≫ κ₂).app (op ⦋0⦌) M)} (S : ModuleSource r res κ₁ κ₂ M lam) :
    IsIso (homMk (S.arrow.map κ₁)) := by
  have h₁ := S.isIso_β₁
  have h₂ : IsIso (homMk S.β₁ ≫ homMk (S.arrow.map κ₁)) := by
    rw [S.comp₁]
    infer_instance
  exact IsIso.of_isIso_comp_left (homMk S.β₁) _

omit [X.Quasicategory] in
include hκ₁ in
/-- The values of the edge at the objects of `C` are equivalences. -/
theorem ModuleSource.isIso_restrictedValue
    {M : (overMappingSpace (Over.mk (𝟙 (nerve L))) (Over.mk q)) _⦋0⦌}
    {M₀ : (pullback q (SSet.const v : (Δ[0] : SSet.{u}) ⟶ nerve L)) _⦋0⦌}
    {lam : Edge M₀ ((res ≫ κ₂).app (op ⦋0⦌) M)} (S : ModuleSource r res κ₁ κ₂ M lam) (d : C) :
    IsIso (homMk (restrictedValue hres S.arrow (G.obj (.of d)))) :=
  isIso_homMk_of_edge_eq (restrictedValue_edge hres hκ₁ S.arrow d)
    (isIso_homMk_map (overEvaluation a q (nerveVertex d)) S.isIso_map)

omit [X.Quasicategory] in
/-- The condition at `x` in terms of maps of simplicial sets. -/
private theorem isCocartesianAt_iff
    {M : (overMappingSpace (Over.mk (𝟙 (nerve L))) (Over.mk q)) _⦋0⦌}
    {F : (overMappingSpace (Over.mk (nerveMap i)) (Over.mk q)) _⦋0⦌}
    {α : Edge F (res.app (op ⦋0⦌) M)} (x : L) : H.IsCocartesianAt hres α x ↔
      HasCocartesianComposite q
        (SSet.yonedaEquiv.symm α.edge ≫ overEvaluation _ q (nerveVertex (H.T x)))
        (nerveEdge (H.ε x) ≫ (overMappingSpaceVertexEquiv (Over.mk (𝟙 _)) (Over.mk q) M).left) := by
  rw [FreeModulePattern.IsCocartesianAt, Nerve.yonedaEquiv_symm_restrictedValue,
    Nerve.yonedaEquiv_symm_valueMap]

omit [X.Quasicategory] in
include hres in
private theorem preservesInert_restriction
    {M : (overMappingSpace (Over.mk (𝟙 (nerve L))) (Over.mk q)) _⦋0⦌}
    (hM : PreservesInert r (𝟭 L) M) : PreservesInert r i (res.app (op ⦋0⦌) M) := fun _ _ g hg ↦
  (congrArg (fun k ↦ IsCocartesianEdge q (SSet.yonedaEquiv.symm k))
    (Nerve.valueMap_restriction_edge hres M g)).mpr (hM (i.map g) hg)

variable
  [(overMappingSpace (Over.mk (𝟙 (nerve L))) (Over.mk q)).Quasicategory]
  [(overMappingSpace (Over.mk (nerveMap i)) (Over.mk q)).Quasicategory]
  [(overMappingSpace (Over.mk a) (Over.mk q)).Quasicategory]
  [(pullback q (SSet.const v : (Δ[0] : SSet.{u}) ⟶ nerve L)).Quasicategory]
  [(overMappingSpace (Over.mk a) (Over.mk q) ⊗
    pullback q (SSet.const v : (Δ[0] : SSet.{u}) ⟶ nerve L)).Quasicategory]

omit [(overMappingSpace (Over.mk (𝟙 (nerve L))) (Over.mk q)).Quasicategory]
  [(overMappingSpace (Over.mk (nerveMap i)) (Over.mk q)).Quasicategory] in
include H hq hX in
/-- A map with coCartesian values at the families of the pattern preserves inert morphisms if its
restriction to `C` does. -/
private theorem preservesInert_of_components
    {F : (overMappingSpace (Over.mk (nerveMap i)) (Over.mk q)) _⦋0⦌}
    (h₁ : ∀ x j, IsCocartesianEdge q (SSet.yonedaEquiv.symm (valueMap F (H.f x j)).edge))
    (hκ₁ : κ₁ ≫ pullback.fst ((ihom _).map q) (functionSpaceDiagramPoint a) =
      pullback.fst ((ihom _).map q) (functionSpaceDiagramPoint (nerveMap i)) ≫
        (pre (nerveMap (WithIsolatedPoint.incl C ⋙ G))).app X)
    {A : (overMappingSpace (Over.mk a) (Over.mk q)) _⦋0⦌} {e : Edge (κ₁.app (op ⦋0⦌) F) A}
    (he : IsIso (homMk e))
    (hA : ∀ ⦃c c' : C⦄ (h : c ⟶ c'),
      IsInertArrow r (i.map (G.map ((WithIsolatedPoint.incl C).map h))) →
        IsCocartesianEdge q (SSet.yonedaEquiv.symm (valueMap A h).edge)) :
    PreservesInert r i F := by
  have iq : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  refine H.preservesInert hq hX h₁ fun d d' h hh ↦ ?_
  match d, d', h with
  | .isolated, .isolated, h =>
    have : IsIso h := ⟨h, rfl, rfl⟩
    have := Nerve.isIso_homMk_valueMap F (G.map h)
    exact isCocartesianEdge_of_isIso_homMk q _
  | .of d, .of d', h =>
    have h₂ := isCocartesianEdge_valueMap_of_isIso he (hA h hh)
    exact (congrArg (fun k ↦ IsCocartesianEdge q (SSet.yonedaEquiv.symm k))
      (Nerve.valueMap_restriction_edge (i := WithIsolatedPoint.incl C ⋙ G) hκ₁ F h)).mp h₂

omit [(overMappingSpace (Over.mk (𝟙 (nerve L))) (Over.mk q)).Quasicategory]
  [(pullback q (SSet.const v : (Δ[0] : SSet.{u}) ⟶ nerve L)).Quasicategory] in
include H hq hX ha hv hres hκ₁ hκ₂ in
/-- Every module `M` with an arrow `lam` to its underlying object has such a description. -/
theorem nonempty_moduleSource {M : (overMappingSpace (Over.mk (𝟙 (nerve L))) (Over.mk q)) _⦋0⦌}
    (hM : PreservesInert r (𝟭 L) M)
    {M₀ : (pullback q (SSet.const v : (Δ[0] : SSet.{u}) ⟶ nerve L)) _⦋0⦌}
    (lam : Edge M₀ ((res ≫ κ₂).app (op ⦋0⦌) M)) : Nonempty (ModuleSource r res κ₁ κ₂ M lam) := by
  have hc := H.categoricalEquivalences_components hq hX ha hv hκ₁ hκ₂
  have hM' := preservesInert_restriction hres hM
  let M₁ : (overMappingSpace (Over.mk a) (Over.mk q)) _⦋0⦌ := (res ≫ κ₁).app (op ⦋0⦌) M
  obtain ⟨F, β, hβ, hF⟩ := H.exists_components hc (M₁, M₀)
  obtain ⟨β', hβ₁, hβ₂⟩ := exists_inverse hβ
  have ff := bijective_mapHomotopyCategory_of_hasSimplicialHomotopyInverse
    (H.hasSimplicialHomotopyInverse_components hc hF fun x j ↦ hM' _ (H.isInertArrow_f x j))
  let u : Edge _ ((lift κ₁ κ₂).app (op ⦋0⦌) (res.app (op ⦋0⦌) M)) := (Edge.id M₁).tensor lam
  obtain ⟨φ, hφ⟩ := ff.2 (homMk β' ≫ homMk u)
  obtain ⟨α, rfl⟩ := exists_edge_of_homotopyCategory_hom φ
  have hα : homMk β ≫ homMk (α.map (lift κ₁ κ₂)) = homMk u :=
    (congrArg (homMk β ≫ ·) hφ).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ homMk u) hβ₁).trans (Category.id_comp _)))
  obtain ⟨τ⟩ := nonempty_compStruct_iff.2 hα
  have hβ' : IsIso (homMk β') := ⟨_, hβ₂, hβ₁⟩
  refine ⟨{
    F := F
    preservesInert := preservesInert_of_components H hq hX hF hκ₁
      (isIso_homMk_map (fst _ _) hβ') fun c c' h hh ↦ ?_
    arrow := α
    β₁ := β.map (fst _ _)
    β₂ := β.map (snd _ _)
    isIso_β₁ := isIso_homMk_map (fst _ _) hβ
    isIso_β₂ := isIso_homMk_map (snd _ _) hβ
    comp₁ := (homMk_comp_homMk (τ.map (fst _ _))).trans
      ((congrArg homMk (Edge.ext rfl)).trans (homMk_id _))
    comp₂ := homMk_comp_homMk (τ.map (snd _ _)) }⟩
  exact (congrArg (fun k ↦ IsCocartesianEdge q (SSet.yonedaEquiv.symm k))
    (Nerve.valueMap_restriction_edge (i := WithIsolatedPoint.incl C ⋙ G) hκ₁ _ h)).mpr (hM' _ hh)

omit [(overMappingSpace (Over.mk (𝟙 (nerve L))) (Over.mk q)).Quasicategory]
  [(overMappingSpace (Over.mk (nerveMap i)) (Over.mk q)).Quasicategory] in
include hq hX in
/-- If the composite is coCartesian at the additional object, then it is so at all objects. -/
private theorem isCocartesianAt_of_isolated
    {M : (overMappingSpace (Over.mk (𝟙 (nerve L))) (Over.mk q)) _⦋0⦌}
    (hM : PreservesInert r (𝟭 L) M)
    {F : (overMappingSpace (Over.mk (nerveMap i)) (Over.mk q)) _⦋0⦌} (hF : PreservesInert r i F)
    {α : Edge F (res.app (op ⦋0⦌) M)}
    (hα : ∀ d : C, IsIso (homMk (restrictedValue hres α (G.obj (.of d)))))
    (h : H.IsCocartesianAt hres α (i.obj (G.obj .isolated))) (x : L) :
    H.IsCocartesianAt hres α x := by
  refine H.isCocartesianAt_of_components hres hq hX hF hM x fun y φ b hφ ↦ ?_
  obtain ⟨d, rfl⟩ := H.exists_eq_obj hφ
  match d with
  | .isolated => exact h
  | .of d =>
    obtain ⟨g, hg, -⟩ := H.existsUnique_ε (i.obj (G.obj (.of d))) (G.obj (.of d)) (𝟙 _)
    have := H.isIso_unit d g hg
    have : IsIso (H.ε (i.obj (G.obj (.of d)))) := by
      have : IsIso (i.map g ≫ H.ε _) := by
        rw [hg]
        infer_instance
      exact IsIso.of_isIso_comp_left (i.map g) _
    exact H.isCocartesianAt_of_isIso hres (asIso g).symm (hα d)

include H hq hX ha hv hκ₁ hκ₂ in
/-- If the condition of a left Kan extension holds at the additional object, then the pair of the
identity of the algebra of `M` and the arrow `lam` is universal. -/
private theorem ModuleSource.isUniversalArrowAt
    {M : (overMappingSpace (Over.mk (𝟙 (nerve L))) (Over.mk q)) _⦋0⦌}
    (hM : PreservesInert r (𝟭 L) M)
    {M₀ : (pullback q (SSet.const v : (Δ[0] : SSet.{u}) ⟶ nerve L)) _⦋0⦌}
    {lam : Edge M₀ ((res ≫ κ₂).app (op ⦋0⦌) M)} (S : ModuleSource r res κ₁ κ₂ M lam)
    (h : H.IsCocartesianAt hres S.arrow (i.obj (G.obj .isolated)))
    {N : (overMappingSpace (Over.mk (𝟙 (nerve L))) (Over.mk q)) _⦋0⦌}
    (hN : PreservesInert r (𝟭 L) N) :
    IsUniversalArrowAt (lift (res ≫ κ₁) (res ≫ κ₂)) (x := ((res ≫ κ₁).app (op ⦋0⦌) M, M₀))
      ((Edge.id _).tensor lam) N := by
  have h₁ : IsUniversalArrowAt res S.arrow N :=
    Module.isUniversalArrowAt (Category.comp_id _) hq H.existsUnique_ε hres
      (fun x ↦ (isCocartesianAt_iff H hres x).1 (isCocartesianAt_of_isolated H hq hX hres hM
        S.preservesInert (S.isIso_restrictedValue hres hκ₁) h x)) N
  have hc := H.categoricalEquivalences_components hq hX ha hv hκ₁ hκ₂
  have hN' := preservesInert_restriction hres hN
  have h₂ : IsUniversalArrowAt (lift κ₁ κ₂) (S.β₁.tensor S.β₂) (res.app (op ⦋0⦌) N) :=
    (Adjunction.isUniversalArrowAt_iff_of_isIso
      (Adjunction.isIso_homMk_tensor S.isIso_β₁ S.isIso_β₂)).2
      (H.hasSimplicialHomotopyInverse_components hc
        (fun x j ↦ S.preservesInert _ (H.isInertArrow_f x j))
        fun x j ↦ hN' _ (H.isInertArrow_f x j))
  obtain ⟨τ₁⟩ := nonempty_compStruct_iff.2 (S.comp₁.trans (homMk_id _).symm)
  obtain ⟨τ₂⟩ := nonempty_compStruct_iff.2 S.comp₂
  have hk : res ≫ lift κ₁ κ₂ = lift (res ≫ κ₁) (res ≫ κ₂) :=
    CartesianMonoidalCategory.comp_lift _ _ _
  exact (Adjunction.isUniversalArrowAt_iff_of_compStruct hk
    (t := (Edge.id ((res ≫ κ₁).app (op ⦋0⦌) M)).tensor lam)
    (t' := (Edge.id ((res ≫ κ₁).app (op ⦋0⦌) M)).tensor lam) rfl h₂
    (τ₁.tensor τ₂)).2 h₁

omit [(overMappingSpace (Over.mk (𝟙 (nerve L))) (Over.mk q)).Quasicategory]
  [(overMappingSpace (Over.mk (nerveMap i)) (Over.mk q)).Quasicategory] in
/-- If the composites are coCartesian, then the edge is an equivalence at the objects of `C`. -/
private theorem isIso_restrictedValue_of_isCocartesianAt
    {M : (overMappingSpace (Over.mk (𝟙 (nerve L))) (Over.mk q)) _⦋0⦌}
    {F : (overMappingSpace (Over.mk (nerveMap i)) (Over.mk q)) _⦋0⦌}
    {α : Edge F (res.app (op ⦋0⦌) M)} (h : ∀ x, H.IsCocartesianAt hres α x) (d : C) :
    IsIso (homMk (restrictedValue hres α (G.obj (.of d)))) := by
  have iq : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  obtain ⟨g, hg, -⟩ := H.existsUnique_ε (i.obj (G.obj (.of d))) (G.obj (.of d)) (𝟙 _)
  have := H.isIso_unit d g hg
  have hFg := Nerve.isIso_homMk_valueMap F g
  obtain ⟨k, ⟨τ⟩⟩ := exists_compStruct (restrictedValue hres α (H.T (i.obj (G.obj (.of d)))))
    (valueMap M (H.ε _))
  have hk := (hasCocartesianComposite_iff (homMk_comp_homMk τ)).1 (h (i.obj (G.obj (.of d))))
  have hc : homMk (valueMap F g) ≫ homMk k = homMk (restrictedValue hres α (G.obj (.of d))) := by
    rw [← homMk_comp_homMk τ, ← Category.assoc, Nerve.homMk_restrictedValue_naturality,
      Category.assoc, ← Nerve.homMk_valueMap_comp, hg, Nerve.homMk_valueMap_id, Category.comp_id]
  have hr := (isCocartesianEdge_iff_of_comp hc (isCocartesianEdge_of_isIso_homMk q _)).1 hk
  have he : (α.map (overEvaluation (nerveMap i) q (nerveVertex (G.obj (.of d))))).edge =
      (restrictedValue hres α (G.obj (.of d))).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [Nerve.yonedaEquiv_symm_restrictedValue, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
  rw [← he] at hr
  exact isIso_homMk_of_edge_eq he (isIso_homMk_overEvaluation_of_isCocartesianEdge α _ hr)

include hq hX ha hv hκ₁ hκ₂ in
/-- For every algebra `A₀` and every object `M₀` there is a module `M` with the algebra `A₀` and an
arrow `lam` from `M₀` to its underlying object such that the condition of a left Kan extension holds
at the additional object. -/
private theorem exists_moduleSource [Mono a] {A₀ : (overMappingSpace (Over.mk a) (Over.mk q)) _⦋0⦌}
    (hA : ∀ ⦃c c' : C⦄ (h : c ⟶ c'),
      IsInertArrow r (i.map (G.map ((WithIsolatedPoint.incl C).map h))) →
        IsCocartesianEdge q (SSet.yonedaEquiv.symm (valueMap A₀ h).edge))
    (M₀ : (pullback q (SSet.const v : (Δ[0] : SSet.{u}) ⟶ nerve L)) _⦋0⦌) :
    ∃ (M : (overMappingSpace (Over.mk (𝟙 (nerve L))) (Over.mk q)) _⦋0⦌)
      (lam : Edge M₀ ((res ≫ κ₂).app (op ⦋0⦌) M)) (S : ModuleSource r res κ₁ κ₂ M lam),
      PreservesInert r (𝟭 L) M ∧ (res ≫ κ₁).app (op ⦋0⦌) M = A₀ ∧
        H.IsCocartesianAt hres S.arrow (i.obj (G.obj .isolated)) := by
  have iq : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  have hc := H.categoricalEquivalences_components hq hX ha hv hκ₁ hκ₂
  obtain ⟨F, β, hβ, hF⟩ := H.exists_components hc (A₀, M₀)
  obtain ⟨β', hβ₁, hβ₂⟩ := exists_inverse hβ
  have hβ' : IsIso (homMk β') := ⟨_, hβ₂, hβ₁⟩
  have hF' : PreservesInert r i F := preservesInert_of_components H hq hX hF hκ₁
    (isIso_homMk_map (fst _ _) hβ') hA
  obtain ⟨M', α', hα⟩ := exists_universalArrow (Category.comp_id _) hq H.existsUnique_ε hres F
  replace hα x : H.IsCocartesianAt hres α' x := (isCocartesianAt_iff H hres x).2 (hα x)
  have hM' := H.preservesInert_of_isCocartesianAt hres hq hX hF' hα
  have hα₁ : IsIso (homMk (α'.map κ₁)) := isIso_homMk_of_overEvaluation _ fun v ↦ by
    obtain ⟨d, rfl⟩ : ∃ d, nerveVertex d = v := ⟨nerveEquiv v, nerveEquiv.symm_apply_apply v⟩
    exact isIso_homMk_of_edge_eq (restrictedValue_edge hres hκ₁ α' d).symm
      (isIso_restrictedValue_of_isCocartesianAt H hres hα d)
  have hβ₀ := isIso_homMk_map (fst _ _) hβ
  obtain ⟨γ, ⟨σ₁⟩⟩ := exists_compStruct (β.map (fst _ _)) (α'.map κ₁)
  have hγ : IsIso (homMk γ) := by
    rw [← homMk_comp_homMk σ₁]
    exact IsIso.comp_isIso' hβ₀ hα₁
  obtain ⟨γ', hγ₁, hγ₂⟩ := exists_inverse hγ
  have hγ' : IsIso (homMk γ') := ⟨_, hγ₂, hγ₁⟩
  -- the restriction to `C` is a categorical fibration
  have hR : HigherToposTheory.SimplicialMap.IsCategoricalFibration (res ≫ κ₁) := by
    have ha' : nerveMap (WithIsolatedPoint.incl C ⋙ G ⋙ i) ≫ 𝟙 (nerve L) = a := by
      rw [ha, Category.comp_id]
    obtain ⟨c, hc', hcf⟩ := exists_overMappingSpace_precomp (p := q) _ ha'
    have hcR : c = res ≫ κ₁ := by
      refine overMappingSpace_hom_ext (hc'.trans (Eq.symm ?_))
      refine (Category.assoc _ _ _).trans ((congrArg (res ≫ ·) hκ₁).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hres).trans ?_)
      refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
      exact (NatTrans.congr_app
        (pre_map (nerveMap (WithIsolatedPoint.incl C ⋙ G)) (nerveMap i)) X).symm
    rw [← hcR, HigherToposTheory.SimplicialMap.isCategoricalFibration_iff_categoricalFibrations]
    exact hcf (ha ▸ ‹Mono a›) hq.categoricalFibrations
  obtain ⟨M, k, hk, hkγ⟩ := ((isCategoricalFibration_iff_exists_edge _).1 hR).2 M' A₀ γ'
    ((HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff γ').2 hγ')
  replace hk := (HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff k).1 hk
  obtain ⟨k', hk₁, hk₂⟩ := exists_inverse hk
  have hM : PreservesInert r (𝟭 L) M := fun x y f hf ↦
    isCocartesianEdge_valueMap_of_isIso (e := k') ⟨_, hk₂, hk₁⟩ (hM' f hf)
  have hMA : (res ≫ κ₁).app (op ⦋0⦌) M = A₀ :=
    (k.map (res ≫ κ₁)).tgt_eq.symm.trans ((congrArg _ hkγ).trans γ'.tgt_eq)
  obtain ⟨α, ⟨σ⟩⟩ := exists_compStruct α' (k.map res)
  obtain ⟨lam, ⟨σ₂⟩⟩ := exists_compStruct (β.map (snd _ _)) (α.map κ₂)
  subst hMA
  have hα₂ : H.IsCocartesianAt hres α (i.obj (G.obj .isolated)) := by
    obtain ⟨e, ⟨τ⟩⟩ := exists_compStruct
      (restrictedValue hres α' (H.T (i.obj (G.obj .isolated)))) (valueMap M' (H.ε _))
    have he := (hasCocartesianComposite_iff (homMk_comp_homMk τ)).1 (hα (i.obj (G.obj .isolated)))
    have hkm := isIso_homMk_map (overEvaluation _ q (nerveVertex (i.obj (G.obj .isolated)))) hk
    obtain ⟨d, ⟨τ'⟩⟩ := exists_compStruct e
      (k.map (overEvaluation _ q (nerveVertex (i.obj (G.obj .isolated)))))
    refine (hasCocartesianComposite_iff (g := d) ?_).2 ((isCocartesianEdge_iff_of_comp
      (homMk_comp_homMk τ') he).1 (isCocartesianEdge_of_isIso_homMk q _))
    rw [← Nerve.homMk_restrictedValue_comp hres σ, Category.assoc,
      ← Nerve.homMk_valueMap_naturality k (H.ε _), ← Category.assoc, homMk_comp_homMk τ,
      homMk_comp_homMk τ']
  have hcomp : homMk (β.map (fst _ _)) ≫ homMk (α.map κ₁) = 𝟙 _ := by
    have h₁ : homMk ((k.map res).map κ₁) = homMk γ' := congrArg homMk (Edge.ext hkγ)
    have h₂ := homMk_comp_homMk (σ.map κ₁)
    exact (congrArg (homMk (β.map (fst _ _)) ≫ ·) (h₂.symm.trans (congrArg (_ ≫ ·) h₁))).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ homMk γ') (homMk_comp_homMk σ₁)).trans hγ₁))
  refine ⟨M, lam, {
    F := F
    preservesInert := hF'
    arrow := α
    β₁ := β.map (fst _ _)
    β₂ := β.map (snd _ _)
    isIso_β₁ := hβ₀
    isIso_β₂ := isIso_homMk_map (snd _ _) hβ
    comp₁ := hcomp
    comp₂ := homMk_comp_homMk σ₂ }, hM, rfl, hα₂⟩

include hq hX ha hv hκ₁ hκ₂ in
/-- Free modules exist and are universal. For every algebra `A₀` and every object `M₀` there are a
module `M` with the algebra `A₀` and an arrow `lam` from `M₀` to its underlying object that exhibits
`M` as the free module on `M₀`. If `lam` exhibits `M` as the free module on `M₀`, then the pair of
the identity of the algebra of `M` and `lam` is a universal arrow: the maps from `M` to a module `N`
are the pairs of a map of algebras and a map from `M₀` to the underlying object of `N`. -/
theorem FreeModulePattern.exists_isFree_and_isUniversalArrowAt [Mono a] :
    (∀ A₀ : (overMappingSpace (Over.mk a) (Over.mk q)) _⦋0⦌,
      (∀ ⦃c c' : C⦄ (h : c ⟶ c'),
        IsInertArrow r (i.map (G.map ((WithIsolatedPoint.incl C).map h))) →
          IsCocartesianEdge q (SSet.yonedaEquiv.symm (valueMap A₀ h).edge)) →
      ∀ M₀ : (pullback q (SSet.const v : (Δ[0] : SSet.{u}) ⟶ nerve L)) _⦋0⦌,
        ∃ (M : (overMappingSpace (Over.mk (𝟙 (nerve L))) (Over.mk q)) _⦋0⦌)
          (lam : Edge M₀ ((res ≫ κ₂).app (op ⦋0⦌) M)), PreservesInert r (𝟭 L) M ∧
            (res ≫ κ₁).app (op ⦋0⦌) M = A₀ ∧ H.IsFree κ₁ hres lam) ∧
    ∀ (M : (overMappingSpace (Over.mk (𝟙 (nerve L))) (Over.mk q)) _⦋0⦌)
      (M₀ : (pullback q (SSet.const v : (Δ[0] : SSet.{u}) ⟶ nerve L)) _⦋0⦌)
      (lam : Edge M₀ ((res ≫ κ₂).app (op ⦋0⦌) M)), PreservesInert r (𝟭 L) M →
        H.IsFree κ₁ hres lam →
          ∀ N : (overMappingSpace (Over.mk (𝟙 (nerve L))) (Over.mk q)) _⦋0⦌,
            PreservesInert r (𝟭 L) N → IsUniversalArrowAt (lift (res ≫ κ₁) (res ≫ κ₂))
              (x := ((res ≫ κ₁).app (op ⦋0⦌) M, M₀)) ((Edge.id _).tensor lam) N := by
  refine ⟨fun A₀ hA M₀ ↦ ?_, fun M M₀ lam hM ⟨S, hS⟩ N hN ↦
    S.isUniversalArrowAt H hq hX ha hv hres hκ₁ hκ₂ hM hS hN⟩
  obtain ⟨M, lam, S, hM, hMA, hS⟩ := exists_moduleSource H hq hX ha hv hres hκ₁ hκ₂ hA M₀
  exact ⟨M, lam, hM, hMA, S, hS⟩

end Main

end HigherAlgebra.Module
