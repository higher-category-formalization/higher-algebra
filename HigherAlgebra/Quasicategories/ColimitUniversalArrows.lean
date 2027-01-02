module

public import HigherAlgebra.Limits.ColimitsOfShape
public import HigherAlgebra.Quasicategories.AdjointableSquares
public import HigherToposTheory.Chapter5.ConstantDiagramUndercategories
import HigherAlgebra.CategoryTheory.UniversalArrows
import HigherAlgebra.Quasicategories.AdjointableSquareInvariance
-- The private theorem `uncurry_constantDiagramMap` is used.
import all HigherToposTheory.Chapter5.ConstantDiagramUndercategories
import HigherToposTheory.Chapter5.FixedSourceColimits
import HigherToposTheory.Chapter5.PresentableAdjointFunctor
import HigherToposTheory.Chapter6.ZeroToposDisjointCoproducts
-- The private transformation `colimitConeNatTransEdge` and its properties are used.
import all HigherToposTheory.Chapter7.FilteredDiagonalBaseChange
import LeanFormalizations.Quasicategories.PointUndercategoryEquivalence

/-!
# Colimit diagrams as universal arrows

Let `C` be an ∞-category and `K` a simplicial set. The constant diagram functor `C ⟶ Fun(K, C)` has
a left adjoint if and only if all diagrams `K ⟶ C` have colimits
(`exists_leftAdjoint_constantDiagramMap_iff`).

Now let `K ⟶ W` be a map to a simplicial set that is categorically equivalent to a point. Then the
constant diagram functor can be replaced by the restriction functor `Fun(W, C) ⟶ Fun(K, C)`. We show
that for a functor `f : C ⟶ D` the square of restriction functors is left adjointable if and only if
`C` and `D` have all `K`-indexed colimits and `f` preserves them
(`leftAdjointable_restriction_iff`). For this we identify the colimit diagrams with the universal
arrows from a diagram to the restriction functor.
-/

public section

open CategoryTheory HigherToposTheory Limits Opposite SSet
open HigherAlgebra.Limits (HasColimitsOfShape PreservesColimitsOfShape)
open LeanFormalizations.Quasicategories (simplicialJoin simplicialJoinInl simplicialJoinInr
  fixedSourceArrowsTarget IsInitial)
open SSet (mapHomotopyCategory)
open SSet.HomotopyCategory (mk homMk)
open MonoidalCategory MonoidalClosed
open HigherToposTheory.FunctorAccessibility (constantDiagramMap
  constantDiagramUndercategory fatUndercategoryIsoConstantDiagramSlice)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.Quasicategories

variable {K C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]

section Adjoint

open LeanFormalizations.Quasicategories

private theorem exists_isInitial_iff_exists_colimit (p : K ⟶ C) :
    HasInitialObject (fatUndercategory p) ↔ ∃ q : simplicialRightCone K ⟶ C,
      simplicialRightConeDiagram.app K ≫ q = p ∧ IsColimitDiagram q := by
  have := quasicategory_fatUndercategory p
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨c, h, h₀, -⟩ := exists_isColimitDiagram_of_isInitial_fatUndercategory p
      (SSet.yonedaEquiv.symm v) (by rwa [Equiv.apply_symm_apply])
    exact ⟨c, h₀, h⟩
  · rintro ⟨q, rfl, hq⟩
    obtain ⟨v, hv⟩ := (exists_isHInitial_simplicialUndercategory_iff _).1
      ⟨_, (isInfinityColimit_iff_isHInitial_simplicialUndercategory _ _).1 hq⟩
    exact ⟨v, (@SimplicialMap.isHInitial_iff_isInitial _ this v).1 hv⟩

/-- The constant diagram functor `C ⟶ Fun(K, C)` has a left adjoint if and only if all diagrams
`K ⟶ C` have colimits. -/
theorem exists_leftAdjoint_constantDiagramMap_iff :
    (∃ L, IsQuasicategoryLeftAdjoint L (constantDiagramMap K C)) ↔
      HasColimitsOfShape K C := by
  rw [PresentableAdjointFunctor.exists_leftAdjoint_iff_pointUndercategory_initial]
  refine (SSet.functionSpaceVertexEquiv K C).forall_congr_right.symm.trans
    (forall_congr' fun p ↦ ?_)
  refine Iff.trans ?_ (exists_isInitial_iff_exists_colimit p)
  let y := SSet.functionSpaceVertexEquiv K C p
  let π := simplicialUndercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ _)
  have hπ : IsLeftFibration π := isLeftFibration_simplicialUndercategoryProjection _
  have hπ' := leftFibrations_fixedSourceArrowsTarget y
  have hpb : IsLeftFibration (pullback.snd π (constantDiagramMap K C)) :=
    (isLeftFibration_iff_leftFibrations _).2 (leftFibrations.of_isPullback
      (IsPullback.of_hasPullback _ _) ((isLeftFibration_iff_leftFibrations _).1 hπ))
  let m : pullback π (constantDiagramMap K C) ⟶ constantDiagramUndercategory p :=
    pullback.map _ _ _ _ (undercategoryToFixedSource rfl) (𝟙 _) (𝟙 _)
      ((Category.comp_id _).trans (undercategoryToFixedSource_projection rfl).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  have he : categoricalEquivalences
      (undercategoryToFixedSource (rfl : (SSet.const y : (Δ[0] : SSet.{u}) ⟶ _) = _)) :=
    categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
      (categoricalEquivalences_pointUndercategoryToFixedSourceArrows y)
  have hm : categoricalEquivalences m :=
    categoricalEquivalences_of_pullbackMap (IsPullback.of_hasPullback _ _).flip
      (IsPullback.of_hasPullback _ _).flip (quasicategoryIsofibrations_of_isLeftFibration hπ)
      (quasicategoryIsofibrations_of_isLeftFibration ((isLeftFibration_iff_leftFibrations _).2 hπ'))
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (undercategoryToFixedSource_projection rfl).symm)
      (MorphismProperty.id_mem _ _) (MorphismProperty.id_mem _ _) he
      (pullback.lift_snd _ _ _) (pullback.lift_fst _ _ _)
  have h₁ : (pullback π (constantDiagramMap K C)).Quasicategory := by
    have : InnerFibration (pullback.snd π (constantDiagramMap K C)) :=
      ⟨leftFibrations_le_innerFibrations _ ((isLeftFibration_iff_leftFibrations _).1 hpb)⟩
    exact quasicategory_of_innerFibration (pullback.snd π (constantDiagramMap K C))
  have h₂ := quasicategory_fatUndercategory p
  have hi := categoricalEquivalences.of_isIso (fatUndercategoryIsoConstantDiagramSlice p).inv
  exact ZeroToposDisjointCoproducts.hasInitialObject_iff_of_categoricalEquivalences
    (categoricalEquivalences.comp_mem _ _ hm hi)

end Adjoint

section Universal

open LeanFormalizations.Quasicategories
open CartesianMonoidalCategory (lift fst snd)
open FilteredDiagonalBaseChange (colimitConeNatTransEdge)

private noncomputable def coneHomotopyMap (p : K ⟶ C) :
    simplicialUndercategory p ⊗ Δ[1] ⟶ (ihom K).obj C :=
  curry ((α_ K (simplicialUndercategory p) Δ[1]).inv ≫
    fatJoinCylinderComparison K (simplicialUndercategory p) ≫
      (simplicialUndercategoryHomEquiv p _ (𝟙 _)).val)

private noncomputable def coneHomotopy (p : K ⟶ C) :
    SSet.Homotopy (SSet.const (SSet.functionSpaceVertexEquiv K C p))
      (simplicialUndercategoryProjection p ≫ constantDiagramMap K C) where
  h := coneHomotopyMap p
  h₀ := by
    have h : K ◁ SSet.ι₀ ≫ (α_ K (simplicialUndercategory p) Δ[1]).inv = SSet.ι₀ := by
      ext <;> simp [SSet.ι₀]
    apply uncurry_injective
    rw [coneHomotopyMap, uncurry_natural_left, uncurry_curry, ← Category.assoc, h,
      ← Category.assoc, ι₀_fatJoinCylinderComparison, Category.assoc,
      (simplicialUndercategoryHomEquiv p _ (𝟙 _)).property]
    exact (const_functionSpaceVertexEquiv_uncurry p _).symm
  h₁ := by
    have h : K ◁ SSet.ι₁ ≫ (α_ K (simplicialUndercategory p) Δ[1]).inv = SSet.ι₁ := by
      ext <;> simp [SSet.ι₁]
    apply uncurry_injective
    rw [coneHomotopyMap, uncurry_natural_left, uncurry_curry, ← Category.assoc, h,
      ← Category.assoc, ι₁_fatJoinCylinderComparison, Category.assoc,
      ← simplicialUndercategoryProjection_homEquiv, Category.id_comp]
    exact (FunctorAccessibility.uncurry_constantDiagramMap _).symm
  rel := ((SSet.Subcomplex.isInitialBot (X := simplicialUndercategory p)).isInitialObj
    (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _

omit [C.Quasicategory] in
private theorem homEdge_coneHomotopy {p : K ⟶ C}
    (q : HigherToposTheory.simplicialJoin K Δ[0] ⟶ C)
    (hq : HigherToposTheory.simplicialJoinInl K Δ[0] ≫ q = p) :
    (SliceClassification.homEdge (coneHomotopy p)
      ((simplicialUndercategoryVertexEquiv p).symm ⟨q, hq⟩)).edge =
        (colimitConeNatTransEdge q).edge := by
  apply SSet.yonedaEquiv.symm.injective
  rw [SliceClassification.homEdge_yoneda]
  refine Eq.trans ?_ (Equiv.symm_apply_apply _ _).symm
  let v : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory p :=
    (simplicialUndercategoryHomEquiv _ _).symm ⟨q, hq⟩
  have hv : HigherToposTheory.simplicialJoinBifunctor.map (𝟙 K ×ₘ v) ≫
      (simplicialUndercategoryHomEquiv _ _ (𝟙 _)).val = q := by
    rw [← simplicialUndercategoryHomEquiv_naturality, Category.comp_id, Equiv.apply_symm_apply]
  have hc : (SSet.const ((simplicialUndercategoryVertexEquiv p).symm ⟨q, hq⟩) : Δ[1] ⟶ _) =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ v := by
    rw [simplicialUndercategoryVertexEquiv_symm_apply, ← SSet.comp_const
      (SSet.stdSimplex.isTerminalObj₀.from _), ← SSet.yonedaEquiv_symm_zero,
      Equiv.symm_apply_apply]
  have h : K ◁ lift (SSet.stdSimplex.isTerminalObj₀.from _ ≫ v) (𝟙 Δ[1]) ≫ (α_ K _ Δ[1]).inv =
        lift (lift (fst K Δ[1]) (SSet.stdSimplex.isTerminalObj₀.from _)) (snd K Δ[1]) ≫
          ((𝟙 K ⊗ₘ v) ▷ Δ[1]) := by
    have ht : snd K Δ[1] ≫ SSet.stdSimplex.isTerminalObj₀.from _ =
      SSet.stdSimplex.isTerminalObj₀.from _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    ext <;> simp [reassoc_of% ht]
  change _ ≫ coneHomotopyMap _ = curry (coneEdgeShape K ≫ q)
  apply uncurry_injective
  rw [coneHomotopyMap, uncurry_natural_left, uncurry_curry, uncurry_curry, hc, ← Category.assoc, h,
    Category.assoc, ← Category.assoc ((𝟙 K ⊗ₘ v) ▷ Δ[1]), fatJoinCylinderComparison_naturality,
    Category.assoc, hv, coneEdgeShape, Category.assoc]

/-- The transformation from a diagram to the constant diagram at the cone point of a cone, as a
morphism in the homotopy category. -/
private noncomputable def coneArrow (q : simplicialRightCone K ⟶ C) :
    mk (SSet.functionSpaceVertexEquiv K C (simplicialRightConeDiagram.app K ≫ q)) ⟶
      (mapHomotopyCategory (constantDiagramMap K C)).obj (mk (colimitConeApex q)) :=
  homMk (colimitConeNatTransEdge q)

private theorem bijective_coneArrow_comp {q : simplicialRightCone K ⟶ C} (hq : IsColimitDiagram q)
    (y : C _⦋0⦌) : Function.Bijective fun φ : mk (colimitConeApex q) ⟶ mk y ↦
      coneArrow q ≫ (mapHomotopyCategory (constantDiagramMap K C)).map φ := by
  refine (congrArg Function.Bijective (funext fun φ ↦ ?_)).mp
    (FilteredDiagonalBaseChange.bijective_colimitConeNatTransEdge_comp q hq y)
  exact congrArg (homMk _ ≫ ·) (Category.id_comp _)

omit [C.Quasicategory] in
private theorem bijective_congr {X : SSet.{u}} [X.Quasicategory] (F : C ⟶ X) {x x' : X _⦋0⦌}
    {c c' : C _⦋0⦌} (e : Edge x (F.app _ c)) (e' : Edge x' (F.app _ c')) (hx : x = x') (hc : c = c')
    (h : e.edge = e'.edge) (y : C _⦋0⦌)
    (H : Function.Bijective fun φ : mk c ⟶ mk y ↦ homMk e ≫ (mapHomotopyCategory F).map φ) :
    Function.Bijective fun φ : mk c' ⟶ mk y ↦ homMk e' ≫ (mapHomotopyCategory F).map φ := by
  subst hx hc
  obtain rfl := Edge.ext h
  exact H

private theorem isIso_of_bijective {𝒜 ℬ : Type*} [Category* 𝒜] [Category* ℬ] {F : 𝒜 ⥤ ℬ} {x : ℬ}
    {a b : 𝒜} {u : x ⟶ F.obj a} {v : x ⟶ F.obj b} {g : a ⟶ b} (h : v = u ≫ F.map g)
    (hu : ∀ c, Function.Bijective fun φ : a ⟶ c ↦ u ≫ F.map φ)
    (hv : ∀ c, Function.Bijective fun φ : b ⟶ c ↦ v ≫ F.map φ) : IsIso g := by
  obtain ⟨g', hg'⟩ := (hv a).2 u
  dsimp only at hg'
  refine ⟨g', (hu a).1 ?_, (hv b).1 ?_⟩
  · dsimp only
    rw [F.map_comp, ← Category.assoc, ← h, hg', F.map_id, Category.comp_id]
  · dsimp only
    rw [F.map_comp, ← Category.assoc, hg', ← h, F.map_id, Category.comp_id]

/-- If all diagrams `K ⟶ C` have colimits, then a cone is a colimit diagram as soon as its
transformation is universal in the homotopy category. -/
private theorem isColimitDiagram_of_bijective
    (hC : HasColimitsOfShape K C)
    (q : simplicialRightCone K ⟶ C) (hq : ∀ y, Function.Bijective
      fun φ : mk (colimitConeApex q) ⟶ mk y ↦
        coneArrow q ≫ (mapHomotopyCategory (constantDiagramMap K C)).map φ) :
    IsColimitDiagram q := by
  obtain ⟨q', hb, hq'⟩ := hC (simplicialRightConeDiagram.app K ≫ q)
  let p := simplicialRightConeDiagram.app K ≫ q
  let U := simplicialUndercategory p
  have hU : U.Quasicategory := quasicategory_simplicialUndercategory p
  let π : U ⟶ C := simplicialUndercategoryProjection p
  let v : U _⦋0⦌ := (simplicialUndercategoryVertexEquiv p).symm ⟨q, rfl⟩
  let v' : U _⦋0⦌ := (simplicialUndercategoryVertexEquiv p).symm ⟨q', hb⟩
  have hv' : SimplicialMap.IsHInitial v' := by
    refine (isInfinityColimit_iff_isHInitial_simplicialUndercategory p v').1
      ((isInfinityColimit_iff_isColimitDiagram p v').2 ?_)
    rwa [Equiv.apply_symm_apply]
  obtain ⟨hi'⟩ := hv'.isInitial_homotopyCategory
  obtain ⟨e, -⟩ := exists_edge_of_homotopyCategory_hom (hi'.to (mk v))
  have hN := SliceClassification.homEdge_naturality (coneHomotopy p) e
  have hc : homMk (e.map (SSet.const (SSet.functionSpaceVertexEquiv K C p))) = 𝟙 _ :=
    (congrArg homMk (Edge.ext rfl)).trans (SSet.HomotopyCategory.homMk_id _)
  have key (r : simplicialRightCone K ⟶ C) (hr : simplicialRightConeDiagram.app K ≫ r = p)
      (h : ∀ y, Function.Bijective fun φ : mk (colimitConeApex r) ⟶ mk y ↦
        coneArrow r ≫ (mapHomotopyCategory (constantDiagramMap K C)).map φ)
      (y : C.HomotopyCategory) :
      Function.Bijective fun φ : mk (π.app _ ((simplicialUndercategoryVertexEquiv p).symm ⟨r, hr⟩))
        ⟶ y ↦ homMk (SliceClassification.homEdge (coneHomotopy p) _) ≫
          (mapHomotopyCategory (constantDiagramMap K C)).map φ := by
    induction y using SSet.HomotopyCategory.rec with
    | mk y =>
      refine bijective_congr (constantDiagramMap K C) (colimitConeNatTransEdge r) _
        (congrArg _ hr) ?_ (homEdge_coneHomotopy r hr).symm y (h y)
      rw [simplicialUndercategoryVertexEquiv_symm_apply]
      refine Eq.trans (congrArg SSet.yonedaEquiv ?_) (SSet.yonedaEquiv_comp _ π)
      rw [simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]
  have hi : IsIso (homMk (e.map π)) :=
    isIso_of_bijective (F := mapHomotopyCategory (constantDiagramMap K C))
      (((congrArg (· ≫ _) hc).trans (Category.id_comp _)).symm.trans hN)
      (key q' hb (bijective_coneArrow_comp hq')) (key q rfl hq)
  have he := isIso_homMk_of_isLeftFibration π (isLeftFibration_simplicialUndercategoryProjection p)
    e hi
  have hv := (SimplicialMap.isHInitial_iff_of_homotopyCategoryIso (asIso (homMk e))).1 hv'
  exact (isInfinityColimit_iff_isHInitial_simplicialUndercategory p v).2 hv

end Universal

section Restriction

open LeanFormalizations.Quasicategories
open FilteredDiagonalBaseChange (colimitConeNatTransEdge)

private theorem isUniversal_comp_iff {𝒜 𝒜' ℬ : Type*} [Category* 𝒜] [Category* 𝒜'] [Category* ℬ]
    (E : 𝒜 ⥤ 𝒜') [E.IsEquivalence] (R : 𝒜' ⥤ ℬ) {x : ℬ} {a : 𝒜} (u : x ⟶ R.obj (E.obj a)) :
    (∀ b, Function.Bijective fun φ : a ⟶ b ↦ u ≫ R.map (E.map φ)) ↔
      Nonempty (StructuredArrow.mk u).IsUniversal := by
  rw [nonempty_isUniversal_mk_iff_bijective]
  have key (b : 𝒜) : (Function.Bijective fun φ : a ⟶ b ↦ u ≫ R.map (E.map φ)) ↔
      Function.Bijective fun φ : E.obj a ⟶ E.obj b ↦ u ≫ R.map φ :=
    Function.Bijective.of_comp_iff (fun φ : E.obj a ⟶ E.obj b ↦ u ≫ R.map φ)
      (Functor.FullyFaithful.ofFullyFaithful E).homEquiv.bijective
  refine ⟨fun h Z ↦ ?_, fun h b ↦ (key b).2 (h _)⟩
  let e := E.objObjPreimageIso Z
  obtain ⟨h₁, h₂⟩ := (key _).1 (h (E.objPreimage Z))
  refine ⟨fun f g hfg ↦ (cancel_mono e.inv).1 (h₁ ?_), fun v ↦ ?_⟩
  · dsimp only at hfg ⊢
    rw [R.map_comp, R.map_comp, ← Category.assoc, hfg, Category.assoc]
  · obtain ⟨g, hg⟩ := h₂ (v ≫ R.map e.inv)
    refine ⟨g ≫ e.hom, ?_⟩
    dsimp only at hg ⊢
    rw [R.map_comp, ← Category.assoc, hg, Category.assoc, ← R.map_comp, e.inv_hom_id, R.map_id,
      Category.comp_id]

variable {W : SSet.{u}} (i : K ⟶ W)

omit [C.Quasicategory] in
private theorem constantDiagramMap_restriction :
    constantDiagramMap W C ≫ (pre i).app C = constantDiagramMap K C :=
  FilteredDiagonalBaseChange.diagonalFunctor_comp_pre i C

private theorem categoricalEquivalences_constantDiagramMap
    (hW : categoricalEquivalences (SSet.stdSimplex.isTerminalObj₀.from W)) :
    categoricalEquivalences (constantDiagramMap W C) := by
  refine (congrArg (fun f ↦ categoricalEquivalences f)
    (FilteredDiagonalBaseChange.diagonalFunctor_eq_pre_terminal W C)).mpr ?_
  exact MorphismProperty.comp_mem _ _ _ (categoricalEquivalences.of_isIso _)
    ((categoricalEquivalences_iff_pre _).1 hW C)

/-- The transformation of a cone as an arrow to the restriction of a constant diagram on `W`. -/
private noncomputable def restrictedConeEdge (q : simplicialRightCone K ⟶ C) :
    Edge (SSet.functionSpaceVertexEquiv K C (simplicialRightConeDiagram.app K ≫ q))
      (((pre i).app C).app _ ((constantDiagramMap W C).app _ (colimitConeApex q))) where
  edge := (colimitConeNatTransEdge q).edge
  src_eq := (colimitConeNatTransEdge q).src_eq
  tgt_eq := (colimitConeNatTransEdge q).tgt_eq.trans (ConcreteCategory.congr_hom
    (NatTrans.congr_app (constantDiagramMap_restriction (C := C) i).symm _) _)

private theorem map_comp_map {X Y Z : SSet.{u}} [X.Quasicategory] (k : X ⟶ Y) (l : Y ⟶ Z)
    {x y : X.HomotopyCategory} (φ : x ⟶ y) : (mapHomotopyCategory (k ≫ l)).map φ =
      (mapHomotopyCategory l).map ((mapHomotopyCategory k).map φ) := by
  induction x using SSet.HomotopyCategory.rec with
  | mk x =>
    induction y using SSet.HomotopyCategory.rec with
    | mk y =>
      obtain ⟨φ, rfl⟩ := exists_edge_of_homotopyCategory_hom φ
      rfl

private theorem bijective_restrict {E X : SSet.{u}} [E.Quasicategory] [X.Quasicategory]
    {c : C ⟶ E} {r : E ⟶ X} {d : C ⟶ X} (h : c ≫ r = d) {p : X _⦋0⦌} {x : C _⦋0⦌}
    (e : Edge p (d.app _ x)) (e' : Edge p (r.app _ (c.app _ x))) (he : e.edge = e'.edge)
    (y : C _⦋0⦌) :
    (Function.Bijective fun φ : mk x ⟶ mk y ↦
        homMk e' ≫ (mapHomotopyCategory r).map ((mapHomotopyCategory c).map φ)) ↔
      Function.Bijective fun φ : mk x ⟶ mk y ↦ homMk e ≫ (mapHomotopyCategory d).map φ := by
  subst h
  obtain rfl := Edge.ext he
  refine iff_of_eq (congrArg Function.Bijective (funext fun φ ↦ congrArg (homMk _ ≫ ·) ?_))
  obtain ⟨φ, rfl⟩ := exists_edge_of_homotopyCategory_hom φ
  rfl

/-- The morphism of the homotopy category given by `restrictedConeEdge`. -/
private noncomputable def restrictedConeArrow (q : simplicialRightCone K ⟶ C) :
    mk (SSet.functionSpaceVertexEquiv K C (simplicialRightConeDiagram.app K ≫ q)) ⟶
      (mapHomotopyCategory ((pre i).app C)).obj
        (mk ((constantDiagramMap W C).app _ (colimitConeApex q))) :=
  homMk (restrictedConeEdge i q)

private theorem isUniversal_restrictedConeArrow_iff
    (hW : categoricalEquivalences (SSet.stdSimplex.isTerminalObj₀.from W))
    (hC : HasColimitsOfShape K C)
    (q : simplicialRightCone K ⟶ C) :
    Nonempty (StructuredArrow.mk (restrictedConeArrow i q)).IsUniversal ↔ IsColimitDiagram q := by
  have := functorSimplicialSet_quasicategory W C
  have := isEquivalence_hoFunctor_map_of_categoricalEquivalences
    (categoricalEquivalences_constantDiagramMap (C := C) hW)
  refine (isUniversal_comp_iff (mapHomotopyCategory (constantDiagramMap W C))
    (mapHomotopyCategory ((pre i).app C)) (a := mk (colimitConeApex q))
      (restrictedConeArrow i q)).symm.trans ?_
  have key (y : C _⦋0⦌) := bijective_restrict (constantDiagramMap_restriction i)
    (colimitConeNatTransEdge q) (restrictedConeEdge i q) rfl y
  constructor
  · exact fun h ↦ isColimitDiagram_of_bijective hC q fun y ↦ (key y).1 (h (mk y))
  · intro h y
    induction y using SSet.HomotopyCategory.rec with
    | mk y => exact (key y).2 (bijective_coneArrow_comp h y)

private theorem exists_leftAdjoint_restriction_iff
    (hW : categoricalEquivalences (SSet.stdSimplex.isTerminalObj₀.from W)) :
    (∃ L, IsQuasicategoryLeftAdjoint L ((pre i).app C)) ↔
      HasColimitsOfShape K C := by
  have := functorSimplicialSet_quasicategory W C
  have := functorSimplicialSet_quasicategory K C
  rw [← exists_leftAdjoint_constantDiagramMap_iff]
  have hc := categoricalEquivalences_constantDiagramMap (C := C) hW
  have h := constantDiagramMap_restriction (C := C) i
  constructor
  · rintro ⟨L, hL⟩
    obtain ⟨g, h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse _).1 hc
    rw [← areHomotopic_iff_functionSpaceIsoClass_eq] at h₁ h₂
    exact h ▸ ⟨_, isQuasicategoryLeftAdjoint_comp _ _ _ _ hL
      (isQuasicategoryLeftAdjoint_of_areHomotopic_id h₂ h₁)⟩
  · exact fun hL ↦ (leftAdjointable_iff.1 (leftAdjointable_of_categoricalEquivalences
      (eqToIso (congrArg functorHomotopyObj ((Category.comp_id _).trans h.symm))) hc
        (MorphismProperty.id_mem _ _) hL)).2.1

private theorem square_aux {ℬ : Type*} [Category* ℬ] {x₀ x₁ x₂ x₃ x₄ : ℬ} {a : x₀ ⟶ x₁}
    {b : x₁ ⟶ x₂} {c : x₂ ⟶ x₃} {a' : x₁ ⟶ x₄} {b' : x₄ ⟶ x₃} {d : x₀ ⟶ x₄}
    (h : a' ≫ b' = b ≫ c) (h' : a ≫ a' = d) : (a ≫ b) ≫ c = 𝟙 _ ≫ d ≫ b' := by
  rw [Category.assoc, ← h, ← h', Category.id_comp, Category.assoc]

private theorem isUniversal_square_of_isUniversal {A B A' B' : SSet.{u}} [A.Quasicategory]
    [B.Quasicategory] [A'.Quasicategory] [B'.Quasicategory] {r : A ⟶ B} {r' : A' ⟶ B'}
    {F : A ⟶ A'} {G : B ⟶ B'} (w : r ≫ G = F ≫ r') {p : B _⦋0⦌} {a a' : A _⦋0⦌}
    (v : mk p ⟶ (mapHomotopyCategory r).obj (mk a))
    (v' : mk p ⟶ (mapHomotopyCategory r).obj (mk a'))
    (hv : Nonempty (StructuredArrow.mk v).IsUniversal)
    (hv' : Nonempty (StructuredArrow.mk v').IsUniversal)
    (h : Nonempty (StructuredArrow.mk (T := mapHomotopyCategory r') (Y := mk (F.app _ a))
      ((mapHomotopyCategory G).map v ≫
        natTransComponent (eqToIso (congrArg functorHomotopyObj w)).hom a)).IsUniversal) :
    Nonempty (StructuredArrow.mk (T := mapHomotopyCategory r') (Y := mk (F.app _ a'))
      ((mapHomotopyCategory G).map v' ≫
        natTransComponent (eqToIso (congrArg functorHomotopyObj w)).hom a')).IsUniversal := by
  obtain ⟨h₁⟩ := hv
  obtain ⟨h₂⟩ := hv'
  let e : mk a ≅ mk a' := (StructuredArrow.proj _ _).mapIso (h₁.uniqueUpToIso h₂)
  have he : v ≫ (mapHomotopyCategory r).map e.hom = v' :=
    StructuredArrow.w (h₁.uniqueUpToIso h₂).hom
  have hn := natTransComponent_naturality (eqToIso (congrArg functorHomotopyObj w)).hom e.hom
  rw [map_comp_map, map_comp_map] at hn
  exact isUniversal_of_iso (Iso.refl _) ((mapHomotopyCategory F).mapIso e)
    (square_aux hn (((mapHomotopyCategory G).map_comp _ _).symm.trans
      (congrArg (mapHomotopyCategory G).map he))) h

variable {i} {f : C ⟶ D}
  (w : (pre i).app C ≫ (ihom K).map f = (ihom W).map f ≫ (pre i).app D)

private theorem isUniversal_square_edge_iff {A B A' B' : SSet.{u}} [B'.Quasicategory] {r : A ⟶ B}
    {r' : A' ⟶ B'} {F : A ⟶ A'} {G : B ⟶ B'} (w : r ≫ G = F ≫ r') {p : B _⦋0⦌} {a : A _⦋0⦌}
    (e : Edge p (r.app _ a)) {p' : B' _⦋0⦌} {a' : A' _⦋0⦌} (e' : Edge p' (r'.app _ a'))
    (hp : G.app _ p = p') (ha : F.app _ a = a') (he : G.app _ e.edge = e'.edge) :
    Nonempty (StructuredArrow.mk (T := mapHomotopyCategory r') (Y := mk (F.app _ a))
      ((mapHomotopyCategory G).map (homMk e) ≫
        natTransComponent (eqToIso (congrArg functorHomotopyObj w)).hom a)).IsUniversal ↔
      Nonempty (StructuredArrow.mk (T := mapHomotopyCategory r') (Y := mk a')
        (homMk e')).IsUniversal := by
  obtain ⟨v, hv, h⟩ := exists_edge_eqToHom w a (e.map G)
  subst hp ha
  obtain rfl : v = e' := Edge.ext (hv.trans he)
  exact iff_of_eq (congrArg (fun g ↦ Nonempty (StructuredArrow.mk
    (T := mapHomotopyCategory r') (Y := mk (F.app _ a)) g).IsUniversal) h)

omit [C.Quasicategory] in
/-- The square of restriction functors sends the arrow of a cone `q` to the arrow of `q ≫ f`. -/
private theorem isUniversal_square_iff
    (hW : categoricalEquivalences (SSet.stdSimplex.isTerminalObj₀.from W))
    (hD : HasColimitsOfShape K D)
    (q : simplicialRightCone K ⟶ C) :
    Nonempty (StructuredArrow.mk (T := mapHomotopyCategory ((pre i).app D))
      (Y := mk (((ihom W).map f).app _ ((constantDiagramMap W C).app _ (colimitConeApex q))))
      ((mapHomotopyCategory ((ihom K).map f)).map (restrictedConeArrow i q) ≫
        natTransComponent (eqToIso (congrArg functorHomotopyObj w)).hom _)).IsUniversal ↔
      IsColimitDiagram (q ≫ f) := by
  refine Iff.trans ?_ (isUniversal_restrictedConeArrow_iff i hW hD (q ≫ f))
  have := functorSimplicialSet_quasicategory K D
  refine isUniversal_square_edge_iff w (restrictedConeEdge i q) (restrictedConeEdge i (q ≫ f))
    ?_ ?_ ?_
  · exact functionSpaceVertexEquiv_post _ f
  · have h : constantDiagramMap W C ≫ (ihom W).map f = f ≫ constantDiagramMap W D := by
      rw [constantDiagramMap, constantDiagramMap, ← curry_natural_right, ← curry_natural_left,
        CartesianMonoidalCategory.whiskerLeft_snd]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app h _) _).trans
      (congrArg ((constantDiagramMap W D).app _) (SSet.yonedaEquiv_comp _ f).symm)
  · refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
    exact (curry_natural_right _ _).symm

/-- Let `i : K ⟶ W` be a map to a simplicial set that is categorically equivalent to a point. The
restrictions along `i` of the functors to `C` and to `D` form a left adjointable square for a
functor `f : C ⟶ D` if and only if `C` and `D` have all colimits indexed by `K` and `f` preserves
them. -/
theorem leftAdjointable_restriction_iff
    (hW : categoricalEquivalences (SSet.stdSimplex.isTerminalObj₀.from W)) :
    letI := functorSimplicialSet_quasicategory W C
    letI := functorSimplicialSet_quasicategory W D
    letI := functorSimplicialSet_quasicategory K C
    letI := functorSimplicialSet_quasicategory K D
    LeftAdjointable (eqToIso (congrArg functorHomotopyObj w)) ↔
      HasColimitsOfShape K C ∧ HasColimitsOfShape K D ∧ PreservesColimitsOfShape K f := by
  have := functorSimplicialSet_quasicategory W C
  have := functorSimplicialSet_quasicategory W D
  have := functorSimplicialSet_quasicategory K C
  have := functorSimplicialSet_quasicategory K D
  rw [leftAdjointable_iff_isUniversal, exists_leftAdjoint_restriction_iff i hW,
    exists_leftAdjoint_restriction_iff i hW]
  refine and_congr_right fun hC ↦ and_congr_right fun hD ↦ ⟨fun h q hq ↦ ?_, fun h d c u hu ↦ ?_⟩
  · exact (isUniversal_square_iff w hW hD q).1
      (h _ _ _ ((isUniversal_restrictedConeArrow_iff i hW hC q).2 hq))
  · obtain ⟨p, rfl⟩ := (SSet.functionSpaceVertexEquiv K C).surjective d
    obtain ⟨q, rfl, hq⟩ := hC p
    have h₁ := (isUniversal_restrictedConeArrow_iff i hW hC q).2 hq
    have h₂ := (isUniversal_square_iff w hW hD q).2 (h q hq)
    exact isUniversal_square_of_isUniversal w _ _ h₁ hu h₂

end Restriction

end HigherAlgebra.Quasicategories
