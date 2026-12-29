module

public import HigherAlgebra.Quasicategory.DiscreteCommaLimits
import HigherToposTheory.Chapter2.OvercategoryOuterHornExtension
import LeanFormalizations.Quasicategories.InitialVertexLeftAnodyne

/-!
# Cocartesian edges as initial objects of comma objects

Let `r : B ⟶ S` be a map of simplicial sets and let `x` be a vertex of `B`. Consider the comma
object of the arrows from `x` to the vertices with a property `T`. The arrows over an edge `d` of
`S` form a part of the comma object if we ask that a simplex, seen as a cone with cone point `x`,
lies over the constant cone on `d`. If all vertices over the target of `d` have the property `T`,
then a cocartesian edge over `d` is an initial vertex of this part. The reason is that a cone over
the boundary of a simplex is an outer horn.

It follows that a family of cocartesian edges is left anodyne in the comma object if the parts of
their images cover the comma object without overlap (`isLeftAnodyneFamily_of_isCocartesianEdge`).
-/

public section

open CategoryTheory HomotopicalAlgebra Limits Opposite SSet
open HigherToposTheory (IsCocartesianEdge boundaryConeInitialEdge
  boundaryConeInitialEdge_comp_prefixPointJoinBoundaryIso fullSubcategory
  isCocartesianEdge_iff_hasLift_firstOuterHorn simplicialLeftCone simplicialLeftConeDiagram
  simplicialLeftConeFunctor simplicialLeftConePoint simplicialUndercategoryHomEquiv
  simplicialUndercategoryHomEquiv_naturality)
open HigherToposTheory.PointwiseKanExtension
open LeanFormalizations.Quasicategories (IsInitial boundaryFirstVertex isInitial_iff_boundary
  leftAnodyneExtensions prefixPointJoinBoundaryIso prefixPointJoinBoundaryIso_hom_ι
  prefixPointJoinStdIso simplicialJoinStdIso)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {B S X Y Z : SSet.{u}} {I : Type u}

/-! ### Cones with a constant edge -/

/-- The cone over `Y` that is constant on `Y` with value the target of `e`, so that all edges from
the cone point to vertices of `Y` go to `e`. -/
@[expose] noncomputable def edgeCone (e : (Δ[1] : SSet.{u}) ⟶ Z) (Y : SSet.{u}) :
    simplicialLeftCone Y ⟶ Z :=
  simplicialLeftConeFunctor.map (stdSimplex.isTerminalObj₀.from Y) ≫
    (simplicialJoinStdIso 0 0).hom ≫ e

/-- The restriction of a constant cone is constant. -/
@[reassoc (attr := simp)]
theorem map_comp_edgeCone (e : (Δ[1] : SSet.{u}) ⟶ Z) (f : X ⟶ Y) :
    simplicialLeftConeFunctor.map f ≫ edgeCone e Y = edgeCone e X := by
  rw [edgeCone, ← Functor.map_comp_assoc,
    stdSimplex.isTerminalObj₀.hom_ext (f ≫ _) (stdSimplex.isTerminalObj₀.from X), edgeCone]

/-- The constant cone over a point is an edge. -/
theorem joinStdIso_inv_comp_edgeCone (e : (Δ[1] : SSet.{u}) ⟶ Z) :
    (simplicialJoinStdIso 0 0).inv ≫ edgeCone e (Δ[0] : SSet.{u}) = e := by
  rw [edgeCone, stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from _) (𝟙 _),
    CategoryTheory.Functor.map_id]
  exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans (Iso.inv_hom_id_assoc _ _)

/-- The cone point of a constant cone is the source of the edge. -/
theorem point_comp_edgeCone (e : (Δ[1] : SSet.{u}) ⟶ Z) (Y : SSet.{u}) :
    simplicialLeftConePoint.app Y ≫ edgeCone e Y = stdSimplex.δ 1 ≫ e := by
  rw [edgeCone, ← simplicialLeftConePoint.naturality_assoc]
  refine (Category.id_comp _).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ e) ?_))
  exact (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl 0 0).trans
    (congrArg stdSimplex.map (by decide))

/-- The diagram of a constant cone is constant with value the target of the edge. -/
theorem diagram_comp_edgeCone (e : (Δ[1] : SSet.{u}) ⟶ Z) (Y : SSet.{u}) :
    simplicialLeftConeDiagram.app Y ≫ edgeCone e Y =
      stdSimplex.isTerminalObj₀.from Y ≫ stdSimplex.δ 0 ≫ e := by
  rw [edgeCone, ← simplicialLeftConeDiagram.naturality_assoc]
  refine congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ e) ?_))
  exact (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr 0 0).trans
    (congrArg stdSimplex.map (by decide))

/-- The image of a constant cone is constant. -/
theorem edgeCone_comp (e : (Δ[1] : SSet.{u}) ⟶ Y) (f : Y ⟶ Z) (X : SSet.{u}) :
    edgeCone e X ≫ f = edgeCone (e ≫ f) X :=
  (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))

/-! ### Simplicial sets with initial vertices in all components -/

/-- Let `X` be the disjoint union of subcomplexes `A i`. Maps on the `A i` come from a map
on `X`. -/
private theorem exists_glue (A : I → X.Subcomplex)
    (hA : ∀ (n : ℕ) (x : X _⦋n⦌), ∃! i, x ∈ (A i).obj (op ⦋n⦌)) (l : ∀ i, (A i : SSet.{u}) ⟶ Y) :
    ∃ L : X ⟶ Y, ∀ i, (A i).ι ≫ L = l i := by
  have hA' (n : SimplexCategoryᵒᵖ) (x : X.obj n) : ∃! i, x ∈ (A i).obj n := hA n.unop.len x
  let c (n : SimplexCategoryᵒᵖ) (x : X.obj n) : I := (hA' n x).choose
  have hc (n) (x : X.obj n) : x ∈ (A (c n x)).obj n := (hA' n x).choose_spec.1
  let F (n : SimplexCategoryᵒᵖ) (x : X.obj n) : Y.obj n := (l (c n x)).app n ⟨x, hc n x⟩
  have hF (n) (x : X.obj n) (i : I) (hi : x ∈ (A i).obj n) : F n x = (l i).app n ⟨x, hi⟩ := by
    obtain rfl : i = c n x := (hA' n x).unique hi (hc n x)
    rfl
  refine ⟨{ app := fun n ↦ TypeCat.ofHom (F n), naturality := fun m n g ↦ ?_ }, fun i ↦ ?_⟩
  · refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    change F n (X.map g x) = Y.map g (F m x)
    rw [hF n _ (c m x) ((A (c m x)).map g (hc m x))]
    exact NatTrans.naturality_apply (l (c m x)) g ⟨x, hc m x⟩
  · refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    exact hF n x.1 i x.2

/-- Let `X` be the disjoint union of subcomplexes `A i`, and let `a i` be an initial vertex of
`A i`. The map to `X` from the discrete simplicial set with vertices `a i` is left anodyne. -/
private theorem leftAnodyneExtensions_of_isInitial (A : I → X.Subcomplex)
    (hA : ∀ (n : ℕ) (x : X _⦋n⦌), ∃! i, x ∈ (A i).obj (op ⦋n⦌)) (a : ∀ i, (A i : SSet.{u}) _⦋0⦌)
    (ha : ∀ i, IsInitial (A i : SSet.{u}) (a i)) {j : nerve (Discrete I) ⟶ X}
    (hj : ∀ i, discreteVertex i ≫ j = SSet.const (a i) ≫ (A i).ι) : leftAnodyneExtensions j := by
  intro Y Z q hq
  refine ⟨fun {f g} sq ↦ ?_⟩
  have s (i) : CommSq (discreteVertex i ≫ f)
      (SSet.const (a i) : (Δ[0] : SSet.{u}) ⟶ (A i : SSet.{u})) q ((A i).ι ≫ g) :=
    ⟨by rw [Category.assoc, sq.w, reassoc_of% (hj i)]⟩
  have hl (i) : (s i).HasLift := ((ha i).leftAnodyneExtensions_point q hq).sq_hasLift (s i)
  obtain ⟨L, hL⟩ := exists_glue A hA fun i ↦ (s i).lift
  refine CommSq.HasLift.mk' ⟨L, ?_, ?_⟩
  · refine Cofan.IsColimit.hom_ext (nonempty_isColimit_discreteVertex I).some _ _ fun i ↦ ?_
    change discreteVertex i ≫ j ≫ L = discreteVertex i ≫ f
    rw [reassoc_of% (hj i), hL, (s i).fac_left]
  · refine SSet.hom_ext fun ⟨⟨n⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    obtain ⟨i, hi, -⟩ := hA n x
    have h : (A i).ι ≫ L ≫ q = (A i).ι ≫ g := by rw [reassoc_of% (hL i), (s i).fac_right]
    exact ConcreteCategory.congr_hom (congr_app h (op ⦋n⦌)) ⟨x, hi⟩

/-! ### The comma object over constant cones -/

variable {T : ObjectProperty B.HomotopyCategory} {x : B _⦋0⦌} {r : B ⟶ S}

/-- A map whose vertices have the property `T` factors through the full subcategory. -/
private theorem exists_lift_fullSubcategory (f : Y ⟶ B)
    (hf : ∀ y : Y _⦋0⦌, T (HomotopyCategory.mk (f.app (op ⦋0⦌) y))) :
    ∃ g : Y ⟶ (fullSubcategory B T : SSet.{u}), g ≫ (fullSubcategory B T).ι = f :=
  ⟨Subcomplex.lift f (HigherToposTheory.range_le_fullSubcategory_of_vertices _ f hf),
    Subcomplex.lift_ι _ _⟩

/-- The part of the comma object that consists of the cones over the constant cone on `d`. -/
private def commaComponent (T : ObjectProperty B.HomotopyCategory) (x : B _⦋0⦌) (r : B ⟶ S)
    (d : (Δ[1] : SSet.{u}) ⟶ S) : (rightCommaLink T x).Subcomplex where
  obj n := {s | simplicialLeftConeFunctor.map (SSet.yonedaEquiv.symm s) ≫ rightCommaCone T x ≫ r =
    edgeCone d (stdSimplex.obj n.unop)}
  map {m n} g s hs := by
    have h : SSet.yonedaEquiv.symm ((rightCommaLink T x).map g s) =
        stdSimplex.map g.unop ≫ SSet.yonedaEquiv.symm s :=
      (SSet.yonedaEquiv_symm_naturality_left g.unop s).symm
    change simplicialLeftConeFunctor.map _ ≫ _ = _
    rw [h, Functor.map_comp, Category.assoc,
      show simplicialLeftConeFunctor.map (SSet.yonedaEquiv.symm s) ≫ _ = _ from hs,
      map_comp_edgeCone]

/-- Cones agree if they have the same cone point and agree over all simplices of the diagram. -/
private theorem leftCone_hom_ext {f g : simplicialLeftCone Y ⟶ Z}
    (h : simplicialLeftConePoint.app Y ≫ f = simplicialLeftConePoint.app Y ≫ g)
    (h' : ∀ (n : ℕ) (y : Δ[n] ⟶ Y), simplicialLeftConeFunctor.map y ≫ f =
      simplicialLeftConeFunctor.map y ≫ g) : f = g := by
  let E := simplicialUndercategoryHomEquiv (simplicialLeftConePoint.app Y ≫ g) Y
  have key : E.symm ⟨f, h⟩ = E.symm ⟨g, rfl⟩ := by
    refine SSet.hom_ext fun ⟨⟨n⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun y ↦ ?_
    obtain ⟨y, rfl⟩ := SSet.yonedaEquiv.surjective y
    rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp]
    refine congrArg _ ((simplicialUndercategoryHomEquiv _ _).injective (Subtype.ext ?_))
    refine (simplicialUndercategoryHomEquiv_naturality _ y _).trans
      (Eq.trans ?_ (simplicialUndercategoryHomEquiv_naturality _ y _).symm)
    change simplicialLeftConeFunctor.map y ≫ (E (E.symm _)).val =
      simplicialLeftConeFunctor.map y ≫ (E (E.symm _)).val
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact h' n y
  exact congrArg Subtype.val (E.symm.injective key)

/-- A map to the comma object factors through the part of `d` if and only if the corresponding cone
lies over the constant cone on `d`. -/
private theorem range_le_commaComponent_iff {d : (Δ[1] : SSet.{u}) ⟶ S}
    (hd : stdSimplex.δ 1 ≫ d = SSet.const (r.app (op ⦋0⦌) x)) (f : Y ⟶ rightCommaLink T x) :
    Subcomplex.range f ≤ commaComponent T x r d ↔
      simplicialLeftConeFunctor.map f ≫ rightCommaCone T x ≫ r = edgeCone d Y := by
  constructor
  · intro h
    refine leftCone_hom_ext ?_ fun n y ↦ ?_
    · rw [point_comp_edgeCone, hd, ← SSet.const_comp, ← point_comp_map_rightCommaCone f]
      simp only [Category.assoc]
    · have hy := h (op ⦋n⦌) ⟨SSet.yonedaEquiv y, rfl⟩
      change simplicialLeftConeFunctor.map (SSet.yonedaEquiv.symm (f.app _ (SSet.yonedaEquiv y))) ≫
        _ = _ at hy
      rw [← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply, Functor.map_comp, Category.assoc] at hy
      exact hy.trans (map_comp_edgeCone d y).symm
  · rintro h ⟨⟨n⟩⟩ _ ⟨y, rfl⟩
    change simplicialLeftConeFunctor.map (SSet.yonedaEquiv.symm (f.app _ y)) ≫ _ = _
    obtain ⟨y, rfl⟩ := SSet.yonedaEquiv.surjective y
    rw [← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply, Functor.map_comp, Category.assoc, h,
      map_comp_edgeCone]

/-- Let `d` be an edge of `S` such that all vertices over its target have the property `T`. A
cocartesian edge over `d` is an initial vertex of the part of `d`. -/
private theorem isInitial_commaComponent {d : (Δ[1] : SSet.{u}) ⟶ S}
    (hd : stdSimplex.δ 1 ≫ d = SSet.const (r.app (op ⦋0⦌) x))
    (hT : ∀ b : B _⦋0⦌, SSet.const (r.app (op ⦋0⦌) b) = stdSimplex.δ 0 ≫ d →
      T (HomotopyCategory.mk b))
    (s : (commaComponent T x r d : SSet.{u}) _⦋0⦌)
    (hc : IsCocartesianEdge r ((simplicialJoinStdIso 0 0).inv ≫
      simplicialLeftConeFunctor.map (SSet.yonedaEquiv.symm s.1) ≫ rightCommaCone T x)) :
    IsInitial (commaComponent T x r d : SSet.{u}) s := by
  rw [isInitial_iff_boundary]
  intro n f hf
  obtain ⟨m, rfl⟩ : ∃ m, n = 0 + m := ⟨n, (Nat.zero_add n).symm⟩
  let φ := simplicialLeftConeFunctor.map (f ≫ (commaComponent T x r d).ι) ≫ rightCommaCone T x
  have hφ : φ ≫ r = edgeCone d _ := by
    refine (Category.assoc _ _ _).trans ((range_le_commaComponent_iff hd _).1 ?_)
    rintro k _ ⟨y, rfl⟩
    exact (f.app _ y).2
  have hv : SSet.yonedaEquiv.symm (boundaryFirstVertex (0 + m)) ≫ f ≫
      (commaComponent T x r d).ι = SSet.yonedaEquiv.symm s.1 := by
    rw [← hf, SSet.yonedaEquiv_symm_comp]
    rfl
  -- the cone over the boundary is an outer horn whose first edge is cocartesian
  let e : simplicialLeftCone (∂Δ[0 + m + 1] : SSet.{u}) ≅ (Λ[0 + m + 2, 0] : SSet.{u}) :=
    prefixPointJoinBoundaryIso.{u} (0 + m + 1)
  let e' : simplicialLeftCone (Δ[0 + m + 1] : SSet.{u}) ≅ Δ[0 + m + 2] :=
    prefixPointJoinStdIso (0 + m + 1)
  have he : e.hom ≫ (horn (0 + m + 2) 0).ι =
      simplicialLeftConeFunctor.map (∂Δ[0 + m + 1].ι) ≫ e'.hom :=
    prefixPointJoinBoundaryIso_hom_ι _
  have sq : CommSq (e.inv ≫ φ) (horn (0 + m + 2) 0).ι r (e'.inv ≫ edgeCone d _) := ⟨by
    rw [← cancel_epi e.hom, reassoc_of% he, Iso.hom_inv_id_assoc, map_comp_edgeCone,
      Category.assoc, Iso.hom_inv_id_assoc, hφ]⟩
  have hs : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge m ≫ e.inv ≫ φ =
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialLeftConeFunctor.map (SSet.yonedaEquiv.symm s.1) ≫ rightCommaCone T x := by
    have h : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge.{u} m =
        HigherToposTheory.firstOuterHornInitialEdge m := by
      rw [← cancel_mono (horn (0 + m + 2) 0).ι, HigherToposTheory.firstOuterHornInitialEdge_ι]
      exact LeanFormalizations.Quasicategories.firstOuterHornInitialEdge_ι m
    rw [h]
    refine (congrArg (· ≫ e.inv ≫ φ)
      (boundaryConeInitialEdge_comp_prefixPointJoinBoundaryIso m).symm).trans ?_
    refine (Category.assoc _ _ _).trans
      ((congrArg (boundaryConeInitialEdge m ≫ ·) (e.hom_inv_id_assoc φ)).trans ?_)
    refine (Category.assoc _ _ _).trans (congrArg ((simplicialJoinStdIso 0 0).inv ≫ ·) ?_)
    exact (Functor.map_comp_assoc simplicialLeftConeFunctor _ _ _).symm.trans
      (congrArg (simplicialLeftConeFunctor.map · ≫ rightCommaCone T x) hv)
  have := (isCocartesianEdge_iff_hasLift_firstOuterHorn r _).1 hc m sq hs
  let c := e'.hom ≫ sq.lift
  have h₁ : simplicialLeftConeFunctor.map (∂Δ[0 + m + 1].ι) ≫ c = φ := by
    rw [← Category.assoc, ← he, Category.assoc, sq.fac_left, Iso.hom_inv_id_assoc]
  have h₂ : c ≫ r = edgeCone d _ := by
    rw [Category.assoc, sq.fac_right, Iso.hom_inv_id_assoc]
  obtain ⟨g, hg⟩ := exists_lift_fullSubcategory (T := T) (simplicialLeftConeDiagram.app _ ≫ c)
    fun y ↦ hT _ (by
      have h := (Category.assoc _ _ _).trans
        ((congrArg (simplicialLeftConeDiagram.app _ ≫ ·) h₂).trans (diagram_comp_edgeCone d _))
      rw [← SSet.const_comp, ← SSet.const_comp, Category.assoc, h, ← Category.assoc,
        stdSimplex.isTerminalObj₀.hom_ext (SSet.const y ≫ _) (𝟙 _), Category.id_comp])
  obtain ⟨t, ht, -⟩ := exists_map_comp_rightCommaCone c g (by
    rw [← point_comp_map_rightCommaCone (f ≫ (commaComponent T x r d).ι)]
    change _ = _ ≫ φ
    rw [← h₁, ← simplicialLeftConePoint.naturality_assoc]
    exact (Category.id_comp _).symm) hg.symm
  have hl : Subcomplex.range t ≤ commaComponent T x r d :=
    (range_le_commaComponent_iff hd _).2 (by rw [reassoc_of% ht, h₂])
  refine ⟨Subcomplex.lift t hl, ?_⟩
  rw [← cancel_mono (commaComponent T x r d).ι, Category.assoc, Subcomplex.lift_ι]
  apply rightCommaLink_hom_ext
  rw [Functor.map_comp, Category.assoc, ht, h₁]

/-- **Cocartesian edges form a left anodyne family.** Let `r : B ⟶ S` be a map and let `e i` be
`r`-cocartesian edges with source `x`. Suppose that all vertices over the targets of the edges
`e i ≫ r` have the property `T`. Suppose also that every cone from `x` to a simplex of vertices with
the property `T` lies over the constant cone on `e i ≫ r` for exactly one `i`. Then the comma object
of the arrows from `x` to objects with the property `T` is a disjoint union of parts with initial
vertices `e i`. -/
theorem isLeftAnodyneFamily_of_isCocartesianEdge {e : I → ((Δ[1] : SSet.{u}) ⟶ B)}
    (hx : ∀ i, stdSimplex.δ 1 ≫ e i = SSet.const x) (hc : ∀ i, IsCocartesianEdge r (e i))
    (hT : ∀ (i) (b : B _⦋0⦌), SSet.const (r.app (op ⦋0⦌) b) = stdSimplex.δ 0 ≫ e i ≫ r →
      T (HomotopyCategory.mk b))
    (h : ∀ (n : ℕ) (f : simplicialLeftCone Δ[n] ⟶ B) (g : Δ[n] ⟶ (fullSubcategory B T : SSet.{u})),
      simplicialLeftConePoint.app _ ≫ f = SSet.const x →
      simplicialLeftConeDiagram.app _ ≫ f = g ≫ (fullSubcategory B T).ι →
        ∃! i, f ≫ r = edgeCone (e i ≫ r) _) : IsLeftAnodyneFamily T x e := by
  have hd (i) : stdSimplex.δ 1 ≫ e i ≫ r = SSet.const (r.app (op ⦋0⦌) x) := by
    rw [reassoc_of% (hx i), SSet.const_comp]
  -- the vertices of the comma object given by the edges
  have ht (i) : ∃ t : (Δ[0] : SSet.{u}) ⟶ rightCommaLink T x, simplicialLeftConeFunctor.map t ≫
      rightCommaCone T x = edgeCone (e i) _ := by
    obtain ⟨g, hg⟩ := exists_lift_fullSubcategory (T := T) (stdSimplex.δ 0 ≫ e i) fun y ↦
      hT i _ (by
        rw [← SSet.const_comp, ← SSet.const_comp, Category.assoc,
          stdSimplex.isTerminalObj₀.hom_ext (SSet.const y) (𝟙 _), Category.id_comp, Category.assoc])
    obtain ⟨t, ht, -⟩ := exists_map_comp_rightCommaCone (edgeCone (e i) Δ[0]) g
      ((point_comp_edgeCone _ _).trans (hx i)) (by
        rw [diagram_comp_edgeCone, hg, stdSimplex.isTerminalObj₀.hom_ext
          (stdSimplex.isTerminalObj₀.from _) (𝟙 _)]
        exact Category.id_comp _)
    exact ⟨t, ht⟩
  choose t ht using ht
  obtain ⟨j, hj⟩ : ∃ j : nerve (Discrete I) ⟶ rightCommaLink T x, ∀ i, discreteVertex i ≫ j = t i :=
    ⟨Cofan.IsColimit.desc (nonempty_isColimit_discreteVertex I).some t,
      Cofan.IsColimit.fac (nonempty_isColimit_discreteVertex I).some t⟩
  have hs (i) : SSet.yonedaEquiv (t i) ∈ (commaComponent T x r (e i ≫ r)).obj (op ⦋0⦌) := by
    change simplicialLeftConeFunctor.map (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (t i))) ≫ _ = _
    rw [Equiv.symm_apply_apply, reassoc_of% (ht i), edgeCone_comp]
  refine ⟨j, leftAnodyneExtensions_of_isInitial (fun i ↦ commaComponent T x r (e i ≫ r))
    (fun n s ↦ ?_) (fun i ↦ ⟨SSet.yonedaEquiv (t i), hs i⟩)
    (fun i ↦ isInitial_commaComponent (hd i) (hT i) _ ?_) fun i ↦ ?_, fun i ↦ ?_⟩
  · have := h n (simplicialLeftConeFunctor.map (SSet.yonedaEquiv.symm s) ≫ rightCommaCone T x)
      (SSet.yonedaEquiv.symm s ≫ rightCommaTarget T x) (point_comp_map_rightCommaCone _) (by
        rw [← simplicialLeftConeDiagram.naturality_assoc, diagram_rightCommaCone, Category.assoc]
        rfl)
    simp only [Category.assoc] at this
    exact this
  · rw [Equiv.symm_apply_apply]
    exact ((congrArg ((simplicialJoinStdIso 0 0).inv ≫ ·) (ht i)).trans
      (joinStdIso_inv_comp_edgeCone (e i))).symm ▸ hc i
  · rw [hj, SSet.const_comp]
    exact (Equiv.symm_apply_apply SSet.yonedaEquiv (t i)).symm.trans (SSet.yonedaEquiv_symm_zero _)
  · refine Eq.trans ?_ (joinStdIso_inv_comp_edgeCone (e i))
    rw [← ht, ← hj, Functor.map_comp, Category.assoc]
    exact Category.assoc _ _ _

end HigherAlgebra.Quasicategory
