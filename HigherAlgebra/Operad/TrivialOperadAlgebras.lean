module

public import HigherAlgebra.Operad.RelativeAlgebras
public import HigherAlgebra.Operad.TrivialOperad
public import HigherAlgebra.Quasicategory.NerveFiber
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
import HigherAlgebra.Operad.CocartesianFibrationCriterion
import HigherAlgebra.Operad.InertLimit
import HigherAlgebra.Quasicategory.CocartesianCommaObject
import HigherAlgebra.Quasicategory.CocartesianEdgeLifts
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.MapsOverBaseChange
import HigherAlgebra.Quasicategory.NerveCommaObject
import HigherAlgebra.Operads.CocartesianLifts
import HigherAlgebra.SimplicialCategory.NerveToOrdinary
import HigherToposTheory.Chapter3.CartesianCocartesianKanBase
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms

/-!
# Algebras over the trivial ∞-operad

Let `r : O ⟶ N(Fin∗)` be an ∞-operad whose image is contained in the trivial ∞-operad, and let
`p : X ⟶ O` be a cocartesian fibration of ∞-operads. The objects of `O` over `⟨1⟩` form a full
simplicial subset, which is the fiber of `r` over `⟨1⟩` (`isPullback_fullSubcategory_overOne`).

We show that a section of `p` is a map of ∞-operads if and only if it is a `p`-right Kan extension
of its restriction to the objects over `⟨1⟩`
(`isOperadMap_iff_isPointwiseRelativeRightKanExtension`). So restriction to the objects over `⟨1⟩`
is a trivial Kan fibration (`exists_trivialKanFibrations_restriction_overOne`). For the trivial
∞-operad itself there is only one object over `⟨1⟩`, and we get that an algebra with values in an
∞-operad is the same as an object over `⟨1⟩`
(`IsInfinityOperad.exists_trivialKanFibrations_trivialAlgebras`).

The proof uses the general criterion for restrictions to full subcategories in
`HigherAlgebra.Quasicategory.DiscreteCommaLimits`. Let `x` be an object of `O` over `N`. Every arrow
from `x` to an object over `⟨1⟩` lies over exactly one of the morphisms `ρ N i : N ⟶ ⟨1⟩`, since
these are all inert morphisms from `N` to `⟨1⟩`. So the inert edges with source `x` over the
morphisms `ρ N i` are initial objects of the components of the comma object, and the value at `x` of
a map of ∞-operads is the product of the values at their targets.
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory HomotopicalAlgebra Limits MonoidalClosed Opposite
  SSet
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration fullSubcategory nerveEdge
  nerveVertex overMappingSpace simplicialLeftCone simplicialLeftConeDiagram
  simplicialLeftConeFunctor simplicialLeftConePoint trivialKanFibrations)
open HigherToposTheory.PointwiseKanExtension
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint prefixPointJoinStdIso
  prefixPointJoinStdIso_base prefixPointJoinStdIso_map_initialVertex simplicialJoinStdIso)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

open FinitePointed (IsInert comp_ρ_toFun_eq_some_iff inert ρ)

variable {O X : SSet.{u}} {r : O ⟶ FinitePointed.nerve.{u}} {p : X ⟶ O}

/-! ### Inert morphisms to `⟨1⟩` -/

private theorem ρ_one (i : ULift.{u} (Fin (FinitePointed.obj.{u} 1).arity)) :
    ρ (FinitePointed.obj.{u} 1) i = 𝟙 _ := by
  obtain rfl : i = ⟨(0 : Fin 1)⟩ := ULift.down_injective (Subsingleton.elim (α := Fin 1) _ _)
  refine Pointed.Hom.ext (funext fun x ↦ Option.ext fun a ↦ ?_)
  obtain rfl : a = ⟨(0 : Fin 1)⟩ := ULift.down_injective (Subsingleton.elim (α := Fin 1) _ _)
  exact comp_ρ_toFun_eq_some_iff (𝟙 (FinitePointed.obj 1)) ⟨0⟩ _ x

private theorem ρ_injective (N : FinitePointed.{u}) : Function.Injective (ρ N) := fun i j h ↦ by
  have hi : (ρ N i).toFun (some i) = some ⟨0⟩ :=
    (comp_ρ_toFun_eq_some_iff (𝟙 N) i ⟨0⟩ (some i)).2 rfl
  rw [h] at hi
  exact Option.some_injective _ ((comp_ρ_toFun_eq_some_iff (𝟙 N) j ⟨0⟩ (some i)).1 hi)

private theorem nerveEdge_injective {M N : FinitePointed.{u}} :
    Function.Injective (nerveEdge : (M ⟶ N) → ((Δ[1] : SSet.{u}) ⟶ _)) := fun _ _ h ↦
  Arrow.mk_injective _ _ (ComposableArrows.arrowEquiv.symm.injective
    (SSet.yonedaEquiv.symm.injective h))

private theorem mk₀_injective {M N : FinitePointed.{u}}
    (h : (SSet.const (nerveVertex M) : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u}) =
      SSet.const (nerveVertex N)) : M = N :=
  congrArg (fun F : ComposableArrows FinitePointed.{u} 0 ↦ F.obj 0) (const_vertex_injective h)

/-- An inert morphism to `⟨1⟩` is one of the morphisms `ρ`. -/
private theorem exists_eq_nerveEdge_ρ {e : (Δ[1] : SSet.{u}) ⟶ FinitePointed.nerve.{u}}
    {N : FinitePointed.{u}}
    (he : ∃ (M M' : FinitePointed.{u}) (f : M ⟶ M'), e = nerveEdge f ∧ IsInert f)
    (h₁ : stdSimplex.δ 1 ≫ e = SSet.const (nerveVertex N))
    (h₀ : stdSimplex.δ 0 ≫ e = SSet.const (nerveVertex (FinitePointed.obj 1))) :
    ∃ i, e = nerveEdge (ρ N i) := by
  obtain ⟨M, M', f, rfl, hf⟩ := he
  obtain rfl := mk₀_injective ((δ_one_nerveEdge f).symm.trans h₁)
  obtain rfl := mk₀_injective ((δ_zero_nerveEdge f).symm.trans h₀)
  obtain ⟨j, hj⟩ := exists_comp_ρ_eq hf ⟨(0 : Fin 1)⟩
  rw [ρ_one, Category.comp_id] at hj
  exact ⟨j, by rw [hj]⟩

private theorem nerveEdge_id (M : FinitePointed.{u}) :
    (nerveEdge (𝟙 M) : (Δ[1] : SSet.{u}) ⟶ FinitePointed.nerve.{u}) = SSet.const (nerveVertex M) :=
  SSet.yonedaEquiv.symm_apply_eq.2 (nerve.σ₀_mk₀_eq M).symm

/-! ### Objects over `⟨1⟩` -/

/-- A map whose vertices lie over `⟨1⟩` is constant over the category of finite pointed sets, since
the identity is the only inert endomorphism of `⟨1⟩`. -/
private theorem comp_eq_const (hr : Subcomplex.range r ≤ Subcomplex.range trivialOperad)
    {Y : SSet.{u}} (g : Y ⟶ O) (h : ∀ y : Y _⦋0⦌,
      r.app (op ⦋0⦌) (g.app (op ⦋0⦌) y) = ComposableArrows.mk₀ (FinitePointed.obj 1)) :
    g ≫ r = SSet.const (nerveVertex (FinitePointed.obj 1)) := by
  refine nerve_hom_ext_of_edges fun s ↦ ?_
  have key : SSet.yonedaEquiv.symm s ≫ g ≫ r =
      SSet.const (nerveVertex (FinitePointed.obj 1)) := by
    have v (j : Fin 2) : stdSimplex.δ j ≫ SSet.yonedaEquiv.symm s ≫ g ≫ r =
        SSet.const (nerveVertex (FinitePointed.obj 1)) := by
      rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
        SSet.const_comp]
      exact congrArg SSet.const (h _)
    have h' := exists_isInert_of_range_le hr (SSet.yonedaEquiv.symm s ≫ g)
    rw [Category.assoc] at h'
    obtain ⟨i, hi⟩ := exists_eq_nerveEdge_ρ h' (v 1) (v 0)
    rw [hi, ρ_one, nerveEdge_id]
  have := congrArg SSet.yonedaEquiv key
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at this
  exact this.trans (congrArg (fun c : ⦋1⦌ ⟶ ⦋0⦌ ↦ (FinitePointed.nerve.{u}).map c.op _)
    (Subsingleton.elim _ _))

/-- The property of an object of `O` to lie over `⟨1⟩`. -/
@[expose] def overOne (r : O ⟶ FinitePointed.nerve.{u}) : ObjectProperty O.HomotopyCategory :=
  fun T ↦ r.app (op ⦋0⦌) (HomotopyCategory.objEquiv T) =
    ComposableArrows.mk₀ (FinitePointed.obj 1)

private theorem exists_lift_overOne {Y : SSet.{u}} {g : Y ⟶ O}
    (hg : g ≫ r = SSet.const (nerveVertex (FinitePointed.obj 1))) :
    ∃ L : Y ⟶ (fullSubcategory O (overOne r) : SSet.{u}),
      L ≫ (fullSubcategory O (overOne r)).ι = g := by
  refine ⟨Subcomplex.lift g (HigherToposTheory.range_le_fullSubcategory_of_vertices _ _ fun y ↦ ?_),
    Subcomplex.lift_ι _ _⟩
  have h : (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y) ≫ g ≫ r = _ :=
    (congrArg (SSet.const y ≫ ·) hg).trans (SSet.comp_const _ _)
  rw [SSet.const_comp] at h
  exact const_vertex_injective h

private theorem fullSubcategory_overOne_comp
    (hr : Subcomplex.range r ≤ Subcomplex.range trivialOperad) :
    (fullSubcategory O (overOne r)).ι ≫ r = SSet.const (nerveVertex (FinitePointed.obj 1)) :=
  comp_eq_const hr _ fun y ↦ (HigherToposTheory.mem_fullSubcategory_obj_zero _ y.1).1 y.2

/-- **The underlying ∞-category as a full subcategory.** If the image of `r : O ⟶ N(Fin∗)` is
contained in the trivial ∞-operad, then the fiber of `r` over `⟨1⟩` is the full simplicial subset
of `O` on the objects over `⟨1⟩`. -/
theorem isPullback_fullSubcategory_overOne
    (hr : Subcomplex.range r ≤ Subcomplex.range trivialOperad) :
    IsPullback (fullSubcategory O (overOne r)).ι (stdSimplex.isTerminalObj₀.from _) r
      (SSet.const (nerveVertex (FinitePointed.obj 1))) := by
  have ex (s : PullbackCone r (SSet.const (nerveVertex (FinitePointed.obj 1)) :
      (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u})) :
      ∃ L : s.pt ⟶ (fullSubcategory O (overOne r) : SSet.{u}),
        L ≫ (fullSubcategory O (overOne r)).ι = s.fst :=
    exists_lift_overOne (s.condition.trans (SSet.comp_const _ _))
  choose L hL using ex
  refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _ L hL
    (fun s ↦ stdSimplex.isTerminalObj₀.hom_ext _ _) fun s m h _ ↦ ?_⟩⟩
  · exact (fullSubcategory_overOne_comp hr).trans (SSet.comp_const _ _).symm
  · rw [← cancel_mono (fullSubcategory O (overOne r)).ι, h, hL]

/-! ### Cones over simplices -/

/-- A map from a simplex to the nerve of a category is determined by its restrictions to the first
edge and to the face opposite to the first vertex. -/
private theorem stdSimplex_hom_ext {C : Type u} [SmallCategory C] {n : ℕ}
    {f g : Δ[n + 1] ⟶ nerve C} (h : stdSimplex.δ 0 ≫ f = stdSimplex.δ 0 ≫ g)
    (h' : stdSimplex.map (SimplexCategory.mkOfSucc (0 : Fin (n + 1))) ≫ f =
      stdSimplex.map (SimplexCategory.mkOfSucc (0 : Fin (n + 1))) ≫ g) : f = g := by
  apply SSet.yonedaEquiv.injective
  apply (Nerve.strictSegal C).spineInjective
  refine SSet.Path.ext' fun k ↦ ?_
  have e (c : Δ[n + 1] ⟶ nerve C) :
      SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.mkOfSucc k) ≫ c) =
        (nerve C).map (SimplexCategory.mkOfSucc k).op (SSet.yonedaEquiv c) :=
    (SSet.yonedaEquiv_naturality _ _).symm
  refine (e f).symm.trans (Eq.trans (congrArg _ ?_) (e g))
  refine Fin.cases h' (fun k ↦ ?_) k
  have hk : (stdSimplex.map (SimplexCategory.mkOfSucc k.succ) : (Δ[1] : SSet.{u}) ⟶ Δ[n + 1]) =
      stdSimplex.map (SimplexCategory.mkOfSucc k) ≫ stdSimplex.δ 0 :=
    (congrArg stdSimplex.map (by
      apply SimplexCategory.Hom.ext
      ext x
      fin_cases x <;> rfl)).trans (stdSimplex.map_comp _ _)
  rw [hk, Category.assoc, Category.assoc, h]

/-- A map from a cone over a simplex to the nerve of a category is determined by its restriction to
the simplex and by the edge from the cone point to the first vertex. -/
private theorem cone_hom_ext {C : Type u} [SmallCategory C] {n : ℕ}
    {c c' : simplicialLeftCone Δ[n] ⟶ nerve C}
    (h : simplicialLeftConeDiagram.app _ ≫ c = simplicialLeftConeDiagram.app _ ≫ c')
    (h' : simplicialLeftConeFunctor.map (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)) ≫ c =
      simplicialLeftConeFunctor.map (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)) ≫ c') :
    c = c' := by
  let P (n : ℕ) : simplicialLeftCone (Δ[n] : SSet.{u}) ≅ Δ[n + 1] := prefixPointJoinStdIso n
  have h₀ : stdSimplex.δ 0 ≫ (P n).inv = simplicialLeftConeDiagram.app _ :=
    (Iso.comp_inv_eq _).2 (prefixPointJoinStdIso_base n).symm
  have h₁ : stdSimplex.map (SimplexCategory.mkOfSucc (0 : Fin (n + 1))) ≫ (P n).inv =
      (P 0).inv ≫
        simplicialLeftConeFunctor.map (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)) := by
    refine (Iso.comp_inv_eq _).2 ((Iso.eq_inv_comp _).2 ?_ |>.trans (Category.assoc _ _ _).symm)
    exact (prefixPointJoinStdIso_map_initialVertex n).symm
  refine (Iso.cancel_iso_inv_left (P n) _ _).1 (stdSimplex_hom_ext ?_ ?_)
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ c) h₀).trans
      (h.trans ((congrArg (· ≫ c') h₀).symm.trans (Category.assoc _ _ _))))
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ c) h₁).trans
      (Eq.trans ?_ ((congrArg (· ≫ c') h₁).symm.trans (Category.assoc _ _ _))))
    exact (Category.assoc _ _ _).trans ((congrArg ((P 0).inv ≫ ·) h').trans
      (Category.assoc _ _ _).symm)

/-! ### Families of inert edges over the morphisms to `⟨1⟩` -/

/-- A family of inert edges with source `x` over the morphisms `ρ N i`. -/
private structure IsInertFamily (r : O ⟶ FinitePointed.nerve.{u}) (x : O _⦋0⦌)
    (N : FinitePointed.{u}) (e : ULift.{u} (Fin N.arity) → ((Δ[1] : SSet.{u}) ⟶ O)) :
    Prop where
  vertex : r.app (op ⦋0⦌) x = nerveVertex N
  source (i) : stdSimplex.δ 1 ≫ e i = SSet.const x
  over (i) : e i ≫ r = nerveEdge (ρ N i)
  cocartesian (i) : IsCocartesianEdge r (e i)

/-- Let `N` and `⟨1⟩` be the images of the cone point and of all vertices of the simplex under a map
from a cone over a simplex to `O`. The image of the cone in the category of finite pointed sets is
the constant cone on exactly one of the morphisms `ρ N i`. -/
private theorem existsUnique_edgeCone
    (hr : Subcomplex.range r ≤ Subcomplex.range trivialOperad) {N : FinitePointed.{u}} {n : ℕ}
    (f : simplicialLeftCone Δ[n] ⟶ O)
    (h₁ : simplicialLeftConePoint.app _ ≫ f ≫ r = SSet.const (nerveVertex N))
    (h₂ : simplicialLeftConeDiagram.app _ ≫ f ≫ r =
      SSet.const (nerveVertex (FinitePointed.obj 1))) :
    ∃! i, f ≫ r = edgeCone (nerveEdge (ρ N i)) Δ[n] := by
  let v : (Δ[0] : SSet.{u}) ⟶ Δ[n] := stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)
  let J : simplicialLeftCone (Δ[0] : SSet.{u}) ≅ Δ[1] := simplicialJoinStdIso 0 0
  have J₁ : stdSimplex.δ 1 ≫ J.inv = simplicialLeftConePoint.app _ :=
    (Iso.comp_inv_eq _).2 (((LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl 0 0).trans
      (congrArg stdSimplex.map (by decide))).symm)
  have J₀ : stdSimplex.δ 0 ≫ J.inv = simplicialLeftConeDiagram.app (Δ[0] : SSet.{u}) :=
    (Iso.comp_inv_eq _).2 (((LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr 0 0).trans
      (congrArg stdSimplex.map (by decide))).symm)
  have hρ (i) : J.inv ≫ simplicialLeftConeFunctor.map v ≫ edgeCone (nerveEdge (ρ N i)) Δ[n] =
      nerveEdge (ρ N i) := by
    rw [map_comp_edgeCone]
    exact joinStdIso_inv_comp_edgeCone _
  -- the edge from the cone point to the first vertex
  obtain ⟨i, hi⟩ : ∃ i, J.inv ≫ simplicialLeftConeFunctor.map v ≫ f ≫ r = nerveEdge (ρ N i) := by
    refine exists_eq_nerveEdge_ρ ?_ ?_ ?_
    · obtain ⟨M, M', g, hg⟩ := exists_isInert_of_range_le hr
        (J.inv ≫ simplicialLeftConeFunctor.map v ≫ f)
      refine ⟨M, M', g, ?_, hg.2⟩
      rw [← hg.1, Category.assoc, Category.assoc]
    · rw [reassoc_of% J₁, ← simplicialLeftConePoint.naturality_assoc, h₁]
      exact SSet.comp_const _ _
    · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) J₀).trans ?_)
      refine (simplicialLeftConeDiagram.naturality_assoc v _).symm.trans ?_
      exact (congrArg (v ≫ ·) h₂).trans (SSet.comp_const _ _)
  refine ⟨i, cone_hom_ext ?_ ((Iso.cancel_iso_inv_left J _ _).1 (hi.trans (hρ i).symm)),
    fun j hj ↦ ρ_injective N (nerveEdge_injective ?_)⟩
  · rw [h₂, diagram_comp_edgeCone, δ_zero_nerveEdge]
    exact (SSet.comp_const _ _).symm
  · rw [← hρ, ← hi, ← hj]

/-- The members of a family of inert edges over the morphisms to `⟨1⟩` are initial objects of the
components of the comma object. -/
private theorem IsInertFamily.isLeftAnodyneFamily
    (hr : Subcomplex.range r ≤ Subcomplex.range trivialOperad) {x : O _⦋0⦌} {N : FinitePointed.{u}}
    {e : ULift.{u} (Fin N.arity) → ((Δ[1] : SSet.{u}) ⟶ O)} (he : IsInertFamily r x N e) :
    IsLeftAnodyneFamily (overOne r) x e := by
  refine isLeftAnodyneFamily_of_isCocartesianEdge he.source he.cocartesian (fun i b hb ↦ ?_)
    fun n f g hf hg ↦ ?_
  · rw [he.over, δ_zero_nerveEdge] at hb
    exact const_vertex_injective hb
  · simp only [he.over]
    refine existsUnique_edgeCone hr f ?_ ?_
    · rw [← Category.assoc, hf, SSet.const_comp, he.vertex]
    · rw [← Category.assoc, hg, Category.assoc, fullSubcategory_overOne_comp hr, SSet.comp_const]

/-- Every object over `N` is the source of a family of inert edges over the morphisms `ρ N i`. -/
private theorem exists_isInertFamily (h : HasInertLifts r) {x : O _⦋0⦌} {N : FinitePointed.{u}}
    (hx : r.app (op ⦋0⦌) x = nerveVertex N) : ∃ e, IsInertFamily r x N e := by
  choose y e he using fun i ↦ h N _ (ρ N i) (FinitePointed.isInert_ρ N i) x hx
  exact ⟨fun i ↦ SSet.yonedaEquiv.symm (e i).edge, hx,
    fun i ↦ (e i).δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _),
    fun i ↦ (symm_edge_comp_eq_nerveEdge_iff _ _).2 (he i).1, fun i ↦ (he i).2⟩

section CocartesianFibration

variable [O.Quasicategory] [X.Quasicategory]

/-- A cocartesian fibration `p : X ⟶ O` between ∞-operads over `N(Fin∗)` is a fibration of
∞-operads. -/
private theorem isOperadFibration_of_isCocartesianFibration (hr : HasInertLifts r)
    (hp : IsCocartesianFibration p) : IsOperadFibration (p ≫ r) r p := by
  refine ⟨⟨rfl, fun e he ↦ ?_⟩, ?_⟩
  · obtain ⟨e, rfl⟩ : ∃ d, SSet.yonedaEquiv.symm (Edge.mk' d).edge = e :=
      SSet.yonedaEquiv.symm.surjective e
    obtain ⟨M, N, f, hf, he⟩ := isInertEdge_iff.1 he
    rw [SSet.yonedaEquiv_symm_comp]
    exact isInertEdge_iff.2 ⟨M, N, f, hf, (hr.isCocartesianLift_map hp hf he).1⟩
  · exact (HigherToposTheory.SimplicialMap.isCategoricalFibration_iff_categoricalFibrations p).2
      hp.categoricalFibrations

/-- A cone in `X` with cocartesian edges over a family of inert edges is a limit relative to
`p`. -/
private theorem IsInertFamily.isRelativeLimitDiagram (h : IsInfinityOperad r)
    (hp : IsOperadFibration (p ≫ r) r p) (hq : IsInfinityOperad (p ≫ r)) {x : O _⦋0⦌}
    {N : FinitePointed.{u}} {e : ULift.{u} (Fin N.arity) → ((Δ[1] : SSet.{u}) ⟶ O)}
    (he : IsInertFamily r x N e)
    (c : simplicialLeftCone (nerve (Discrete (ULift.{u} (Fin N.arity)))) ⟶ X)
    (hx : (simplicialLeftConePoint.app _ ≫ c) ≫ p = SSet.const x)
    (hc : ∀ i, (discreteConeLeg i ≫ c) ≫ p = e i)
    (hq' : ∀ i, IsCocartesianEdge (p ≫ r) (discreteConeLeg i ≫ c)) :
    IsRelativeLimitDiagram p c := by
  let α : (Σ _ : ULift.{u} (Fin N.arity), ULift.{u} (Fin (FinitePointed.obj.{u} 1).arity)) ≃
      ULift.{u} (Fin N.arity) :=
    { toFun := fun s ↦ s.1
      invFun := fun i ↦ ⟨i, ⟨(0 : Fin 1)⟩⟩
      left_inv := fun ⟨i, k⟩ ↦
        congrArg (Sigma.mk i) (ULift.down_injective (Subsingleton.elim (α := Fin 1) _ _))
      right_inv := fun _ ↦ rfl }
  let y := SSet.yonedaEquiv (simplicialLeftConePoint.app _ ≫ c)
  have hy : simplicialLeftConePoint.app _ ≫ c = SSet.const y :=
    (SSet.yonedaEquiv.symm_apply_apply _).symm.trans (SSet.yonedaEquiv_symm_zero _)
  have hg (i) : (discreteConeLeg i ≫ c) ≫ p ≫ r = nerveEdge (ρ N i) := by
    rw [← Category.assoc, hc, he.over]
  refine hp.isRelativeLimitDiagram_of_isInertEdge hq.1 hq.2.1 h.1 h.2.1 α (g := fun i ↦ ρ N i)
    (fun s ↦ (comp_ρ_toFun_eq_some_iff (𝟙 N) s.1 s.2 _).2 rfl) (N := N) (x := y) ?_ hy
    (fun i ↦ ⟨⟨_, _, _, hg i, FinitePointed.isInert_ρ N i⟩, hq' i⟩) hg
  rw [hy, SSet.const_comp] at hx
  exact (congrArg (r.app (op ⦋0⦌)) (const_vertex_injective hx)).trans he.vertex

/-- Every family of objects over the targets of a family of inert edges is the family of targets of
cocartesian edges over it with a common source. -/
private theorem IsInertFamily.exists_edges (h : IsInfinityOperad r)
    (hp : IsCocartesianFibration p) (hq : IsInfinityOperad (p ≫ r)) {x : O _⦋0⦌}
    {N : FinitePointed.{u}} {e : ULift.{u} (Fin N.arity) → ((Δ[1] : SSet.{u}) ⟶ O)}
    (he : IsInertFamily r x N e) (z : ULift.{u} (Fin N.arity) → X _⦋0⦌)
    (hz : ∀ i, SSet.const (z i) ≫ p = stdSimplex.δ 0 ≫ e i) :
    ∃ (w : X _⦋0⦌) (f : ULift.{u} (Fin N.arity) → ((Δ[1] : SSet.{u}) ⟶ X)),
      p.app (op ⦋0⦌) w = x ∧ ∀ i, stdSimplex.δ 1 ≫ f i = SSet.const w ∧
        stdSimplex.δ 0 ≫ f i = SSet.const (z i) ∧ f i ≫ p = e i ∧
          IsCocartesianEdge (p ≫ r) (f i) := by
  have ip : InnerFibration p :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  let e' (i) : Edge x (p.app (op ⦋0⦌) (z i)) := Edge.mk (SSet.yonedaEquiv (e i))
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, he.source, SSet.yonedaEquiv_const])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← hz, SSet.const_comp, SSet.yonedaEquiv_const])
  have he' (i) : SSet.yonedaEquiv.symm (e' i).edge = e i := Equiv.symm_apply_apply _ _
  have hs : IsDirectSum r _ x e' := ⟨he.vertex, fun i ↦
    ⟨(symm_edge_comp_eq_nerveEdge_iff _ _).1 ((congrArg (· ≫ r) (he' i)).trans (he.over i)),
      (he' i).symm ▸ he.cocartesian i⟩⟩
  obtain ⟨y, d, hy, hd⟩ := hq.2.2 N z fun i ↦ (hs.2 i).1.target
  have hd' (i) := h.1.isCocartesianLift_map hp (FinitePointed.isInert_ρ N i) (hd i)
  have hy' : IsDirectSum r _ (p.app (op ⦋0⦌) y) fun i ↦ (d i).map p := ⟨hy, fun i ↦ (hd' i).1⟩
  -- move the common source of the lifts along an equivalence to an object over `x`
  obtain ⟨u, -, -, τ, -⟩ := hy'.exists_invStruct h.2.1 hs
  obtain ⟨w, v, hv, hvc⟩ := exists_cocartesian_edge hp u rfl
  choose f hf σ using fun i ↦ exists_edge_of_compStruct hvc (d i) (τ i).some hv rfl
  have hf' (i) : SSet.yonedaEquiv.symm (f i).edge ≫ p = e i := by
    rw [SSet.yonedaEquiv_symm_comp, hf, he']
  refine ⟨w, fun i ↦ SSet.yonedaEquiv.symm (f i).edge, ?_, fun i ↦ ⟨?_, ?_, hf' i, ?_⟩⟩
  · exact (v.map p).tgt_eq.symm.trans ((congrArg (O.δ 0) hv).trans u.tgt_eq)
  · exact (f i).δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _)
  · exact (f i).δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _)
  · refine Operads.isCocartesianEdge_comp p r _ ?_ (by rw [hf']; exact he.cocartesian i)
    exact (isCocartesianEdge_iff_of_compStruct (σ i).some hvc).2 (hd' i).2

omit [X.Quasicategory] in
/-- Constant edges are cocartesian. -/
private theorem isCocartesianEdge_const (q : O ⟶ FinitePointed.nerve.{u}) (x : O _⦋0⦌) :
    IsCocartesianEdge q (SSet.const x) := by
  have : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  have : IsIso (HomotopyCategory.homMk (Edge.id x)) := by
    rw [HomotopyCategory.homMk_id]
    infer_instance
  have h : SSet.yonedaEquiv.symm (Edge.id x).edge = SSet.const x :=
    SSet.yonedaEquiv.symm_apply_eq.2
      (congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ ↦ O.map f.op x) (Subsingleton.elim _ _))
  exact h ▸ isCocartesianEdge_of_isIso_homMk q (Edge.id x)

/-- The object of the category of finite pointed sets under an object of `O`. -/
private abbrev underlying (r : O ⟶ FinitePointed.nerve.{u}) (x : O _⦋0⦌) : FinitePointed.{u} :=
  ComposableArrows.obj' (r.app (op ⦋0⦌) x) 0

/-- A section of `p` is a map of ∞-operads if and only if it sends given families of inert edges
over the morphisms to `⟨1⟩` to cocartesian edges. -/
private theorem isOperadMap_section_iff (h : IsInfinityOperad r) (hq : IsInfinityOperad (p ≫ r))
    {e : ∀ x : OutsideVertex (overOne r),
      ULift.{u} (Fin (underlying r x.val).arity) → ((Δ[1] : SSet.{u}) ⟶ O)}
    (he : ∀ x, IsInertFamily r x.val _ (e x)) {F : O ⟶ X} (hF : F ≫ p = 𝟙 O) :
    IsOperadMap r (p ≫ r) F ↔ ∀ x i, IsCocartesianEdge (p ≫ r) (e x i ≫ F) := by
  have hF' : F ≫ p ≫ r = r := by rw [← Category.assoc, hF, Category.id_comp]
  have ir : InnerFibration r := (HigherToposTheory.innerFibration_nerve_iff_quasicategory r).2 ‹_›
  have iq : InnerFibration (p ≫ r) :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory _).2 ‹_›
  refine ⟨fun hF₁ x i ↦ (hF₁.2 _ ⟨⟨_, _, _, (he x).over i, FinitePointed.isInert_ρ _ i⟩,
    (he x).cocartesian i⟩).2, fun hF₁ ↦ ⟨hF', ?_⟩⟩
  refine (forall_isInertEdge_iff_forall_ρ h.1 hq.1 hq.2.1 hF').2 fun N i d hd hd' ↦ ?_
  refine ⟨⟨_, _, _, by rw [Category.assoc, hF', hd], FinitePointed.isInert_ρ N i⟩, ?_⟩
  obtain ⟨x, hx⟩ : ∃ x : O _⦋0⦌, stdSimplex.δ 1 ≫ d = SSet.const x :=
    ⟨_, (SSet.yonedaEquiv.symm_apply_apply _).symm.trans (SSet.yonedaEquiv_symm_zero _)⟩
  have hx' : r.app (op ⦋0⦌) x = nerveVertex N := by
    refine const_vertex_injective ?_
    rw [← SSet.const_comp, ← hx, Category.assoc, hd, δ_one_nerveEdge]
  -- compare with an edge over the same morphism that is sent to a cocartesian edge
  suffices H : ∃ a : (Δ[1] : SSet.{u}) ⟶ O, stdSimplex.δ 1 ≫ a = SSet.const x ∧
      a ≫ r = nerveEdge (ρ N i) ∧ IsCocartesianEdge r a ∧ IsCocartesianEdge (p ≫ r) (a ≫ F) by
    obtain ⟨a, ha, ha', hac, haF⟩ := H
    exact isCocartesianEdge_comp_of_comp_eq F (ha.trans hx.symm) (ha'.trans hd.symm) hac hd'.2 haF
  by_cases hx₁ : overOne r (vertexAt x 0)
  · have hv : O.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x := by
      rw [SimplexCategory.Hom.ext_zero_left (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _) rfl]
      simp
    have hx₂ : r.app (op ⦋0⦌) x = nerveVertex (FinitePointed.obj 1) :=
      (congrArg (r.app (op ⦋0⦌)) hv).symm.trans hx₁
    obtain rfl : N = FinitePointed.obj 1 :=
      congrArg (fun F : ComposableArrows FinitePointed.{u} 0 ↦ F.obj 0) (hx'.symm.trans hx₂)
    refine ⟨SSet.const x, SSet.comp_const _ _, ?_, isCocartesianEdge_const r x, ?_⟩
    · rw [ρ_one, nerveEdge_id, SSet.const_comp, hx₂]
    · rw [SSet.const_comp]
      exact isCocartesianEdge_const _ _
  · let x' : OutsideVertex (overOne r) := ⟨x, hx₁⟩
    obtain rfl : N = underlying r x'.val :=
      congrArg (fun F : ComposableArrows FinitePointed.{u} 0 ↦ F.obj 0) hx'.symm
    exact ⟨e x' i, (he x').source i, (he x').over i, (he x').cocartesian i, hF₁ x' i⟩

/-- The families of inert edges over the morphisms to `⟨1⟩` compute right Kan extensions from the
full subcategory of the objects over `⟨1⟩`. -/
private theorem exists_computesRightKanExtensions (h : IsInfinityOperad r)
    (hr : Subcomplex.range r ≤ Subcomplex.range trivialOperad) (hp : IsCocartesianFibration p)
    (hq : IsInfinityOperad (p ≫ r)) :
    ∃ e : ∀ x : OutsideVertex (overOne r),
        ULift.{u} (Fin (underlying r x.val).arity) → ((Δ[1] : SSet.{u}) ⟶ O),
      (∀ x, IsInertFamily r x.val _ (e x)) ∧
        ComputesRightKanExtensions (overOne r) p (𝟙 O) (p ≫ r) e := by
  choose e he using fun x : OutsideVertex (overOne r) ↦
    exists_isInertFamily h.1 (N := underlying r x.val) (x := x.val) (ComposableArrows.ext₀ rfl)
  refine ⟨e, he, fun x ↦ (he x).isLeftAnodyneFamily hr, fun x c hx hc hc' ↦ ?_, fun x z hz ↦ ?_⟩
  · exact (he x).isRelativeLimitDiagram h (isOperadFibration_of_isCocartesianFibration h.1 hp) hq c
      hx hc hc'
  · exact (he x).exists_edges h hp hq z hz

/-- Let `r : O ⟶ N(Fin∗)` be an ∞-operad whose image is contained in the trivial ∞-operad, and let
`p : X ⟶ O` be a cocartesian fibration of ∞-operads. A section of `p` is a map of ∞-operads if and
only if it is a `p`-right Kan extension of its restriction to the objects over `⟨1⟩`. -/
theorem isOperadMap_iff_isPointwiseRelativeRightKanExtension (h : IsInfinityOperad r)
    (hr : Subcomplex.range r ≤ Subcomplex.range trivialOperad)
    (hp : IsCocartesianFibration p) (hq : IsInfinityOperad (p ≫ r)) {F : O ⟶ X}
    (hF : F ≫ p = 𝟙 O) :
    IsOperadMap r (p ≫ r) F ↔ IsPointwiseRelativeRightKanExtension (overOne r)
      ((fullSubcategory O (overOne r)).ι ≫ F) p (𝟙 O) F := by
  have iq : InnerFibration (p ≫ r) :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory _).2 ‹_›
  obtain ⟨e, he, H⟩ := exists_computesRightKanExtensions h hr hp hq
  exact (isOperadMap_section_iff h hq he hF).trans
    (H.isPointwiseRelativeRightKanExtension_iff hp.categoricalFibrations hF).symm

/-- Let `r : O ⟶ N(Fin∗)` be an ∞-operad whose image is contained in the trivial ∞-operad, and let
`p : X ⟶ O` be a cocartesian fibration of ∞-operads. Restriction to the objects over `⟨1⟩` is a
trivial Kan fibration from the algebras over `O` with values in `X` to the maps over `O` from the
full subcategory of the objects over `⟨1⟩` to `X`. -/
theorem exists_trivialKanFibrations_restriction_overOne (h : IsInfinityOperad r)
    (hr : Subcomplex.range r ≤ Subcomplex.range trivialOperad)
    (hp : IsCocartesianFibration p) (hq : IsInfinityOperad (p ≫ r)) :
    ∃ R : (relativeAlgebraSubcomplex r (𝟙 O) p : SSet.{u}) ⟶
        overMappingSpace (Over.mk (fullSubcategory O (overOne r)).ι) (Over.mk p),
      R ≫ pullback.fst ((ihom _).map p) (functionSpaceDiagramPoint _) =
          mapsOverInclusion (𝟙 O) p _ ≫ (pre (fullSubcategory O (overOne r)).ι).app X ∧
        trivialKanFibrations R := by
  have iq : InnerFibration (p ≫ r) :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory _).2 ‹_›
  obtain ⟨e, he, H⟩ := exists_computesRightKanExtensions h hr hp hq
  have H' := H.exists_trivialKanFibrations hp.categoricalFibrations
    (Q := IsOperadMap (𝟙 O ≫ r) (p ≫ r)) fun F hF ↦ by
      rw [Category.id_comp]
      exact isOperadMap_section_iff h hq he hF
  rw [Category.comp_id] at H'
  exact H'

/-- In the situation of `exists_trivialKanFibrations_restriction_overOne`, the maps over `O` from
the full subcategory of the objects over `⟨1⟩` to `X` are the sections of the restriction of `p` to
this subcategory. So restriction is a trivial Kan fibration from the algebras to these sections. -/
theorem exists_trivialKanFibrations_restriction_sections (h : IsInfinityOperad r)
    (hr : Subcomplex.range r ≤ Subcomplex.range trivialOperad)
    (hp : IsCocartesianFibration p) (hq : IsInfinityOperad (p ≫ r)) :
    ∃ R : (relativeAlgebraSubcomplex r (𝟙 O) p : SSet.{u}) ⟶
        overMappingSpace (Over.mk (𝟙 (fullSubcategory O (overOne r) : SSet.{u})))
          (Over.mk (pullback.snd p (fullSubcategory O (overOne r)).ι)),
      R ≫ pullback.fst ((ihom _).map (pullback.snd p _)) (functionSpaceDiagramPoint (𝟙 _)) ≫
          (ihom _).map (pullback.fst p (fullSubcategory O (overOne r)).ι) =
          mapsOverInclusion (𝟙 O) p _ ≫ (pre (fullSubcategory O (overOne r)).ι).app X ∧
        trivialKanFibrations R := by
  obtain ⟨R, hR, hR'⟩ := exists_trivialKanFibrations_restriction_overOne h hr hp hq
  obtain ⟨c, hc⟩ := exists_overMappingSpace_iso_of_isPullback
    (IsPullback.of_hasPullback p (fullSubcategory O (overOne r)).ι) (Category.id_comp _)
  refine ⟨R ≫ c.inv, ?_, ?_⟩
  · refine Eq.trans ?_ hR
    refine (Category.assoc _ _ _).trans (congrArg (R ≫ ·) ?_)
    exact (Iso.inv_comp_eq c).2 hc.symm
  · rw [HigherToposTheory.trivialKanFibrations_eq_rlp_monomorphisms] at hR' ⊢
    exact MorphismProperty.comp_mem _ _ _ hR' (MorphismProperty.rlp_of_isIso _ _)

end CocartesianFibration

/-! ### Evaluation at `⟨1⟩` -/

/-- The composite of a chain of commutative squares. -/
private theorem comp_eq_of_squares {C : Type*} [Category* C] {A B D E F G H I J K : C} {e : A ⟶ B}
    {R : B ⟶ D} {c : D ⟶ E} {d : E ⟶ F} {φ : F ⟶ G} {f' : E ⟶ H} {v : H ⟶ G} {f : D ⟶ I}
    {k : I ⟶ H} {i : B ⟶ J} {P : J ⟶ I} {m : J ⟶ K} {i' : A ⟶ K} {w : K ⟶ G}
    (hd : d ≫ φ = f' ≫ v) (hc : c ≫ f' = f ≫ k) (hR : R ≫ f = i ≫ P) (he : e ≫ i ≫ m = i')
    (h : P ≫ k ≫ v = m ≫ w) : (e ≫ R ≫ c ≫ d) ≫ φ = i' ≫ w := by
  simp only [Category.assoc, hd, reassoc_of% hc, reassoc_of% hR, h, ← he]

/-- **Algebras over the trivial ∞-operad.** Let `r : O ⟶ N(Fin∗)` be an ∞-operad. Evaluation at
`⟨1⟩` is a trivial Kan fibration from the algebras over the trivial ∞-operad with values in `O` to
the fiber of `r` over `⟨1⟩`. -/
theorem IsInfinityOperad.exists_trivialKanFibrations_trivialAlgebras [O.Quasicategory]
    (h : IsInfinityOperad r) :
    ∃ E : (algebraSubcomplex trivialOperad r : SSet.{u}) ⟶
        nerveFiber r (FinitePointed.obj 1),
      E ≫ pullback.fst _ _ = mapsOverInclusion trivialOperad r _ ≫
          HigherToposTheory.evalAtVertex (nerveVertex ⟨FinitePointed.obj 1⟩) O ∧
        trivialKanFibrations E := by
  have sq := IsPullback.of_hasPullback r trivialOperad
  have := quasicategory_of_isPullback_trivialOperad sq
  obtain ⟨e, he⟩ := h.1.exists_algebraSubcomplex_iso_of_isPullback sq
  obtain ⟨R, hR, hR'⟩ := exists_trivialKanFibrations_restriction_overOne isInfinityOperad_inert
    le_rfl (h.1.isCocartesianFibration_of_isPullback sq) (h.of_isPullback_trivialOperad sq)
  -- the objects over `⟨1⟩` form a point
  let j := (fullSubcategory (nerve (WideSubcategory inert.{u})) (overOne trivialOperad)).ι
  have hj {K : SSet.{u}} (f g : K ⟶ (fullSubcategory (nerve (WideSubcategory inert.{u}))
      (overOne trivialOperad) : SSet.{u})) : f = g := by
    rw [← cancel_mono j, ← cancel_mono trivialOperad, Category.assoc, Category.assoc,
      fullSubcategory_overOne_comp le_rfl, SSet.comp_const, SSet.comp_const]
  let v : (fullSubcategory (nerve (WideSubcategory inert.{u}))
      (overOne trivialOperad) : SSet.{u}) _⦋0⦌ :=
    ⟨nerveVertex ⟨FinitePointed.obj 1⟩, (HigherToposTheory.mem_fullSubcategory_obj_zero _ _).2
      (ComposableArrows.ext₀ rfl)⟩
  obtain ⟨c, hc⟩ := exists_overMappingSpace_iso_of_isPullback sq (a := j) rfl
  obtain ⟨d, hd⟩ := exists_overMappingSpace_iso_fiber (fun K ↦ hj (K := K)) v
    (j ≫ trivialOperad) r (s := ComposableArrows.mk₀ (FinitePointed.obj 1))
    (ComposableArrows.ext₀ rfl)
  refine ⟨e.hom ≫ R ≫ c.hom ≫ d.hom, ?_, ?_⟩
  · have hv : (pre j).app _ ≫ HigherToposTheory.evalAtVertex v (pullback r trivialOperad) =
        HigherToposTheory.evalAtVertex (nerveVertex ⟨FinitePointed.obj 1⟩) _ :=
      HigherToposTheory.pre_app_comp_evalAtVertex j v _
    refine comp_eq_of_squares hd hc hR he ?_
    rw [HigherToposTheory.ihom_map_comp_evalAtVertex, HigherToposTheory.ihom_map_comp_evalAtVertex,
      reassoc_of% hv]
  · rw [HigherToposTheory.trivialKanFibrations_eq_rlp_monomorphisms] at hR' ⊢
    exact MorphismProperty.comp_mem _ _ _ (MorphismProperty.rlp_of_isIso _ _)
      (MorphismProperty.comp_mem _ _ _ hR' (MorphismProperty.rlp_of_isIso _ (c.hom ≫ d.hom)))

/-- Let `X` be an ∞-operad with a map `p` to the trivial ∞-operad. Evaluation at `⟨1⟩` is a trivial
Kan fibration from the algebras over the trivial ∞-operad with values in `X` to the fiber of `p`
over `⟨1⟩`. -/
theorem IsInfinityOperad.exists_trivialKanFibrations_trivialAlgebras_fiber [X.Quasicategory]
    {p : X ⟶ nerve (WideSubcategory inert.{u})} (h : IsInfinityOperad (p ≫ trivialOperad)) :
    ∃ E : (algebraSubcomplex trivialOperad (p ≫ trivialOperad) : SSet.{u}) ⟶
        pullback p (SSet.const (nerveVertex ⟨FinitePointed.obj 1⟩) : (Δ[0] : SSet.{u}) ⟶ _),
      E ≫ pullback.fst _ _ = mapsOverInclusion trivialOperad (p ≫ trivialOperad) _ ≫
          HigherToposTheory.evalAtVertex (nerveVertex ⟨FinitePointed.obj 1⟩) X ∧
        trivialKanFibrations E := by
  obtain ⟨E, hE, hE'⟩ := h.exists_trivialKanFibrations_trivialAlgebras
  obtain ⟨e, he⟩ := exists_fiber_iso_of_isPullback (isPullback_comp_trivialOperad p)
    (x := nerveVertex ⟨FinitePointed.obj 1⟩) (s := ComposableArrows.mk₀ (FinitePointed.obj 1))
    (ComposableArrows.ext₀ rfl)
  rw [Category.comp_id] at he
  refine ⟨E ≫ e.inv, ?_, ?_⟩
  · refine Eq.trans ?_ hE
    exact (Category.assoc _ _ _).trans (congrArg (E ≫ ·) ((Iso.inv_comp_eq e).2 he.symm))
  · rw [HigherToposTheory.trivialKanFibrations_eq_rlp_monomorphisms] at hE' ⊢
    exact MorphismProperty.comp_mem _ _ _ hE' (MorphismProperty.rlp_of_isIso _ _)

end HigherAlgebra.Operad
