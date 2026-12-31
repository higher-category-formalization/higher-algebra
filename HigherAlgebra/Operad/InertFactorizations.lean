module

public import HigherAlgebra.FactorizationSystems.FinalFactorization
public import HigherAlgebra.Operad.InertEdge
public import HigherAlgebra.Quasicategory.OvercategoryBaseChange
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.InitialObjectUndercategory
import HigherAlgebra.Quasicategory.NerveCommaObject
import HigherToposTheory.Chapter2.CartesianOvercategories
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter5.LocallyCocartesianCriterion
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.CocartesianTriangleCancellation
import LeanFormalizations.Quasicategories.EquivalenceCoreKanFibration

/-!
# CoCartesian lifts over inert factorizations

Let p : O ⟶ N(Fin∗) and let f : C ⟶ O be a categorical fibration satisfying
condition (∗) of Higher Algebra 2.3.3.11. An inert edge of O with given
source in the image of f admits an f-coCartesian lift at that source.
The given lift in (∗) may initially have the wrong image. Compare the two
p-coCartesian lifts and lift the resulting equivalence to correct it.

The induced map on overcategories therefore restricts to a coCartesian
fibration over any family whose arrows project to inert edges in O.
The second-leg projection from factorizations with inert first leg gives
such a family by cancellation for inert edges.
-/

public section

open CategoryTheory Limits Opposite SSet HigherToposTheory
open HigherAlgebra.Quasicategory HigherAlgebra.FactorizationSystems
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open LeanFormalizations.Quasicategories (opEdgeMap_comp innerFibrations_iff_op_innerFibrations
  isCocartesianEdge_last_iff_long_of_isCocartesianEdge_first
  quasicategoryIsofibrations_iff_innerFibration_and_liftsEquivalenceEdges)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

open FinitePointed (IsInert)

/-- Condition (∗) of HA 2.3.3.11. Choose coCartesian lifts of all inert
arity maps so that their images under f are inert in O. -/
@[expose] def HasCompatibleInertLifts {C O : SSet.{u}}
    (p : O ⟶ FinitePointed.nerve.{u}) (f : C ⟶ O) : Prop :=
  ∀ (c : C _⦋0⦌) (M N : FinitePointed.{u}) (β : M ⟶ N),
    (f ≫ p).app (op ⦋0⦌) c = ComposableArrows.mk₀ M → FinitePointed.IsInert β →
    ∃ e : (Δ[1] : SSet.{u}) ⟶ C,
      stdSimplex.δ 1 ≫ e = SSet.const c ∧ e ≫ f ≫ p = nerveEdge β ∧
      IsCocartesianEdge (f ≫ p) e ∧ IsInertEdge p (e ≫ f)

private theorem cancelFirst {X Y : SSet.{u}} [Y.Quasicategory] (q : X ⟶ Y)
    [InnerFibration q] (s : (Δ[2] : SSet.{u}) ⟶ X)
    (h : IsCocartesianEdge q (stdSimplex.δ 2 ≫ s)) :
    IsCocartesianEdge q (stdSimplex.δ 0 ≫ s) ↔ IsCocartesianEdge q (stdSimplex.δ 1 ≫ s) := by
  simp only [isCocartesianEdge_iff_shared] at h ⊢
  exact isCocartesianEdge_last_iff_long_of_isCocartesianEdge_first q s h

/-- An inert pointed map is surjective. If the composite is also
inert, the second map has exactly one preimage at each ordinary output. -/
private theorem inertCancel {M N U : FinitePointed.{u}} (i : M ⟶ N) (g : N ⟶ U)
    (hi : IsInert i) (h : IsInert (i ≫ g)) : IsInert g := by
  intro u
  obtain ⟨x, hx, hx'⟩ := h u
  refine ⟨i.toFun x, hx, fun y hy ↦ ?_⟩
  cases y with
  | none =>
    rw [show g.toFun none = none from g.2] at hy
    contradiction
  | some y =>
    obtain ⟨a, ha, _⟩ := hi y
    have he : a = x := hx' a (show g.toFun (i.toFun a) = some u by rw [ha, hy])
    exact ha.symm.trans (congrArg i.toFun he)

private theorem inertEdgeOfMk {M N : FinitePointed.{u}} {i : M ⟶ N}
    {e : (Δ[1] : SSet.{u}) ⟶ FinitePointed.nerve.{u}}
    (he : SSet.yonedaEquiv e = ComposableArrows.mk₁ i)
    (h : ∃ (A B : FinitePointed.{u}) (j : A ⟶ B), e = nerveEdge j ∧ IsInert j) :
    IsInert i := by
  obtain ⟨A, B, j, rfl, hj⟩ := h
  erw [nerveEdge, Equiv.apply_symm_apply] at he
  have h' : Arrow.mk j = Arrow.mk i := ComposableArrows.arrowEquiv.symm.injective he
  cases h'
  exact hj

variable {C O : SSet.{u}} [O.Quasicategory] (p : O ⟶ FinitePointed.nerve.{u})

private theorem inertTriangle (s : (Δ[2] : SSet.{u}) ⟶ O)
    (hf : IsInertEdge p (stdSimplex.δ 2 ≫ s)) (hh : IsInertEdge p (stdSimplex.δ 1 ≫ s)) :
    IsInertEdge p (stdSimplex.δ 0 ≫ s) := by
  have : InnerFibration p := (innerFibration_nerve_iff_quasicategory _).2 inferInstance
  refine ⟨?_, (cancelFirst p s hf.2).2 hh.2⟩
  obtain ⟨M, N, U, i, g, h⟩ := ComposableArrows.mk₂_surjective (SSet.yonedaEquiv (s ≫ p))
  refine ⟨N, U, g, ?_, inertCancel i g (inertEdgeOfMk ?_ hf.1) (inertEdgeOfMk ?_ hh.1)⟩
  · apply SSet.yonedaEquiv.injective
    rw [Category.assoc, stdSimplex.yonedaEquiv_δ_comp, h, CategoryTheory.nerve.δ₀_mk₂_eq]
    erw [nerveEdge, Equiv.apply_symm_apply]
  · rw [Category.assoc, stdSimplex.yonedaEquiv_δ_comp, h, CategoryTheory.nerve.δ₂_mk₂_eq]
  · rw [Category.assoc, stdSimplex.yonedaEquiv_δ_comp, h, CategoryTheory.nerve.δ₁_mk₂_eq]

/-- Apply cancellation to the triangle encoded by an edge in the undercategory. -/
theorem isInertEdge_secondLegProjection (q : (Δ[0] : SSet.{u}) ⟶ O)
    (α : (simplicialOvercategory q) _⦋0⦌)
    (e : (Δ[1] : SSet.{u}) ⟶
      (leftFactorizations q (SSet.const α) {a | IsInertEdge p a} : SSet.{u})) :
    IsInertEdge p (e ≫ secondLegProjection q (SSet.const α) {a | IsInertEdge p a} ≫
      simplicialOvercategoryProjection q) := by
  let A := leftFactorizations q (SSet.const α) {a | IsInertEdge p a}
  let d := Edge.mk' (SSet.yonedaEquiv e)
  have hv (z : (A : SSet.{u}) _⦋0⦌) :
      IsInertEdge p (undercategoryArrow z.val ≫ simplicialOvercategoryProjection q) := by
    have hz : IsInertEdge p (firstLeg q (SSet.const α) z.val) :=
      (mem_fullSubcategory_obj_zero _ _).1 z.property
    rw [firstLeg, simplicialUndercategoryVertexEquiv_apply_val, ← Category.assoc] at hz
    exact hz
  obtain ⟨σ, h₂, h₁, h₀⟩ := exists_triangle_of_undercategoryEdge (d.map A.ι)
  have h := inertTriangle p (σ ≫ simplicialOvercategoryProjection q)
    (by rw [← Category.assoc, h₂]; exact hv _) (by rw [← Category.assoc, h₁]; exact hv _)
  rw [← Category.assoc, h₀, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp] at h
  simpa only [d, Edge.mk'_edge, Equiv.symm_apply_apply, Category.assoc] using h

private theorem compareLifts {s t : (Δ[1] : SSet.{u}) ⟶ O} (hs : IsCocartesianEdge p s)
    (ht : IsCocartesianEdge p t) (h : stdSimplex.δ 1 ≫ s = stdSimplex.δ 1 ≫ t)
    (hp : s ≫ p = t ≫ p) :
    ∃ σ : (Δ[2] : SSet.{u}) ⟶ O, stdSimplex.δ 2 ≫ σ = s ∧ stdSimplex.δ 1 ≫ σ = t ∧
      IsEquivalenceEdge (stdSimplex.δ 0 ≫ σ) := by
  have : InnerFibration p := (innerFibration_nerve_iff_quasicategory _).2 inferInstance
  obtain ⟨a, rfl⟩ := SSet.yonedaEquiv.symm.surjective s
  obtain ⟨b, rfl⟩ := SSet.yonedaEquiv.symm.surjective t
  rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm] at h
  let e : Edge (O.δ 1 a) (O.δ 0 b) := Edge.mk b (SSet.yonedaEquiv.symm.injective h).symm rfl
  rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp] at hp
  obtain ⟨k, hk, ⟨σ⟩, _⟩ := exists_invStruct_of_isCocartesianEdge (p := p) (Edge.mk' a) e
    hs ht (SSet.yonedaEquiv.symm.injective hp)
  refine ⟨SSet.yonedaEquiv.symm σ.simplex, σ.δ_two_yonedaEquiv_symm, σ.δ_one_yonedaEquiv_symm, ?_⟩
  rw [σ.δ_zero_yonedaEquiv_symm]
  apply (isIso_homMk_iff_nonempty_invStruct _).2
  rw [Equiv.apply_symm_apply]
  exact ⟨hk.some.ofEq rfl⟩

omit [O.Quasicategory] in
/-- Cancel the second functor by applying HTT 2.4.1.3 on opposites. -/
private theorem cancelBase (f : C ⟶ O) [InnerFibration f] {d : (Δ[1] : SSet.{u}) ⟶ C}
    (hc : IsCocartesianEdge (f ≫ p) d) (hi : IsCocartesianEdge p (d ≫ f)) :
    IsCocartesianEdge f d := by
  have : InnerFibration (opFunctor.map f) := (innerFibration_iff _).2
    ((innerFibrations_iff_op_innerFibrations f).1 (mem_innerFibrations f))
  refine isCartesianEdge_of_isCartesianEdge_comp (opFunctor.map f) (opFunctor.map p) _ ?_ ?_
  · rwa [← opEdgeMap_comp]
  · rwa [← CategoryTheory.Functor.map_comp]

/-- Lift the last equivalence in a comparison triangle, then fill the
inner horn. Its long edge has the prescribed image and original source. -/
private theorem correctImage (f : C ⟶ O) (hf : quasicategoryIsofibrations f)
    (d : (Δ[1] : SSet.{u}) ⟶ C) (hd : IsCocartesianEdge f d)
    (s : (Δ[2] : SSet.{u}) ⟶ O) (h₂ : stdSimplex.δ 2 ≫ s = d ≫ f)
    (h₀ : IsEquivalenceEdge (stdSimplex.δ 0 ≫ s)) :
    ∃ e : (Δ[1] : SSet.{u}) ⟶ C, stdSimplex.δ 1 ≫ e = stdSimplex.δ 1 ≫ d ∧
      e ≫ f = stdSimplex.δ 1 ≫ s ∧ IsCocartesianEdge f e := by
  obtain ⟨hi, hl⟩ :=
    (quasicategoryIsofibrations_iff_innerFibration_and_liftsEquivalenceEdges f).1 hf
  obtain ⟨k, hk, hkf, hki⟩ := hl (stdSimplex.δ 0 ≫ d) (stdSimplex.δ 0 ≫ s)
    (by
      rw [Category.assoc, ← h₂]
      exact stdSimplex.δ_comp_δ_assoc (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide) s)
    ((isIso_homMk_iff_nonempty_invStruct _).1 h₀)
  -- As in Localization.CocartesianFibration, glue the two edges of the inner horn.
  obtain ⟨a, ha₂, ha₀⟩ := horn₂₁.isPushout.exists_desc d k hk.symm
  have sq : CommSq a (horn 2 1).ι f s := by
    constructor
    apply horn₂₁.isPushout.hom_ext
    · rw [← Category.assoc, ha₂, ← Category.assoc, horn.ι_ι, h₂]
    · rw [← Category.assoc, ha₀, ← Category.assoc, horn.ι_ι, hkf]
  obtain ⟨l⟩ := ((mem_innerFibrations f _
    (innerHornInclusions.intro (1 : Fin 3) (by decide) (by decide))).sq_hasLift sq).exists_lift
  have hl₂ : stdSimplex.δ 2 ≫ l.l = d := by
    rw [← horn.ι_ι_assoc (1 : Fin 3) (2 : Fin 3) (by decide), l.fac_left, ha₂]
  have hl₀ : stdSimplex.δ 0 ≫ l.l = k := by
    rw [← horn.ι_ι_assoc (1 : Fin 3) (0 : Fin 3) (by decide), l.fac_left, ha₀]
  refine ⟨stdSimplex.δ 1 ≫ l.l, ?_, by rw [Category.assoc, l.fac_right],
    (cancelFirst f l.l (hl₂.symm ▸ hd)).1 ?_⟩
  · rw [← hl₂]
    exact (stdSimplex.δ_comp_δ_assoc (i := (1 : Fin 2)) (j := (1 : Fin 2)) (by decide) l.l).symm
  · rw [hl₀, isCocartesianEdge_iff_shared]
    exact LeanFormalizations.Quasicategories.isCocartesianEdge_of_invStruct _ _ hki

/-- Condition (∗) gives a lift whose image need only agree over the arity
nerve. Compare the two coCartesian edges there, then use the categorical
fibration to lift the triangle and obtain the specified image exactly. -/
theorem HasCompatibleInertLifts.liftInert (f : C ⟶ O) (hf : IsCategoricalFibration f)
    (hl : HasCompatibleInertLifts p f)
    (u : (Δ[0] : SSet.{u}) ⟶ C) (g : (Δ[1] : SSet.{u}) ⟶ O) (hg : IsInertEdge p g)
    (h : u ≫ f = stdSimplex.δ 1 ≫ g) :
    ∃ e : (Δ[1] : SSet.{u}) ⟶ C,
      stdSimplex.δ 1 ≫ e = u ∧ e ≫ f = g ∧ IsCocartesianEdge f e := by
  have : InnerFibration f := SimplicialMap.IsCategoricalFibration.innerFibration hf
  have hfi := categoricalFibrations_le_quasicategoryIsofibrations _
    ((SimplicialMap.isCategoricalFibration_iff_categoricalFibrations _).1 hf)
  obtain ⟨x, rfl⟩ := SSet.yonedaEquiv.symm.surjective u
  rw [SSet.yonedaEquiv_symm_zero] at h ⊢
  obtain ⟨⟨M, N, β, hb, hi⟩, hco⟩ := hg
  have hx : (f ≫ p).app (op ⦋0⦌) x = ComposableArrows.mk₀ M := by
    apply const_vertex_injective
    rw [← SSet.const_comp, ← Category.assoc, h, Category.assoc, hb, δ_one_nerveEdge]
    rfl
  obtain ⟨d, hd, hv, hc, hd'⟩ := hl x M N β hx hi
  obtain ⟨σ, h₂, h₁, h₀⟩ := compareLifts p hd'.2 hco
    (by rw [← Category.assoc, hd, h]) (by rw [Category.assoc, hv, hb])
  obtain ⟨e, he, he', hec⟩ := correctImage f hfi d (cancelBase p f hc hd'.2) σ h₂ h₀
  exact ⟨e, he.trans hd, he'.trans h₁, hec⟩

/-- Use a coCartesian lift of the edge between the sources of a square
to construct a coCartesian lift in the slice. Pull back to the test space. -/
theorem HasCompatibleInertLifts.sliceRestriction (f : C ⟶ O)
    (hf : IsCategoricalFibration f) (hl : HasCompatibleInertLifts p f)
    {A I : SSet.{u}} (x : I ⟶ C) (y : I ⟶ O) (w : x ≫ f = y)
    (t : A ⟶ simplicialOvercategory y)
    (ht : ∀ e : (Δ[1] : SSet.{u}) ⟶ A, IsInertEdge p (e ≫ t ≫ simplicialOvercategoryProjection y)) :
    IsCocartesianFibration (pullback.snd (overcategoryMap w) t) := by
  subst y
  rw [overcategoryMap_eq_postcomp]
  have : InnerFibration f := SimplicialMap.IsCategoricalFibration.innerFibration hf
  let F := simplicialOvercategoryPostcomp x f
  let π := simplicialOvercategoryProjection x
  let π' := simplicialOvercategoryProjection (x ≫ f)
  apply (isCocartesianFibration_iff_exists_isCocartesianEdge _).2
  refine ⟨inferInstance, fun e a ha ↦ ?_⟩
  let b := a ≫ pullback.fst F t
  have hb : b ≫ F = stdSimplex.δ 1 ≫ e ≫ t := by
    dsimp only [b]
    rw [Category.assoc, pullback.condition, ← Category.assoc, ha, Category.assoc]
  have hw : F ≫ π' = π ≫ f :=
    simplicialOvercategoryChange_projection x (𝟙 _) f (Category.id_comp _)
  obtain ⟨g, hg, hgf, hgc⟩ := hl.liftInert p f hf (b ≫ π) _ (ht e)
    (by rw [Category.assoc, ← hw, ← Category.assoc, hb, Category.assoc, Category.assoc])
  rw [isCocartesianEdge_iff_shared] at hgc
  obtain ⟨d, hd, hd', hdπ⟩ := exists_simplicialOvercategoryPostcomp_of_isCocartesianEdge x f
    b (e ≫ t) hgc hg (by rw [Category.assoc]; exact hgf) hb
  have hdc : IsCocartesianEdge F d := (isCocartesianEdge_iff_shared _ _).2
    (isCocartesianEdge_simplicialOvercategoryPostcomp_of_isCocartesianEdge
      x f d (by rw [hdπ]; exact hgc))
  refine ⟨pullback.lift d e hd', ?_, pullback.lift_snd _ _ _, ?_⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, hd]
    · rw [Category.assoc, pullback.lift_snd, ha]
  · apply isCocartesianEdge_of_isPullback (IsPullback.of_hasPullback _ _)
    rw [pullback.lift_fst]
    exact hdc

/-- Pulling the map of slices back to the inert factorizations of any
arrow into f(c) gives a coCartesian fibration. -/
theorem isCocartesianFibration_overInertFactorizations (f : C ⟶ O)
    (hf : IsCategoricalFibration f) (hl : HasCompatibleInertLifts p f)
    (c : C _⦋0⦌) (α : (simplicialOvercategory
      (SSet.const (f.app (op ⦋0⦌) c) : (Δ[0] : SSet.{u}) ⟶ O)) _⦋0⦌) :
    IsCocartesianFibration (pullback.snd
      (overcategoryMap (SSet.const_comp (X := (Δ[0] : SSet.{u})) c f))
      (secondLegProjection _ (SSet.const α) {e | IsInertEdge p e})) :=
  hl.sliceRestriction p f hf _ _ (SSet.const_comp c f) _ (isInertEdge_secondLegProjection p _ α)

end HigherAlgebra.Operad
