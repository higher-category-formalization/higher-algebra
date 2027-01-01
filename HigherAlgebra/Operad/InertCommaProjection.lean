module

public import HigherAlgebra.Fibrations.LocallyCocartesianComposition
public import HigherAlgebra.Operad.ApproximationCofinality
public import HigherAlgebra.Operad.TrivialOperad
import HigherAlgebra.Quasicategory.FullSubcategory
import HigherAlgebra.Quasicategory.InitialObjectUndercategory
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
-- Reuse cancellation in a triangle and the criterion for an inert nerve edge.
import all HigherAlgebra.Operad.InertFactorizations
-- Identify the two definitions of the join comparison on standard simplices.
import all HigherToposTheory.Chapter1.SimplicialJoin

/-!
# Projection from the inert comma category

In the proof of [HA 2.4.2.11, p. 296](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=296),
consider the full subcategory of pairs `(b, α)` with `α : x ⟶ f(b)` inert. Each edge projects
to the third side of a triangle whose two sides out of `x` are inert. Cancellation shows that
the third side is inert, so the arity map factors through the trivial ∞-operad.

Conversely, an edge in `E` with inert image in `O` lifts from a prescribed pair over its source.
The undercategory projection is a left fibration, and composition of inert edges keeps the
target in the full subcategory. If the edge is locally coCartesian over the arity nerve, so
is its lift.
-/

@[expose] public section

open CategoryTheory Limits Opposite SSet HigherToposTheory
open HigherAlgebra.Quasicategory
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

variable {E O : SSet.{u}} [O.Quasicategory] (p : O ⟶ FinitePointed.nerve.{u}) (f : E ⟶ O)
  (x : (Δ[0] : SSet.{u}) ⟶ O)

/-- The projection to the target of the comma diagram sends each edge to an inert edge. -/
theorem isInertEdge_inertCommaProjection
    (e : (Δ[1] : SSet.{u}) ⟶ (inertCommaSubcomplex p f x : SSet.{u})) :
    IsInertEdge p (e ≫ (inertCommaSubcomplex p f x).ι ≫
      pullback.fst f (simplicialUndercategoryProjection x) ≫ f) := by
  obtain ⟨c, rfl⟩ : ∃ c, x = SSet.const c :=
    ⟨SSet.yonedaEquiv x, by rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]⟩
  let A := inertCommaSubcomplex p f (SSet.const c)
  let π := pullback.snd f (simplicialUndercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ O))
  have hv (z : (A : SSet.{u}) _⦋0⦌) :
      IsInertEdge p (undercategoryArrow (π.app (op ⦋0⦌) z.val)) := by
    unfold undercategoryArrow
    rw [← simplicialUndercategoryVertexEquiv_apply_val]
    exact (mem_fullSubcategory_obj_zero _ _).1 z.property
  let d := Edge.mk' (SSet.yonedaEquiv e)
  obtain ⟨σ, h₂, h₁, h₀⟩ := exists_triangle_of_undercategoryEdge (d.map (A.ι ≫ π))
  have h := inertTriangle p σ (by rw [h₂]; exact hv _) (by rw [h₁]; exact hv _)
  rw [h₀, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp] at h
  rw [pullback.condition]
  simpa only [d, Edge.mk'_edge, Equiv.symm_apply_apply, Category.assoc] using h

/-- Converse to `exists_isInert_of_range_le`. Lift a simplex to the wide subcategory
of inert maps by checking the edge between each pair of comparable vertices. -/
theorem range_le_trivialOperad_of_edges {X : SSet.{u}} (r : X ⟶ FinitePointed.nerve.{u})
    (h : ∀ e : (Δ[1] : SSet.{u}) ⟶ X, ∃ (M N : FinitePointed.{u}) (g : M ⟶ N),
      e ≫ r = nerveEdge g ∧ FinitePointed.IsInert g) :
    Subcomplex.range r ≤ Subcomplex.range trivialOperad := by
  rintro ⟨⟨n⟩⟩ _ ⟨y, rfl⟩
  let s : ComposableArrows FinitePointed.{u} n := r.app (op ⦋n⦌) y
  have hs {i j : Fin (n + 1)} (a : i ⟶ j) : FinitePointed.IsInert (s.map a) := by
    let b := SimplexCategory.mkOfLe i j (leOfHom a)
    refine inertEdgeOfMk ?_ (h (stdSimplex.map b ≫ SSet.yonedaEquiv.symm y))
    rw [Category.assoc, ← SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply]
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  let t : ComposableArrows (WideSubcategory FinitePointed.inert.{u}) n :=
    { obj := fun i ↦ ⟨s.obj i⟩
      map := fun a ↦ ⟨s.map a, hs a⟩
      map_id := fun i ↦ WideSubcategory.hom_ext _ (s.map_id i)
      map_comp := fun a b ↦ WideSubcategory.hom_ext _ (s.map_comp a b) }
  exact ⟨t, rfl⟩

/-- The arity map on the inert comma category factors through the trivial ∞-operad. -/
theorem range_inertCommaProjection :
    Subcomplex.range ((inertCommaSubcomplex p f x).ι ≫
      pullback.fst f (simplicialUndercategoryProjection x) ≫ f ≫ p) ≤
        Subcomplex.range trivialOperad := by
  apply range_le_trivialOperad_of_edges
  intro e
  simpa only [Category.assoc] using (isInertEdge_inertCommaProjection p f x e).1

/-- In the triangle of a comma edge, an inert first side and an inert second side
give an inert composite. -/
private theorem inertComposite (s : (Δ[2] : SSet.{u}) ⟶ O)
    (hf : IsInertEdge p (stdSimplex.δ 2 ≫ s)) (hg : IsInertEdge p (stdSimplex.δ 0 ≫ s)) :
    IsInertEdge p (stdSimplex.δ 1 ≫ s) := by
  have : InnerFibration p := (innerFibration_nerve_iff_quasicategory _).2 inferInstance
  refine ⟨?_, (cancelFirst p s hf.2).1 hg.2⟩
  obtain ⟨M, N, U, i, g, h⟩ := ComposableArrows.mk₂_surjective (SSet.yonedaEquiv (s ≫ p))
  refine ⟨M, U, i ≫ g, ?_, MorphismProperty.comp_mem FinitePointed.inert i g
    (inertEdgeOfMk ?_ hf.1) (inertEdgeOfMk ?_ hg.1)⟩
  · apply SSet.yonedaEquiv.injective
    rw [Category.assoc, stdSimplex.yonedaEquiv_δ_comp, h, CategoryTheory.nerve.δ₁_mk₂_eq]
    erw [nerveEdge, Equiv.apply_symm_apply]
  · rw [Category.assoc, stdSimplex.yonedaEquiv_δ_comp, h, CategoryTheory.nerve.δ₂_mk₂_eq]
  · rw [Category.assoc, stdSimplex.yonedaEquiv_δ_comp, h, CategoryTheory.nerve.δ₀_mk₂_eq]

/-- An edge with inert image in `O` carries an inert source pair to an inert target pair. -/
private theorem inertTarget (a : O _⦋0⦌)
    {b c : (pullback f (simplicialUndercategoryProjection
      (SSet.const a : (Δ[0] : SSet.{u}) ⟶ O))) _⦋0⦌}
    (e : Edge b c)
    (hb : b ∈ (inertCommaSubcomplex p f (SSet.const a)).obj (op ⦋0⦌))
    (he : IsInertEdge p (SSet.yonedaEquiv.symm e.edge ≫ pullback.fst f _ ≫ f)) :
    c ∈ (inertCommaSubcomplex p f (SSet.const a)).obj (op ⦋0⦌) := by
  let π := simplicialUndercategoryProjection (SSet.const a : (Δ[0] : SSet.{u}) ⟶ O)
  have mem (z : (pullback f π) _⦋0⦌) :
      z ∈ (inertCommaSubcomplex p f (SSet.const a)).obj (op ⦋0⦌) ↔
      IsInertEdge p (undercategoryArrow ((pullback.snd f π).app (op ⦋0⦌) z)) := by
    unfold inertCommaSubcomplex
    rw [mem_fullSubcategory_obj_zero]
    dsimp only
    rw [simplicialUndercategoryVertexEquiv_apply_val]
    rfl
  obtain ⟨σ, h₂, h₁, h₀⟩ := exists_triangle_of_undercategoryEdge (e.map (pullback.snd f π))
  apply (mem c).mpr
  rw [← h₁]
  refine inertComposite p σ (h₂.symm ▸ (mem b).mp hb) ?_
  rw [h₀, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc]
  exact (congrArg (fun t ↦ IsInertEdge p (SSet.yonedaEquiv.symm e.edge ≫ t))
    (pullback.condition (f := f) (g := π))).mp he

/-- Lift an edge with inert image along the undercategory projection and restrict
the resulting comma edge to the full subcategory of inert arrows. -/
private theorem exists_inertComma_lift
    (b : (Δ[0] : SSet.{u}) ⟶ (inertCommaSubcomplex p f x : SSet.{u}))
    (e : (Δ[1] : SSet.{u}) ⟶ E)
    (hs : stdSimplex.δ 1 ≫ e = b ≫ (inertCommaSubcomplex p f x).ι ≫
      pullback.fst f (simplicialUndercategoryProjection x))
    (he : IsInertEdge p (e ≫ f)) :
    ∃ l : (Δ[1] : SSet.{u}) ⟶ (inertCommaSubcomplex p f x : SSet.{u}),
      stdSimplex.δ 1 ≫ l = b ∧
      l ≫ (inertCommaSubcomplex p f x).ι ≫ pullback.fst f (simplicialUndercategoryProjection x)
        = e := by
  obtain ⟨a, rfl⟩ : ∃ a, x = SSet.const a :=
    ⟨_, (SSet.yonedaEquiv.symm_apply_apply x).symm.trans (SSet.yonedaEquiv_symm_zero _)⟩
  let x := (SSet.const a : (Δ[0] : SSet.{u}) ⟶ O)
  let π := simplicialUndercategoryProjection x
  let A := inertCommaSubcomplex p f x
  have sq : CommSq (b ≫ A.ι ≫ pullback.snd f π) (stdSimplex.δ 1) π (e ≫ f) := by
    constructor
    rw [Category.assoc, Category.assoc, ← pullback.condition,
      ← Category.assoc (stdSimplex.δ 1) e f, hs]
    simp only [Category.assoc]
    rfl
  have := (isLeftAnodyne_stdSimplex_δ_one _
    (isLeftFibration_simplicialUndercategoryProjection x)).sq_hasLift sq
  let d := pullback.lift e sq.lift sq.fac_right.symm
  have hd : stdSimplex.δ 1 ≫ d = b ≫ A.ι := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, hs, Category.assoc]
    · rw [Category.assoc, pullback.lift_snd, sq.fac_left, Category.assoc]
  let g := Edge.mk' (SSet.yonedaEquiv d)
  have src : _ ∈ A.obj (op ⦋0⦌) := (SSet.yonedaEquiv b).property
  have hs' : (pullback f π).δ 1 (SSet.yonedaEquiv d) ∈ A.obj (op ⦋0⦌) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, hd, SSet.yonedaEquiv_comp]
    exact src
  have ht := inertTarget p f a g hs' (by
    rw [Edge.mk'_edge, Equiv.symm_apply_apply, ← Category.assoc, pullback.lift_fst]
    exact he)
  obtain ⟨l, hl⟩ := exists_fullSubcategory_edge
    (x := (⟨_, hs'⟩ : (A : SSet.{u}) _⦋0⦌)) (y := ⟨_, ht⟩) g
  have h : SSet.yonedaEquiv.symm l.edge ≫ A.ι = d := by
    apply SSet.yonedaEquiv.injective
    exact (SSet.yonedaEquiv_comp _ A.ι).trans
      ((congrArg (A.ι.app (op ⦋1⦌)) (SSet.yonedaEquiv.apply_symm_apply l.edge)).trans
        (congrArg Edge.edge hl))
  refine ⟨SSet.yonedaEquiv.symm l.edge, ?_, ?_⟩
  · exact (cancel_mono A.ι).mp ((Category.assoc _ _ _).trans
      ((congrArg (stdSimplex.δ 1 ≫ ·) h).trans hd))
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ pullback.fst f π) h).trans (pullback.lift_fst _ _ _))

/-- Forget the inert arrow `x ⟶ f(b)` and retain the object `b` of `E`. -/
noncomputable abbrev inertCommaForget : (inertCommaSubcomplex p f x : SSet.{u}) ⟶ E :=
  (inertCommaSubcomplex p f x).ι ≫ pullback.fst f (simplicialUndercategoryProjection x)

/-- A locally coCartesian edge over the arity nerve whose image under `f` is inert
has a locally coCartesian lift from any given object of the inert comma category
lying over its source. -/
theorem exists_localComma_lift
    (b : (inertCommaSubcomplex p f x : SSet.{u}) _⦋0⦌)
    (e : (Δ[1] : SSet.{u}) ⟶ E)
    (hs : stdSimplex.δ 1 ≫ e = SSet.const ((inertCommaForget p f x).app (op ⦋0⦌) b))
    (he : IsInertEdge p (e ≫ f)) (hc : IsLocallyCocartesianEdge (f ≫ p) e) :
    ∃ l : (Δ[1] : SSet.{u}) ⟶ (inertCommaSubcomplex p f x : SSet.{u}),
      stdSimplex.δ 1 ≫ l = SSet.const b ∧ l ≫ inertCommaForget p f x = e ∧
      IsLocallyCocartesianEdge (inertCommaForget p f x ≫ f ≫ p) l := by
  obtain ⟨l, hl, hl'⟩ := exists_inertComma_lift p f x (SSet.const b) e
    (hs.trans (SSet.const_comp b (inertCommaForget p f x)).symm) he
  refine ⟨l, hl, hl', ?_⟩
  let π := simplicialUndercategoryProjection x
  have hp := (isLeftFibration_iff_leftFibrations π).mp
    (isLeftFibration_simplicialUndercategoryProjection x)
  have hp' := LeanFormalizations.Quasicategories.leftFibrations.pullback_fst f π hp
  unfold inertCommaForget
  rw [Category.assoc]
  apply isLocallyCocartesianEdge_comp _ _ _ (isCocartesianEdge_fullSubcategory_ι _)
  apply isLocallyCocartesianEdge_comp _ _ _ ((isCocartesianEdge_iff_shared _ _).mpr
    (LeanFormalizations.Quasicategories.isCocartesianEdge_of_leftFibrations _ hp' _))
  exact (congrArg (IsLocallyCocartesianEdge (f ≫ p))
    ((Category.assoc l (inertCommaSubcomplex p f x).ι (pullback.fst f π)).trans hl')).mpr hc

end HigherAlgebra.Operad
