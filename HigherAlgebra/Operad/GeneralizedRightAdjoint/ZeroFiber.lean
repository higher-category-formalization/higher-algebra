module

public import HigherAlgebra.MarkedSimplicialSet.ConstantObject
public import HigherAlgebra.Operad.NaturalPreoperad
public import HigherAlgebra.Quasicategory.NerveFiber
public import HigherToposTheory.Chapter3.AbsoluteMarkedEquivalences
import HigherAlgebra.Fibrations.EdgeHomotopies
import HigherAlgebra.FinitePointed.Zero
import HigherAlgebra.MarkedSimplicialSet.MarkedHomotopy
import HigherAlgebra.Operad.AlgebraCore
import HigherAlgebra.Operad.BifunctorEdges
import HigherAlgebra.Quasicategory.ProductEdges
-- The homotopy `zeroHomotopy` from the identity of `N(Fin∗)` to the constant map at `⟨0⟩` and its
-- properties are private in this file.
import all HigherAlgebra.Operad.Generalized.ObjectsOverZero

/-!
# The fiber over `⟨0⟩` and inert edges

Let `q : X ⟶ N(Fin∗)` be an ∞-category over `N(Fin∗)` in which inert morphisms have coCartesian
lifts. Every object of `Fin∗` has exactly one morphism to `⟨0⟩`, and it is inert. So every object
`x` of `X` has a coCartesian edge to an object of the fiber over `⟨0⟩`. These edges form a homotopy
from the identity of `X` to a map `X ⟶ X` with values in the fiber.

We mark the inert edges of `X`. Then the homotopy is marked. It follows that the inclusion of the
fiber over `⟨0⟩` is a weak equivalence of marked simplicial sets
(`HasInertLifts.absoluteCartesianEquivalences_fiberι`). The marked edges of a fiber are the
invertible edges (`mem_marked_fiberObj_naturalPreoperad_iff`).
-/

public section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra.MarkedOver HigherAlgebra.Quasicategory
open Limits MonoidalCategory Opposite SSet
open HigherToposTheory (IsCocartesianEdge nerveEdge nerveVertex)
open HigherToposTheory.MarkedSSet (absoluteCartesianEquivalences isMarkedTensorHom_flat_sharp_iff)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

variable {X : SSet.{u}} [X.Quasicategory] {q : X ⟶ FinitePointed.nerve.{u}}

/-- An edge of a fiber of `q` is marked in the marked simplicial set of `q` if and only if it is
invertible. -/
theorem mem_marked_fiberObj_naturalPreoperad_iff (N : FinitePointed.{u})
    (t : (Δ[1] : SSet.{u}) ⟶ (fiberObj (ComposableArrows.mk₀ N) (naturalPreoperad q)).obj) :
    t ∈ (fiberObj (ComposableArrows.mk₀ N) (naturalPreoperad q)).marked ↔
      Nonempty (Edge.mk' (SSet.yonedaEquiv t)).InvStruct := by
  have e : SSet.yonedaEquiv.symm ((nerveFiberι q N).app (op ⦋1⦌) (SSet.yonedaEquiv t)) =
      t ≫ nerveFiberι q N := (Equiv.symm_apply_eq _).2 (SSet.yonedaEquiv_comp _ _).symm
  refine (Set.ext_iff.1 (marked_naturalPreoperad q) _).trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact nonempty_invStruct_of_nerveFiber_edge (p := q) (Edge.mk' (SSet.yonedaEquiv t))
      (e.symm ▸ h.2)
  · exact (congrArg (IsInertEdge q) e).mp
      (isInertEdge_of_invStruct (e := (Edge.mk' (SSet.yonedaEquiv t)).map (nerveFiberι q N)) q
        (h.map fun J ↦ J.map (nerveFiberι q N)))

omit [X.Quasicategory] in
private theorem lift_const_one {K : SSet.{u}} (a : K ⟶ X) :
    lift a (SSet.const (stdSimplex.obj₀Equiv.symm 1)) = a ≫ ι₁ := by
  rw [ι₁, comp_lift, Category.comp_id, SSet.comp_const]

/-- The homotopy from the identity of `X` to a map with values over `⟨0⟩`. It lies over the homotopy
on `N(Fin∗)` and sends pairs of an inert edge and an arbitrary edge to inert edges. -/
private theorem HasInertLifts.exists_homotopy (hq : HasInertLifts q) :
    ∃ c : X ⊗ Δ[1] ⟶ X, ι₀ ≫ c = 𝟙 X ∧ c ≫ q = q ▷ _ ≫ FinitePointed.zeroHomotopy ∧
      ∀ a, IsInertEdge q a → ∀ t : (Δ[1] : SSet.{u}) ⟶ Δ[1], IsInertEdge q (lift a t ≫ c) := by
  have : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  have hx (x : X _⦋0⦌) : lift (SSet.const x) (𝟙 _) ≫ q ▷ _ ≫ FinitePointed.zeroHomotopy =
      nerveEdge (FinitePointed.toZero (nerveEquiv (q.app _ x))) := by
    rw [lift_whiskerRight_assoc, SSet.const_comp, ← FinitePointed.lift_zeroHomotopy]
    congr 3
    exact ComposableArrows.ext₀ rfl
  have h₀ {n} (z : ((⊥ : X.Subcomplex) : SSet.{u}).obj n) : False := z.2
  obtain ⟨c, hc₀, -, hc, hc'⟩ := Fibrations.exists_cocartesian_homotopy (p := q) ⊥ (𝟙 X)
    ⟨fun _ ↦ ↾fun z ↦ (h₀ z.1).elim, fun _ _ _ ↦ by ext z; exact (h₀ z.1).elim⟩
    (q ▷ _ ≫ FinitePointed.zeroHomotopy) (by ext _ z; exact (h₀ z).elim)
    (by rw [ι₀_comp_assoc, FinitePointed.ι₀_zeroHomotopy, Category.comp_id, Category.id_comp])
    (by ext _ z; exact (h₀ z.1).elim) (fun z ↦ (h₀ z).elim) fun x _ ↦ by
      obtain ⟨y, e, he, he'⟩ := hq _ _ _ (FinitePointed.isInert_toZero (nerveEquiv (q.app _ x))) x
        (ComposableArrows.ext₀ rfl)
      refine ⟨SSet.yonedaEquiv.symm e.edge, ?_,
        ((symm_edge_comp_eq_nerveEdge_iff _ _).2 he).trans (hx x).symm, he'⟩
      have h := congrArg SSet.yonedaEquiv e.δ_one_yonedaEquiv_symm
      rw [Equiv.apply_symm_apply] at h
      refine Eq.trans ?_ h
      rw [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const]
  have hv (x : X _⦋0⦌) : IsInertEdge q (lift (SSet.const x) (𝟙 _) ≫ c) :=
    ⟨⟨_, _, _, by rw [Category.assoc, hc, hx], FinitePointed.isInert_toZero _⟩, hc' x⟩
  have hv' (x : X _⦋0⦌) (t : (Δ[1] : SSet.{u}) ⟶ Δ[1]) :
      IsInertEdge q (lift (SSet.const x) t ≫ c) := by
    refine (marked_naturalPreoperad q).le ((isMarkedTensorHom_flat_sharp_iff X
      (naturalPreoperad q).obj.left c).2 (fun x ↦ (marked_naturalPreoperad q).ge (hv x)) ?_ trivial)
    exact ⟨x, (lift_fst _ _).symm⟩
  have h₀ (a : (Δ[1] : SSet.{u}) ⟶ X) :
      lift a (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ c = a := by
    have h : lift a (SSet.const (stdSimplex.obj₀Equiv.symm 0)) = a ≫ ι₀ := by
      rw [ι₀, comp_lift, Category.comp_id, SSet.comp_const]
    rw [h, Category.assoc, hc₀, Category.comp_id]
  refine ⟨c, hc₀, hc, fun a ha t ↦ isInertEdge_lift_comp c a t ?_ (hv' _ t)⟩
  obtain ⟨j, hj⟩ := stdSimplex.obj₀Equiv.symm.surjective
    ((Δ[1] : SSet.{u}).δ 1 (SSet.yonedaEquiv t))
  rw [← hj]
  fin_cases j
  · exact (h₀ a).symm ▸ ha
  -- The edge `(a, 01)` is a composite of `a` and a vertical edge, and also of a vertical edge and
  -- the edge in question.
  have hδ (i j : Fin 2) (h : stdSimplex.δ i = SSet.const (stdSimplex.obj₀Equiv.symm j)) :
      (Δ[1] : SSet.{u}).δ i (SSet.yonedaEquiv (𝟙 _)) = stdSimplex.obj₀Equiv.symm j := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Category.comp_id, h,
      SSet.yonedaEquiv_symm_zero]
  have h₁ : IsInertEdge q (lift a (𝟙 _) ≫ c) := by
    refine isInertEdge_lift_comp c a (𝟙 _) ?_ (hv _)
    rw [hδ 1 0 stdSimplex.δ_one_eq_const, h₀]
    exact ha
  refine ⟨?_, ?_⟩
  · change (lift a (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ c) ≫ q ∈ inertEdges
    rw [lift_const_one, Category.assoc, Category.assoc, hc, ι₁_comp_assoc,
      FinitePointed.ι₁_zeroHomotopy, SSet.comp_const, SSet.comp_const]
    exact const_mem_inertEdges _
  · have h := isCocartesianEdge_lift_const_iff (p := q) c (Edge.mk' (SSet.yonedaEquiv a))
      (Edge.mk' (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))) (by
        rw [Edge.mk'_edge, Equiv.symm_apply_apply]
        exact hc' _)
    rw [Edge.mk'_edge, Edge.mk'_edge, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      hδ 0 1 stdSimplex.δ_zero_eq_const] at h
    exact h.2 h₁.2

/-- The object `⟨0⟩` of the nerve of the category of finite pointed sets. -/
abbrev vertexZero : FinitePointed.nerve.{u} _⦋0⦌ :=
  ComposableArrows.mk₀ (FinitePointed.obj 0)

/-- Suppose that inert morphisms have coCartesian lifts in `X`. Then the inclusion of the fiber over
`⟨0⟩` into `X` is a weak equivalence of marked simplicial sets, where the inert edges of `X` are
marked. -/
theorem HasInertLifts.absoluteCartesianEquivalences_fiberι (hq : HasInertLifts q) :
    absoluteCartesianEquivalences
      ((naturalPreoperad q).obj.left.comapHom (fiberι vertexZero (naturalPreoperad q))) := by
  let P := naturalPreoperad q
  let i : (fiberObj vertexZero P).obj ⟶ X := fiberι vertexZero P
  have : Mono i := inferInstanceAs (Mono (fiberι vertexZero P))
  obtain ⟨c, hc₀, hc, hm⟩ := hq.exists_homotopy
  have hm (a) (ha : a ∈ P.obj.left.marked) (t : (Δ[1] : SSet.{u}) ⟶ Δ[1]) :
      lift a t ≫ c ∈ P.obj.left.marked :=
    (marked_naturalPreoperad q).ge (hm a ((marked_naturalPreoperad q).le ha) t)
  -- the retraction onto the fiber
  let r : P.obj.left ⟶ fiberObj vertexZero P := fiberLiftHom P
    ⟨ι₁ ≫ c, fun {a} ha ↦ by
      refine (congrArg (· ∈ P.obj.left.marked) ?_).mp
        (hm a ha (SSet.const (stdSimplex.obj₀Equiv.symm 1)))
      exact (congrArg (· ≫ c) (lift_const_one (X := X) a)).trans (Category.assoc _ _ _)⟩ (by
      change (ι₁ ≫ c) ≫ q = _
      rw [Category.assoc, hc, ι₁_comp_assoc, FinitePointed.ι₁_zeroHomotopy, SSet.comp_const]
      rfl)
  have hr : r.hom ≫ i = ι₁ ≫ c := fiberLiftHom_comp_fiberι P _ _
  -- the homotopy on the fiber
  have hk : (i ▷ _ ≫ c) ≫ P.obj.hom.hom = SSet.const vertexZero := by
    change (i ▷ _ ≫ c) ≫ q = _
    have h : i ▷ (Δ[1] : SSet.{u}) ≫ q ▷ _ = lift (SSet.const vertexZero) (snd _ _) := by
      rw [← comp_whiskerRight, show i ≫ q = _ from fiberι_comp vertexZero P]
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    rw [Category.assoc, hc, reassoc_of% h]
    exact FinitePointed.lift_const_snd_zeroHomotopy _
  have hki : fiberLift P _ hk ≫ i = i ▷ _ ≫ c := fiberLift_comp_fiberι P _ hk
  refine absoluteCartesianEquivalences_of_markedHomotopy _ r (fiberLift P _ hk) ?_ ?_ ?_ c hc₀
    hr.symm hm
  · rw [← cancel_mono i, Category.assoc, hki, ι₀_comp_assoc, hc₀]
    rfl
  · rw [← cancel_mono i, Category.assoc, hki, ι₁_comp_assoc, ← hr]
    rfl
  · intro a ha t
    change (lift a t ≫ fiberLift P _ hk) ≫ i ∈ P.obj.left.marked
    have h : lift a t ≫ i ▷ _ = lift (a ≫ i) t := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [Category.assoc, hki, reassoc_of% h]
    exact hm _ ha t

end HigherAlgebra.Operad
