module

public import HigherAlgebra.Operad.ApproximationMonoids
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
import HigherAlgebra.Fibrations.CocartesianEdgesOver
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter2.LocallyCartesianFibrations

/-!
# Restriction of monoid objects along an approximation

We construct the restriction functor of
[HA 2.4.2.11](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=295)
for a fixed factorization `X ⟶ Y ⟶ O` as in HA 2.3.3.6. The first lift clause gives
one locally coCartesian lift of each projection with inert image in `O`.
Comparing lifts over the projection interval gives inert images for all the
legs tested in HA 2.4.2.8. The equivalence assertion is separate.
-/

open CategoryTheory Limits MonoidalClosed Opposite SSet
open HigherToposTheory HigherAlgebra.Quasicategory
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

open FinitePointed (ρ)

variable {X Y O C : SSet.{u}} [O.Quasicategory] {p : O ⟶ FinitePointed.nerve.{u}}

/-- Compare two coCartesian lifts over the interval. As in
`isCocartesianEdge_comp_of_comp_eq`, the comparison remains invertible in `O`. -/
private theorem cocartesianImage_over_interval {P : SSet.{u}} {q : P ⟶ Δ[1]}
    [InnerFibration q] (F : P ⟶ O) {a d : (Δ[1] : SSet.{u}) ⟶ P}
    (hs : stdSimplex.δ 1 ≫ a = stdSimplex.δ 1 ≫ d) (hb : a ≫ q = d ≫ q)
    (ha : IsCocartesianEdge q a) (hd : IsCocartesianEdge q d)
    (hF : IsCocartesianEdge p (a ≫ F)) : IsCocartesianEdge p (d ≫ F) := by
  have : InnerFibration p := (innerFibration_nerve_iff_quasicategory p).2 ‹_›
  obtain ⟨a, rfl⟩ := SSet.yonedaEquiv.symm.surjective a
  obtain ⟨d, rfl⟩ := SSet.yonedaEquiv.symm.surjective d
  rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm] at hs
  rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp] at hb
  rw [SSet.yonedaEquiv_symm_comp] at hF ⊢
  let a' : Edge (P.δ 1 d) (P.δ 0 a) := Edge.mk a (SSet.yonedaEquiv.symm.injective hs) rfl
  obtain ⟨k, ⟨hk⟩, ⟨τ⟩, -⟩ := exists_invStruct_of_isCocartesianEdge a' (Edge.mk' d) ha hd
    (SSet.yonedaEquiv.symm.injective hb)
  have := (isIso_homMk_iff_nonempty_invStruct (k.map F)).2 ⟨hk.map F⟩
  exact (isCocartesianEdge_iff_of_compStruct (τ.map F) hF).1
    (isCocartesianEdge_of_isIso_homMk p (k.map F))

/-- Pull back both local lifts to the same interval, then project their comparison to `O`. -/
private theorem cocartesianImage_of_local_lifts {g : Y ⟶ O} (hg : IsCategoricalFibration g)
    {a d : (Δ[1] : SSet.{u}) ⟶ Y} (hs : stdSimplex.δ 1 ≫ a = stdSimplex.δ 1 ≫ d)
    (hb : a ≫ g ≫ p = d ≫ g ≫ p) (ha : IsLocallyCocartesianEdge (g ≫ p) a)
    (hd : IsLocallyCocartesianEdge (g ≫ p) d) (hga : IsCocartesianEdge p (a ≫ g)) :
    IsCocartesianEdge p (d ≫ g) := by
  have : InnerFibration g := hg.innerFibration
  have : Y.Quasicategory := quasicategory_of_innerFibration g
  have : InnerFibration (g ≫ p) := (innerFibration_nerve_iff_quasicategory _).2 ‹_›
  rw [← isCocartesianEdgeOver_id_iff, hb] at ha
  rw [← isCocartesianEdgeOver_id_iff] at hd
  obtain ⟨_, ha⟩ := ha
  obtain ⟨_, hd⟩ := hd
  let F := pullback.fst (g ≫ p) (d ≫ g ≫ p) ≫ g
  have h := cocartesianImage_over_interval (p := p) F (pullback.hom_ext
    (by rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst, hs])
    (by rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd]))
    (by rw [pullback.lift_snd, pullback.lift_snd]) ha hd
  simp only [F, pullback.lift_fst_assoc] at h
  exact h hga

variable (i : X ⟶ Y) {g : Y ⟶ O} (hg : IsCategoricalFibration g)
  (hlift : ∀ (y : Y _⦋0⦌) (N : FinitePointed.{u}),
    (g ≫ p).app (op ⦋0⦌) y = ComposableArrows.mk₀ N →
    ∀ j : ULift.{u} (Fin N.arity), ∃ a : (Δ[1] : SSet.{u}) ⟶ Y,
      stdSimplex.δ 1 ≫ a = SSet.const y ∧ a ≫ g ≫ p = nerveEdge (ρ N j) ∧
      IsLocallyCocartesianEdge (g ≫ p) a ∧ IsInertEdge p (a ≫ g))

include hg hlift in
/-- Restriction of an operadic monoid passes the product test for the chosen
replacement, using only the first lift clause of HA 2.3.3.6. -/
public theorem isApproximationMonoid_of_isOperadMonoid {M : O ⟶ C} (hM : IsOperadMonoid p M) :
    IsApproximationMonoid i (g ≫ p) ((i ≫ g) ≫ M) := by
  intro N s hs c hc hl he
  suffices IsLimitDiagram ((c ≫ i ≫ g) ≫ M) by
    exact (congrArg (fun t : simplicialLeftCone (nerve (Discrete (ULift.{u}
      (Fin N.arity)))) ⟶ C ↦ IsLimitDiagram t) (Category.assoc c (i ≫ g) M)).mp this
  refine isOperadMonoid_iff_projections.mp hM N ((i ≫ g).app (op ⦋0⦌) s) hs
    (c ≫ i ≫ g) ?_ (fun j ↦ ?_) (fun j ↦ ?_)
  · rw [← Category.assoc, hc, SSet.const_comp]
  · obtain ⟨a, ha, hb, hloc, hi⟩ := hlift (i.app (op ⦋0⦌) s) N hs j
    have hj : ((discreteConeLeg j ≫ c) ≫ i) ≫ g ≫ p = nerveEdge (ρ N j) := by
      rw [Category.assoc, Category.assoc, he]
    rw [← Category.assoc, ← Category.assoc]
    refine ⟨⟨_, _, _, (Category.assoc _ _ _).trans hj, FinitePointed.isInert_ρ N j⟩,
      cocartesianImage_of_local_lifts hg ?_ (hb.trans hj.symm) hloc (hl j) hi.2⟩
    rw [ha, ← Category.assoc, ← Category.assoc, δ_one_discreteConeLeg, hc, SSet.const_comp]
  · rw [Category.assoc, Category.assoc, he]

/-- Restrict the whole full subcategory of monoids along the chosen factorization. -/
@[expose] public noncomputable def approximationMonoidRestriction (C : SSet.{u}) :
    (operadMonoidSubcomplex p C : SSet.{u}) ⟶
      (approximationMonoidSubcomplex i (g ≫ p) C : SSet.{u}) :=
  Subcomplex.lift ((operadMonoidSubcomplex p C).ι ≫ (pre (i ≫ g)).app C)
    (range_le_fullSubcategory_of_vertices (fun F ↦ IsApproximationMonoid i (g ≫ p)
      ((functionSpaceVertexEquiv X C).symm (HomotopyCategory.objEquiv F))) _ fun v ↦ by
      have hv := (mem_operadMonoidSubcomplex_zero p v.val).1 v.property
      change IsApproximationMonoid i (g ≫ p) ((functionSpaceVertexEquiv X C).symm
        (((pre (i ≫ g)).app C).app (op ⦋0⦌) v.val))
      obtain ⟨M, he⟩ := (functionSpaceVertexEquiv O C).surjective v.val
      rw [← he, functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply]
      rw [← he, Equiv.symm_apply_apply] at hv
      exact isApproximationMonoid_of_isOperadMonoid i hg hlift hv)

/-- Restriction strictly commutes with precomposition on the ambient functor categories. -/
public theorem approximationMonoidRestriction_ι (C : SSet.{u}) :
    approximationMonoidRestriction i hg hlift C ≫ (approximationMonoidSubcomplex i (g ≫ p) C).ι =
      (operadMonoidSubcomplex p C).ι ≫ (pre (i ≫ g)).app C :=
  Subcomplex.lift_ι _ _

end HigherAlgebra.Operad
