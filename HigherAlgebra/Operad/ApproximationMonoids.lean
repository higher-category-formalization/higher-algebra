module

public import HigherAlgebra.Operad.MonoidObjects
public import HigherToposTheory.Chapter5.LocallyCocartesianCriterion
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite

/-!
# Monoid objects for a specified approximation

In [HA 2.4.2.8](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=294), let
`i` be the first map of the chosen factorization and `q` the composite of the
second map with the projection to the pointed nerve. Only these two maps
occur in the product test. The weak approximation and factorization conditions
are hypotheses on its use. Independence of the chosen replacement is separate.

When the source is itself an operad and the first map is the identity, inert
lifts let us recover the existing operadic product test.
-/

open CategoryTheory MonoidalClosed Opposite SSet
open HigherToposTheory HigherAlgebra.Quasicategory
open LeanFormalizations.Quasicategories (opEdgeMap opEdgeMap_comp opEdgeMap_endpoint)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

open FinitePointed (ρ)

variable {X Y C : SSet.{u}}

/-- The product condition of HA 2.4.2.8. A discrete cone records an object
and all the chosen legs, also when the arity is zero. Local coCartesianity
is tested in the replacement and the limit is tested in the target. -/
@[expose] public def IsApproximationMonoid (i : X ⟶ Y) (q : Y ⟶ FinitePointed.nerve.{u})
    (M : X ⟶ C) : Prop :=
  ∀ (N : FinitePointed.{u}) (s : X _⦋0⦌),
    (i ≫ q).app (op ⦋0⦌) s = ComposableArrows.mk₀ N →
    ∀ c : simplicialLeftCone (nerve (Discrete (ULift.{u} (Fin N.arity)))) ⟶ X,
      simplicialLeftConePoint.app _ ≫ c = SSet.const s →
      (∀ j, IsLocallyCocartesianEdge q ((discreteConeLeg j ≫ c) ≫ i)) →
      (∀ j, discreteConeLeg j ≫ c ≫ i ≫ q = nerveEdge (ρ N j)) →
        IsLimitDiagram (c ≫ M)

/-- The full simplicial subset on the monoids for the chosen factorization. -/
@[expose] public noncomputable def approximationMonoidSubcomplex (i : X ⟶ Y)
    (q : Y ⟶ FinitePointed.nerve.{u}) (C : SSet.{u}) : ((ihom X).obj C).Subcomplex :=
  fullSubcategory _ fun F ↦
    IsApproximationMonoid i q ((functionSpaceVertexEquiv X C).symm (HomotopyCategory.objEquiv F))

/-- An inert projection admits a coCartesian lift at the source of the given edge.
Comparing the lifts in the opposite quasicategory upgrades local coCartesianity. -/
private theorem projection_cocartesian {X : SSet.{u}} [X.Quasicategory]
    {p : X ⟶ FinitePointed.nerve.{u}} (hp : IsInfinityOperad p)
    (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) (e : (Δ[1] : SSet.{u}) ⟶ X)
    (he : e ≫ p = nerveEdge (ρ N i)) (hl : IsLocallyCocartesianEdge p e) :
    IsCocartesianEdge p e := by
  obtain ⟨d, rfl⟩ : ∃ d, SSet.yonedaEquiv.symm (Edge.mk' d).edge = e :=
    SSet.yonedaEquiv.symm.surjective e
  have hd := (symm_edge_comp_eq_nerveEdge_iff (Edge.mk' d) _).1 he
  obtain ⟨_, c, hc⟩ := hp.1 N _ (ρ N i) (FinitePointed.isInert_ρ N i) _ hd.source
  have : InnerFibration p := (innerFibration_nerve_iff_quasicategory p).2 ‹_›
  have : InnerFibration (opFunctor.map p) :=
    (innerFibration_iff _).mpr
      ((LeanFormalizations.Quasicategories.innerFibrations_iff_op_innerFibrations _).mp
        (mem_innerFibrations _))
  have : FinitePointed.nerve.{u}.op.Quasicategory :=
    LeanFormalizations.Quasicategories.quasicategory_op
  rw [isLocallyCocartesianEdge_iff_op] at hl
  obtain ⟨t, h₀, h₁, ht⟩ := exists_triangle_of_isCartesianEdge (opFunctor.map p)
    (c := opEdgeMap (SSet.yonedaEquiv.symm c.edge))
    (e := opEdgeMap (SSet.yonedaEquiv.symm (Edge.mk' d).edge)) hc.2 (by
      rw [opEdgeMap_endpoint, opEdgeMap_endpoint]
      apply congrArg LeanFormalizations.Quasicategories.opVertexMap
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm]
      exact congrArg SSet.yonedaEquiv.symm (c.src_eq.trans (Edge.mk' d).src_eq.symm)) (by
      rw [← opEdgeMap_comp, ← opEdgeMap_comp, (symm_edge_comp_eq_nerveEdge_iff c _).2 hc.1, he])
  exact isCartesianEdge_of_isLocallyCartesianEdge_of_triangle (opFunctor.map p) hl t
    (by rw [h₀]; exact hc.2) h₁ ht

/-- For the identity replacement of an operad the two product tests coincide. -/
public theorem isApproximationMonoid_id_iff [X.Quasicategory]
    {p : X ⟶ FinitePointed.nerve.{u}} (hp : IsInfinityOperad p) (M : X ⟶ C) :
    IsApproximationMonoid (𝟙 X) p M ↔ IsOperadMonoid p M := by
  rw [isOperadMonoid_iff_projections]
  simp only [IsApproximationMonoid, Category.comp_id, Category.id_comp]
  constructor
  · intro h N s hs c hc hi he
    exact h N s hs c hc (fun j ↦ (hi j).2.isLocallyCocartesianEdge) he
  · intro h N s hs c hc hl he
    refine h N s hs c hc (fun j ↦ ?_) he
    have hj : (discreteConeLeg j ≫ c) ≫ p = nerveEdge (ρ N j) :=
      (Category.assoc _ _ _).trans (he j)
    exact ⟨⟨_, _, _, hj, FinitePointed.isInert_ρ N j⟩,
      projection_cocartesian hp N j _ hj (hl j)⟩

/-- The identity replacement gives the same full subcategory, including all
higher simplices between the monoids. -/
public theorem approximationMonoidSubcomplex_id [X.Quasicategory]
    {p : X ⟶ FinitePointed.nerve.{u}} (hp : IsInfinityOperad p) (C : SSet.{u}) :
    approximationMonoidSubcomplex (𝟙 X) p C = operadMonoidSubcomplex p C := by
  apply congrArg (fullSubcategory _)
  exact funext fun _ ↦ propext (isApproximationMonoid_id_iff hp _)

end HigherAlgebra.Operad
