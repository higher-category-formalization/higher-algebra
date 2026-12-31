module

public import HigherAlgebra.Operad.InertCones
public import HigherAlgebra.Operad.OperadFibration
-- Use the cone of a direct sum with its prescribed cone point.
import all HigherAlgebra.Operad.InertCones
import HigherAlgebra.MarkedSimplicialSet.LocalFibrations
import HigherAlgebra.Operad.NaturalPreoperad
import HigherToposTheory.Chapter2.InnerFibrationsJoyal

/-!
# Relative limits over a given inert decomposition

For HA 3.2.2.1, lift an inert decomposition with prescribed components.
The object part of the Segal condition supplies the lift, and the mapping
space part in the two operads makes it a relative limit.
-/

open CategoryTheory Limits Opposite SSet
open HigherAlgebra.MarkedOver HigherAlgebra.Quasicategory
open HigherToposTheory (simplicialLeftCone simplicialLeftConeDiagram simplicialLeftConePoint)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

/-- Every object has an inert decomposition indexed by the ordinary elements
of its arity, with the given object itself as the cone point. -/
public theorem exists_inertDecomposition {O : SSet.{u}} [O.Quasicategory]
    {r : O ⟶ FinitePointed.nerve.{u}} (hr : IsInfinityOperad r) (x : O _⦋0⦌) (N : FinitePointed.{u})
    (hx : r.app (op ⦋0⦌) x = ComposableArrows.mk₀ N) :
    ∃ d : simplicialLeftCone (nerve (Discrete (ULift.{u} (Fin N.arity)))) ⟶ O, d ≫ r = inertCone N ∧
      simplicialLeftConePoint.app (nerve (Discrete (ULift.{u} (Fin N.arity)))) ≫ d = SSet.const x ∧
      ∀ i, IsInertEdge r (discreteConeLeg i ≫ d) := by
  obtain ⟨z, e, -, hs⟩ := hr.1.exists_isDirectSum hx
  obtain ⟨d, hd, h, -⟩ := exists_isMarkedCone (marked_naturalPreoperad r) (N := N) hs
  have legs := hd.2
  rw [marked_naturalPreoperad] at legs
  exact ⟨d, hd.1, h, legs⟩

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
  {sC : C ⟶ FinitePointed.nerve.{u}} {sD : D ⟶ FinitePointed.nerve.{u}} {p : C ⟶ D}

/-- Lift the prescribed family of components to a relative limit cone over an
inert decomposition. The lifted legs are inert, including for a family with
no components. -/
public theorem IsOperadFibration.exists_inertLimitLift
    (hp : IsOperadFibration sC sD p) (hc : IsInfinityOperad sC) (hd : IsInfinityOperad sD)
    (N : FinitePointed.{u}) (z : nerve (Discrete (ULift.{u} (Fin N.arity))) ⟶ C)
    (d : simplicialLeftCone (nerve (Discrete (ULift.{u} (Fin N.arity)))) ⟶ D)
    (base : d ≫ sD = inertCone N)
    (legs : ∀ i, IsInertEdge sD (discreteConeLeg i ≫ d))
    (hz : z ≫ p = simplicialLeftConeDiagram.app _ ≫ d) :
    ∃ c : simplicialLeftCone (nerve (Discrete (ULift.{u} (Fin N.arity)))) ⟶ C,
      simplicialLeftConeDiagram.app _ ≫ c = z ∧ c ≫ p = d ∧ IsRelativeLimitDiagram p c ∧
        ∀ i, IsInertEdge sC (discreteConeLeg i ≫ c) := by
  have : HasTerminal (MarkedOver inertEdges.{u}) := (isTerminalBase const_mem_inertEdges).hasTerminal
  have iC : InnerFibration sC := (HigherToposTheory.innerFibration_nerve_iff_quasicategory _).2 ‹_›
  have iD : InnerFibration sD := (HigherToposTheory.innerFibration_nerve_iff_quasicategory _).2 ‹_›
  have lC := (isLocal_leftMarkedAnodyneOver_iff_hasInertLifts (Z := naturalPreoperad sC)).2
    ⟨iC, marked_naturalPreoperad sC, hc.1⟩
  have lD := (isLocal_leftMarkedAnodyneOver_iff_hasInertLifts (Z := naturalPreoperad sD)).2
    ⟨iD, marked_naturalPreoperad sD, hd.1⟩
  have : (naturalPreoperad sC).obj.left.obj.Quasicategory := ‹C.Quasicategory›
  have : (naturalPreoperad sD).obj.left.obj.Quasicategory := ‹D.Quasicategory›
  let F := naturalPreoperadMap hp.1
  have lift := liftsMarkedCones_inertCone_of_isLocal lC lD F
    ((leftMarkedAnodyneOver_rlp_iff_isCategoricalFibration const_mem_inertEdges
      mem_inertEdges_of_invStruct lC lD F).2 hp.2) hd.2.1 hc.2.2 N
  have md : IsMarkedCone (inertCone N) (naturalPreoperad sD) d := by
    refine ⟨base, ?_⟩
    rw [marked_naturalPreoperad]
    exact legs
  obtain ⟨c, mc, h₁, h₂⟩ := lift z d md hz
  refine ⟨c, h₁, h₂, ?_, ?_⟩
  · let G := (isTerminalBase const_mem_inertEdges).from (naturalPreoperad sD)
    have : InnerFibration F.hom.left.hom :=
      ((isOperadFibration_iff_exists_edge hp.1).mp hp).1
    have : InnerFibration G.hom.left.hom := by rw [hom_base]; exact iD
    have hC := (hasMarkedLimits_inertCone_iff (marked_naturalPreoperad sC)).2 hc.2.1 N
    have hD := (hasMarkedLimits_inertCone_iff (marked_naturalPreoperad sD)).2 hd.2.1 N
    rw [(isTerminalBase const_mem_inertEdges).hom_ext
      ((isTerminalBase const_mem_inertEdges).from (naturalPreoperad sC)) (F ≫ G)] at hC
    exact (HasMarkedLimits.of_comp hC hD) c mc
  · have h := mc.2
    rw [marked_naturalPreoperad] at h
    exact h

end HigherAlgebra.Operad
