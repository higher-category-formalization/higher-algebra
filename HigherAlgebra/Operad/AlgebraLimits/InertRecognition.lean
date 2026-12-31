module

public import HigherAlgebra.Operad.InertCones
import all HigherAlgebra.Operad.InertCones
public import HigherAlgebra.Quasicategory.DiscreteCone
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
import HigherAlgebra.Quasicategory.CocartesianLifts
import all HigherAlgebra.Quasicategory.CocartesianCone
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherToposTheory.Chapter2.InnerFibrationsJoyal

/-!
# Recognizing inert decompositions

In the proof of HA 3.2.2.1, the images of the projections at the cone point
form a relative limit. Compare this cone to a direct sum of the same family.
The product property on mapping spaces makes the comparison invertible.
-/

open CategoryTheory Opposite SSet HigherAlgebra.Quasicategory
open HigherToposTheory (simplicialLeftCone simplicialLeftConePoint)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

open FinitePointed (ρ)

/-- If a cone over the projections of a finite pointed set is a limit
relative to the structure map of an ∞-operad, its legs are inert. -/
public theorem isInertEdge_of_isRelativeLimitDiagram
    {C : SSet.{u}} [C.Quasicategory] {s : C ⟶ FinitePointed.nerve.{u}}
    (hs : IsInfinityOperad s) {N : FinitePointed.{u}}
    {c : simplicialLeftCone (nerve (Discrete (ULift.{u} (Fin N.arity)))) ⟶ C}
    (base : c ≫ s = inertCone N) (hl : IsRelativeLimitDiagram s c)
    (i : ULift.{u} (Fin N.arity)) : IsInertEdge s (discreteConeLeg i ≫ c) := by
  have : InnerFibration s := (HigherToposTheory.innerFibration_nerve_iff_quasicategory s).2 ‹_›
  let x := SSet.yonedaEquiv (simplicialLeftConePoint.app _ ≫ c)
  have hx : s.app (op ⦋0⦌) x = ComposableArrows.mk₀ N := by
    unfold x
    rw [← SSet.yonedaEquiv_comp, Category.assoc, base, point_inertCone]
    exact SSet.yonedaEquiv_const (X := FinitePointed.nerve.{u}) _
  have ho (j) : EdgeOver s (legEdge c j) (ρ N j) := by
    rw [← symm_edge_comp_eq_nerveEdge_iff, legEdge_symm, Category.assoc, base, leg_inertCone]
  have lim := (isRelativeLimitDiagram_iff_isMappingSpaceProduct (eq_const _)
    (fun j => (legEdge_symm c j).symm) ho hx).mp hl
  obtain ⟨y, d, hy, hd⟩ := hs.2.2 N _ fun j => (ho j).target
  have prod (a) (ha : s.app (op ⦋0⦌) a = ComposableArrows.mk₀ N) :=
    hs.2.1 N N (𝟙 N) a y ha hy _ d hd
  obtain ⟨w, hw, t⟩ := (prod x hx).exists_edge (legEdge c) fun j => by simpa using ho j
  have := isIso_of_mappingSpaceProducts hw (fun j => (t j).some) (fun j => (hd j).1)
    prod (fun a ha => lim a N (𝟙 N) ha)
  rw [← legEdge_symm]
  exact isInertEdge_iff.mpr ⟨_, _, _, FinitePointed.isInert_ρ N i, ho i,
    (isCocartesianEdge_iff_of_compStruct (t i).some
      (isCocartesianEdge_of_isIso_homMk s w)).mp (hd i).2⟩

end HigherAlgebra.Operad
