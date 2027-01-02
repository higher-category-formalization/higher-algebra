module

public import HigherAlgebra.Quasicategory.DiscreteCone
public import HigherToposTheory.Chapter3.MarkedSimplicialSets
import HigherAlgebra.Quasicategory.DiscreteConeSimplices
import HigherToposTheory.Chapter1.IntervalEndomorphisms
import HigherToposTheory.Chapter2.NerveSimplices

/-!
# Marked edges in images of discrete cones

Let `X` be a marked simplicial set. A map from the cone over a discrete simplicial set to `X` sends
all edges to marked edges if it sends the legs to marked edges
(`forall_edge_of_discreteConeLeg`). A map from a discrete simplicial set to `X` always sends edges
to marked edges (`discrete_edge_mem`).
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory SSet
open HigherToposTheory (MarkedSSet simplicialLeftCone)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

/-- If a map from the cone over a discrete simplicial set to a marked simplicial set sends the legs
to marked edges, then it sends all edges to marked edges. -/
theorem forall_edge_of_discreteConeLeg {J : Type u} {X : MarkedSSet.{u}}
    {c : simplicialLeftCone (nerve (Discrete J)) ⟶ X.obj}
    (hc : ∀ j, discreteConeLeg j ≫ c ∈ X.marked) (e : (Δ[1] : SSet.{u}) ⟶ _) :
    e ≫ c ∈ X.marked := by
  obtain ⟨t, rfl⟩ | ⟨j, w, rfl⟩ := exists_comp_point_or_leg e
  · exact (Category.assoc t _ c).symm ▸ X.comp_vertex_mem _ _
  · refine (Category.assoc w _ c).symm ▸ ?_
    obtain rfl | ⟨x, rfl⟩ := HigherToposTheory.stdSimplex_one_edge_eq_id_or_const w
    · exact (Category.id_comp (discreteConeLeg j ≫ c)).symm ▸ hc j
    · exact (SSet.const_comp _ _).symm ▸ X.const_mem _

/-- Each map from a discrete simplicial set to a marked simplicial set sends edges to marked
edges. -/
theorem discrete_edge_mem (X : MarkedSSet.{u}) {J : Type u} (t : nerve (Discrete J) ⟶ X.obj)
    (e : (Δ[1] : SSet.{u}) ⟶ nerve (Discrete J)) : e ≫ t ∈ X.marked := by
  obtain ⟨A, B, f, rfl⟩ := HigherToposTheory.NerveSimplices.edge_exists e
  obtain rfl : A = B := Discrete.ext (Discrete.eq_of_hom f)
  obtain rfl : f = 𝟙 A := Subsingleton.elim _ _
  have h : HigherToposTheory.NerveSimplices.edge (𝟙 A) = SSet.const (ComposableArrows.mk₀ A) :=
    SSet.yonedaEquiv.symm_apply_eq.2 (nerve.σ₀_mk₀_eq A).symm
  have h' : HigherToposTheory.NerveSimplices.edge (𝟙 A) ≫ t = SSet.const (t.app _ _) :=
    (congrArg (· ≫ t) h).trans (SSet.const_comp _ t)
  exact h' ▸ X.const_mem _

end HigherAlgebra.Operad
