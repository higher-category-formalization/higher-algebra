module

public import HigherToposTheory.Chapter2.CocartesianEdges
import HigherAlgebra.Quasicategories.SimplexVertices
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherToposTheory.Chapter6.AdjunctionCounits

/-!
# Coordinates of a cylinder with coCartesian edges

A homotopy `H` between two maps to `Y` and an edge `e` of its source give a square in `Y`. If the
two edges of `H` at the ends of `e` are coCartesian and the edge given by the source of `H` is
coCartesian, then the edge given by the target of `H` is coCartesian.
-/

open CategoryTheory MonoidalCategory Limits Opposite SSet HigherToposTheory
open CartesianMonoidalCategory (lift)
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda homEdge_naturality)
open SSet.HomotopyCategory (homMk_comp_homMk)
open HigherAlgebra.Quasicategories (edge_app_one edge_app_zero exists_edge_eq)
open HigherAlgebra.Quasicategory
open scoped Simplicial

public section

universe u

namespace HigherAlgebra.Fibrations

variable {K Y S : SSet.{u}}

/-- Let `H` be a homotopy whose edges at the two ends of the edge `e` are coCartesian. If the
source of `H` sends `e` to a coCartesian edge, then the target of `H` also sends `e` to a
coCartesian edge. -/
theorem isCocartesianEdge_ι₁_comp_of_cylinder [S.Quasicategory] {q : Y ⟶ S}
    [InnerFibration q] (H : K ⊗ Δ[1] ⟶ Y) (e : (Δ[1] : SSet.{u}) ⟶ K)
    (h : ∀ i, IsCocartesianEdge q
      (lift (SSet.const (e.app _ (stdSimplex.obj₀Equiv.symm i))) (𝟙 _) ≫ H))
    (h₀ : IsCocartesianEdge q (e ≫ ι₀ ≫ H)) : IsCocartesianEdge q (e ≫ ι₁ ≫ H) := by
  have : Y.Quasicategory := quasicategory_of_innerFibration q
  let T : SSet.Homotopy (ι₀ ≫ H) (ι₁ ≫ H) :=
    { h := H
      rel := by
        ext d ⟨x, _⟩
        exact x.property.elim }
  obtain ⟨x₀, x₁, d, rfl⟩ : ∃ (x y : K _⦋0⦌) (d : Edge x y), e = SSet.yonedaEquiv.symm d.edge :=
    ⟨_, _, _, (exists_edge_eq e).choose_spec.symm⟩
  have h₀' := h 0
  have h₁' := h 1
  rw [edge_app_zero, ← homEdge_yoneda T] at h₀'
  rw [edge_app_one, ← homEdge_yoneda T] at h₁'
  have n := homEdge_naturality T d
  obtain ⟨g, ⟨τ⟩⟩ := exists_compStruct (homEdge T x₀) (d.map (ι₁ ≫ H))
  have hg := homMk_comp_homMk τ
  rw [← n] at hg
  obtain ⟨σ⟩ := nonempty_compStruct_iff.2 hg
  rw [SSet.yonedaEquiv_symm_comp] at h₀ ⊢
  exact (isCocartesianEdge_iff_of_compStruct τ h₀').2
    ((isCocartesianEdge_iff_of_compStruct σ h₀).1 h₁')

end HigherAlgebra.Fibrations
