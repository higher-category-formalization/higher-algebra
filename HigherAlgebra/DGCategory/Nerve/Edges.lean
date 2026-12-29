module

public import HigherAlgebra.DGCategory.Nerve.HomotopyCategory

/-!
# Edges of the differential graded nerve

Let `D` be a differential graded category and let `M` be a model of its nerve. The edges of `M`
between two vertices correspond to the cycles of degree `0` between their objects. Three edges
bound a triangle exactly when the composite of the first two cycles differs from the third cycle by
a boundary. In particular, two parallel edges are homotopic exactly when their cycles are
homologous.
-/

public section

open CategoryTheory
open scoped Simplicial

universe w v u

namespace HigherAlgebra.DGCategory.NerveModel

variable {k : Type u} [CommRing k] {C : Type w} {D : DGCategory.{w, v} k C} {M : D.NerveModel}

/-- An edge between two vertices is determined by its cycle, and every cycle occurs. -/
theorem cycle_bijective (s t : M.toSSet _⦋0⦌) :
    Function.Bijective (cycle : M.toSSet.Edge s t → D.zeroCycles (M.vertex s) (M.vertex t)) := by
  constructor
  · intro E E' h
    refine SSet.Edge.ext (M.edge_injective ?_)
    rw [edge_eq_cycle, edge_eq_cycle, h]
  · intro f
    obtain ⟨e, he⟩ := M.exists_edge_eq_cycle f
    obtain ⟨h1, h2⟩ := M.vertex_δ_of_edge_eq _ _ _ _ he
    let E : M.toSSet.Edge s t := .mk e (M.vertex_bijective.1 h1) (M.vertex_bijective.1 h2)
    exact ⟨E, Subtype.ext (by simpa using (edge_eq_cycle E).symm.trans he)⟩

/-- Three edges bound a triangle exactly when the composite of the first two cycles differs from
the third cycle by a boundary. -/
theorem nonempty_compStruct_iff {s₀ s₁ s₂ : M.toSSet _⦋0⦌} (E₀ : M.toSSet.Edge s₀ s₁)
    (E₁ : M.toSSet.Edge s₁ s₂) (E₂ : M.toSSet.Edge s₀ s₂) :
    Nonempty (E₀.CompStruct E₁ E₂) ↔ ∃ z : (D.Map (M.vertex s₀) (M.vertex s₂)).X 1,
      (D.Map (M.vertex s₀) (M.vertex s₂)).d 1 0 z =
        D.comp (add_zero 0) (cycle E₁).1 (cycle E₀).1 - (cycle E₂).1 := by
  constructor
  · rintro ⟨T⟩
    exact (homotopyClass_eq_iff _ _).1 (homotopyClass_cycle_comp T)
  · rintro ⟨z, hz⟩
    obtain ⟨s, hs⟩ := (M.exists_triangle_eq_iff _ _ _ _ _ _ z).2
      ⟨(cycle E₀).2, (cycle E₁).2, (cycle E₂).2, hz⟩
    obtain ⟨h1, h2, h3⟩ := M.edge_δ_of_triangle_eq _ _ _ _ _ _ _ _ hs
    exact ⟨.mk s (M.edge_injective (h1.trans (edge_eq_cycle E₀).symm))
      (M.edge_injective (h2.trans (edge_eq_cycle E₁).symm))
      (M.edge_injective (h3.trans (edge_eq_cycle E₂).symm))⟩

/-- Two parallel edges are homotopic exactly when their cycles differ by a boundary. -/
theorem nonempty_compStruct_id_iff {s t : M.toSSet _⦋0⦌} (E E' : M.toSSet.Edge s t) :
    Nonempty (E.CompStruct (.id t) E') ↔ ∃ z : (D.Map (M.vertex s) (M.vertex t)).X 1,
      (D.Map (M.vertex s) (M.vertex t)).d 1 0 z = (cycle E).1 - (cycle E').1 := by
  rw [nonempty_compStruct_iff, cycle_id]
  exact exists_congr fun z => Eq.congr_right (congrArg (· - _) (D.one_comp _))

end HigherAlgebra.DGCategory.NerveModel
