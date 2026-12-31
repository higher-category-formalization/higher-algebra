module

public import HigherToposTheory.Chapter2.CocartesianEdges
import HigherAlgebra.Quasicategories.SimplexVertices
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherToposTheory.Chapter6.AdjunctionCounits

/-!
# Edges related by a homotopy

Let `q : Y ⟶ S` be an inner fibration over a quasicategory. A homotopy between two maps to `Y` and
an edge `e` of its source give a square in `Y`. If the side at the source of `e` is coCartesian and
the side at the target is constant, then one of the other two sides is coCartesian if and only if
the other one is (`isCocartesianEdge_iff_of_cylinder`).

A coCartesian edge over a constant edge is an equivalence. So every map preserves such edges
(`isCocartesianEdge_comp_of_comp_eq_const`).
-/

open CategoryTheory MonoidalCategory Limits Opposite SSet HigherToposTheory
open CartesianMonoidalCategory (lift fst snd)
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda homEdge_naturality)
open SSet.HomotopyCategory (homMk homMk_comp_homMk)
open HigherAlgebra.Quasicategories (edge_app_one edge_app_zero exists_edge_eq)
open HigherAlgebra.Quasicategory
open scoped Simplicial

public section

universe u

namespace HigherAlgebra.Fibrations

variable {K X Y S T : SSet.{u}}

/-- A constant map from `Δ[1]` is given by the degenerate edge. -/
private theorem yonedaEquiv_symm_id (y : X _⦋0⦌) :
    SSet.yonedaEquiv.symm (Edge.id y).edge = SSet.const y := by
  refine (stdSimplex.σ_comp_yonedaEquiv_symm _ _).symm.trans ?_
  rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]

/-- Let `H` be a homotopy that is a coCartesian edge at the source of the edge `e` and constant at
the target of `e`. Then `H` relates two edges of which one is coCartesian if and only if the other
one is. -/
theorem isCocartesianEdge_iff_of_cylinder [S.Quasicategory] {q : Y ⟶ S}
    [InnerFibration q] (H : K ⊗ Δ[1] ⟶ Y) (e : (Δ[1] : SSet.{u}) ⟶ K)
    (h₀ : IsCocartesianEdge q
      (lift (SSet.const (e.app _ (stdSimplex.obj₀Equiv.symm 0))) (𝟙 _) ≫ H))
    {y : Y _⦋0⦌}
    (h₁ : lift (SSet.const (e.app _ (stdSimplex.obj₀Equiv.symm 1))) (𝟙 _) ≫ H = SSet.const y) :
    IsCocartesianEdge q (e ≫ ι₀ ≫ H) ↔ IsCocartesianEdge q (e ≫ ι₁ ≫ H) := by
  have : Y.Quasicategory := quasicategory_of_innerFibration q
  let T : SSet.Homotopy (ι₀ ≫ H) (ι₁ ≫ H) :=
    { h := H
      rel := by
        ext d ⟨x, _⟩
        exact x.property.elim }
  obtain ⟨x₀, x₁, d, rfl⟩ : ∃ (x y : K _⦋0⦌) (d : Edge x y), e = SSet.yonedaEquiv.symm d.edge :=
    ⟨_, _, _, (exists_edge_eq e).choose_spec.symm⟩
  rw [edge_app_zero] at h₀
  rw [edge_app_one] at h₁
  rw [← homEdge_yoneda T] at h₀
  obtain ⟨I⟩ : Nonempty (homEdge T x₁).InvStruct := by
    refine ⟨(Edge.InvStruct.invStructId y).ofEq ?_⟩
    apply SSet.yonedaEquiv.symm.injective
    rw [homEdge_yoneda, yonedaEquiv_symm_id]
    exact h₁.symm
  have hI : IsIso (homMk (homEdge T x₁)) := (isIso_homMk_iff_nonempty_invStruct _).2 ⟨I⟩
  have hI' : IsIso (homMk I.inv) := (isIso_homMk_iff_nonempty_invStruct _).2 ⟨I.invStructInv⟩
  have n := homEdge_naturality T d
  obtain ⟨g, ⟨τ⟩⟩ := exists_compStruct (homEdge T x₀) (d.map (ι₁ ≫ H))
  have hg := homMk_comp_homMk τ
  rw [← n] at hg
  rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
  refine Iff.trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩ (isCocartesianEdge_iff_of_compStruct τ h₀).symm
  · obtain ⟨σ⟩ := nonempty_compStruct_iff.2 hg
    exact (isCocartesianEdge_iff_of_compStruct σ h).1 (isCocartesianEdge_of_isIso_homMk q _)
  · obtain ⟨ρ⟩ := nonempty_compStruct_iff.2
      (show homMk g ≫ homMk I.inv = homMk (d.map (ι₀ ≫ H)) by
        rw [← hg, Category.assoc, homMk_comp_homMk I.homInvId, HomotopyCategory.homMk_id,
          Category.comp_id])
    exact (isCocartesianEdge_iff_of_compStruct ρ h).1 (isCocartesianEdge_of_isIso_homMk q I.inv)

/-- Every map sends a coCartesian edge over a constant edge to a coCartesian edge. -/
theorem isCocartesianEdge_comp_of_comp_eq_const [S.Quasicategory] [T.Quasicategory]
    {p : X ⟶ S} [InnerFibration p] {q : Y ⟶ T} [InnerFibration q]
    {e : (Δ[1] : SSet.{u}) ⟶ X} (he : IsCocartesianEdge p e) {s : S _⦋0⦌}
    (h : e ≫ p = SSet.const s) (g : X ⟶ Y) : IsCocartesianEdge q (e ≫ g) := by
  obtain ⟨x₀, x₁, d, rfl⟩ : ∃ (x y : X _⦋0⦌) (d : Edge x y), e = SSet.yonedaEquiv.symm d.edge :=
    ⟨_, _, _, (exists_edge_eq e).choose_spec.symm⟩
  rw [SSet.yonedaEquiv_symm_comp] at h
  obtain ⟨I⟩ := nonempty_invStruct_of_isCocartesianEdge (p := p) d he
    ⟨(Edge.InvStruct.invStructId s).ofEq (by
      exact SSet.yonedaEquiv.symm.injective ((yonedaEquiv_symm_id s).trans h.symm))⟩
  rw [SSet.yonedaEquiv_symm_comp]
  have : Y.Quasicategory := quasicategory_of_innerFibration q
  have := (isIso_homMk_iff_nonempty_invStruct (d.map g)).2 ⟨I.map g⟩
  exact isCocartesianEdge_of_isIso_homMk q (d.map g)

end HigherAlgebra.Fibrations
