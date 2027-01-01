module

public import HigherToposTheory.Chapter2.CartesianFibrations
public import HigherToposTheory.Chapter2.CocartesianEdges
import HigherAlgebra.Quasicategory.CocartesianEdgeLifts
import HigherAlgebra.Quasicategory.CocartesianEdgeUnique
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherToposTheory.Chapter1.StandardSimplexEdges
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# CoCartesian edges in a chain of three edges

Let `q : E ⟶ Δ[n]` be a coCartesian fibration, and let `a`, `b` and `c` be composable edges of `E`.
If the composites of `a` and `b` and of `b` and `c` are coCartesian, then `c` is coCartesian.

## Main results

* `isCocartesianEdge_of_comp_of_comp`: the statement for edges.
* `isCocartesianEdge_last_of_long_of_long`: the statement for two triangles with a common edge.
-/

public section

open CategoryTheory Opposite SSet
open HigherToposTheory
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {E : SSet.{u}} [E.Quasicategory] {n : ℕ} {q : E ⟶ Δ[n]}

private theorem edge_apply {a b : (Δ[n] : SSet.{u}) _⦋0⦌} (e : Edge a b) :
    e.edge 0 = a 0 ∧ e.edge 1 = b 0 :=
  ⟨congrArg (fun x : (Δ[n] : SSet.{u}) _⦋0⦌ ↦ x 0) e.src_eq,
    congrArg (fun x : (Δ[n] : SSet.{u}) _⦋0⦌ ↦ x 0) e.tgt_eq⟩

/-- A triangle of edges in a standard simplex commutes. -/
private theorem nonempty_compStruct_stdSimplex {a b c : (Δ[n] : SSet.{u}) _⦋0⦌} (e : Edge a b)
    (f : Edge b c) (g : Edge a c) : Nonempty (Edge.CompStruct e f g) := by
  refine ⟨Edge.CompStruct.mk (stdSimplex.triangle (a 0) (b 0) (c 0) (stdSimplex_le_of_edge e)
    (stdSimplex_le_of_edge f))
    ?_ ?_ ?_⟩ <;>
  · apply stdSimplex.ext
    intro k
    fin_cases k
    · exact (edge_apply _).1.symm
    · exact (edge_apply _).2.symm

private theorem compStruct_simplex {a b c : (Δ[n] : SSet.{u}) _⦋0⦌} {e : Edge a b}
    {f : Edge b c} {g : Edge a c} (τ : Edge.CompStruct e f g) :
    τ.simplex = stdSimplex.triangle (a 0) (b 0) (c 0) (stdSimplex_le_of_edge e)
      (stdSimplex_le_of_edge f) := by
  apply stdSimplex.ext
  intro k
  fin_cases k
  · exact (congrArg (fun x : (Δ[n] : SSet.{u}) _⦋1⦌ ↦ x 0) τ.d₂).trans (edge_apply e).1
  · exact (congrArg (fun x : (Δ[n] : SSet.{u}) _⦋1⦌ ↦ x 1) τ.d₂).trans (edge_apply e).2
  · exact (congrArg (fun x : (Δ[n] : SSet.{u}) _⦋1⦌ ↦ x 1) τ.d₀).trans (edge_apply f).2

private theorem exists_homMk_eq {x y : E _⦋0⦌}
    (φ : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) : ∃ e : Edge x y, homMk e = φ :=
  exists_edge_of_homotopyCategory_hom φ

/-- The class of a coCartesian edge over a standard simplex is an epimorphism of the homotopy
category. -/
private theorem epi_homMk_of_isCocartesianEdge [InnerFibration q] {x y : E _⦋0⦌} {e : Edge x y}
    (he : IsCocartesianEdge q (SSet.yonedaEquiv.symm e.edge)) : Epi (homMk e) := by
  refine ⟨fun {z} g g' h ↦ ?_⟩
  obtain ⟨z, rfl⟩ := z.mk_surjective
  obtain ⟨f, rfl⟩ := exists_homMk_eq g
  obtain ⟨f', rfl⟩ := exists_homMk_eq g'
  obtain ⟨k, hk⟩ := exists_homMk_eq (homMk e ≫ homMk f)
  obtain ⟨τ⟩ := nonempty_compStruct_iff.2 hk.symm
  obtain ⟨τ'⟩ := nonempty_compStruct_iff.2 (h.symm.trans hk.symm)
  obtain ⟨t⟩ := nonempty_compStruct_id_of_isCocartesianEdge he τ τ' (
    (compStruct_simplex (τ.map q)).trans (compStruct_simplex (τ'.map q)).symm)
  have := SSet.HomotopyCategory.homMk_comp_homMk t
  rwa [HomotopyCategory.homMk_id, Category.comp_id] at this

omit [E.Quasicategory] in
/-- An edge with the source of a coCartesian edge `e` factors through `e` in the homotopy category
if its target lies over a vertex after the image of the target of `e`. -/
private theorem exists_homMk_comp_eq [InnerFibration q] {x y z : E _⦋0⦌} {e : Edge x y}
    (he : IsCocartesianEdge q (SSet.yonedaEquiv.symm e.edge)) (h : Edge x z)
    (hyz : q.app (op ⦋0⦌) y 0 ≤ q.app (op ⦋0⦌) z 0) :
    ∃ f : Edge y z, homMk e ≫ homMk f = homMk h := by
  let g : Edge (q.app (op ⦋0⦌) y) (q.app (op ⦋0⦌) z) := Edge.mk (stdSimplex.edge n _ _ hyz)
    (stdSimplex.ext _ _ fun k ↦ by fin_cases k; rfl)
    (stdSimplex.ext _ _ fun k ↦ by fin_cases k; rfl)
  obtain ⟨τ⟩ := nonempty_compStruct_stdSimplex (e.map q) g (h.map q)
  obtain ⟨f, -, ⟨t⟩⟩ := exists_edge_of_compStruct he h τ rfl rfl
  exact ⟨f, SSet.HomotopyCategory.homMk_comp_homMk t⟩

/-- Let `q` be a coCartesian fibration over a standard simplex, and let `a`, `b`, `c` be composable
edges. If `b ∘ a` and `c ∘ b` are coCartesian, then `c` is coCartesian. -/
theorem isCocartesianEdge_of_comp_of_comp (hq : IsCocartesianFibration q) {x₀ x₁ x₂ x₃ : E _⦋0⦌}
    {a : Edge x₀ x₁} {b : Edge x₁ x₂} {c : Edge x₂ x₃} {d : Edge x₀ x₂} {e : Edge x₁ x₃}
    (σ : Edge.CompStruct a b d) (τ : Edge.CompStruct b c e)
    (hd : IsCocartesianEdge q (SSet.yonedaEquiv.symm d.edge))
    (he : IsCocartesianEdge q (SSet.yonedaEquiv.symm e.edge)) :
    IsCocartesianEdge q (SSet.yonedaEquiv.symm c.edge) := by
  have := ((isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  have hσ := HomotopyCategory.homMk_comp_homMk σ
  have hτ := HomotopyCategory.homMk_comp_homMk τ
  -- The composite of two edges, the first of which is coCartesian.
  have key {x y z : E _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
      (hf : IsCocartesianEdge q (SSet.yonedaEquiv.symm f.edge)) (w : homMk f ≫ homMk g = homMk h) :
      IsCocartesianEdge q (SSet.yonedaEquiv.symm g.edge) ↔
        IsCocartesianEdge q (SSet.yonedaEquiv.symm h.edge) :=
    (nonempty_compStruct_iff.2 w).elim fun t ↦ isCocartesianEdge_iff_of_compStruct t hf
  -- The edge `a` is the composite of a coCartesian edge `a'` and an edge `v` in a fiber.
  obtain ⟨y₁, a', haa', ha'⟩ := exists_cocartesian_edge hq (a.map q) rfl
  have hy₁ : q.app (op ⦋0⦌) y₁ = q.app (op ⦋0⦌) x₁ :=
    (a'.map q).tgt_eq.symm.trans ((congrArg _ haa').trans (a.map q).tgt_eq)
  obtain ⟨v, hv⟩ := exists_homMk_comp_eq ha' a (le_of_eq (by rw [hy₁]))
  -- The composite `bv` is coCartesian.
  obtain ⟨bv, hbv⟩ := exists_homMk_eq (homMk v ≫ homMk b)
  have hbv' : IsCocartesianEdge q (SSet.yonedaEquiv.symm bv.edge) :=
    (key ha' (by rw [hbv, reassoc_of% hv, hσ])).2 hd
  -- The edge `c` is the composite of a coCartesian edge `c'` and an edge `w` in a fiber.
  obtain ⟨y₃, c', hcc', hc'⟩ := exists_cocartesian_edge hq (c.map q) rfl
  have hy₃ : q.app (op ⦋0⦌) y₃ = q.app (op ⦋0⦌) x₃ :=
    (c'.map q).tgt_eq.symm.trans ((congrArg _ hcc').trans (c.map q).tgt_eq)
  obtain ⟨w, hw⟩ := exists_homMk_comp_eq hc' c (le_of_eq (by rw [hy₃]))
  obtain ⟨k, hk⟩ := exists_homMk_eq (homMk bv ≫ homMk c')
  have hk' : IsCocartesianEdge q (SSet.yonedaEquiv.symm k.edge) := (key hbv' hk.symm).1 hc'
  obtain ⟨m, hm⟩ := exists_homMk_eq (homMk b ≫ homMk c')
  obtain ⟨r, hr⟩ := exists_homMk_comp_eq he m (le_of_eq (by rw [hy₃]))
  obtain ⟨l, hl⟩ := exists_homMk_eq (homMk v ≫ homMk e)
  obtain ⟨t, ht⟩ := exists_homMk_comp_eq hk' l (le_of_eq (by rw [hy₃]))
  have := epi_homMk_of_isCocartesianEdge he
  have := epi_homMk_of_isCocartesianEdge hk'
  have h₁ : homMk r ≫ homMk w = 𝟙 _ := by
    rw [← cancel_epi (homMk e), reassoc_of% hr, hm, Category.assoc, hw, hτ, Category.comp_id]
  have h₂ : homMk t ≫ homMk r = 𝟙 _ := by
    rw [← cancel_epi (homMk k), reassoc_of% ht, hl, Category.assoc, hr, hm, Category.comp_id, hk,
      hbv, Category.assoc]
  have h₃ : homMk t = homMk w := by
    rw [← Category.comp_id (homMk t), ← h₁, reassoc_of% h₂]
  have : IsIso (homMk w) := ⟨homMk r, h₃ ▸ h₂, h₁⟩
  exact (key hc' hw).1 (isCocartesianEdge_of_isIso_homMk q w)

/-- Let `q` be a coCartesian fibration over a standard simplex. Let `σ` and `τ` be triangles, such
that the last edge of `σ` is the first edge of `τ`. If the long edges of both triangles are
coCartesian, then the last edge of `τ` is coCartesian. -/
theorem isCocartesianEdge_last_of_long_of_long (hq : IsCocartesianFibration q)
    {σ τ : (Δ[2] : SSet.{u}) ⟶ E} (h : stdSimplex.δ 0 ≫ σ = stdSimplex.δ 2 ≫ τ)
    (hσ : IsCocartesianEdge q (stdSimplex.δ 1 ≫ σ))
    (hτ : IsCocartesianEdge q (stdSimplex.δ 1 ≫ τ)) :
    IsCocartesianEdge q (stdSimplex.δ 0 ≫ τ) := by
  obtain ⟨σ, rfl⟩ := SSet.yonedaEquiv.symm.surjective σ
  obtain ⟨τ, rfl⟩ := SSet.yonedaEquiv.symm.surjective τ
  simp only [stdSimplex.δ_comp_yonedaEquiv_symm] at h hσ hτ ⊢
  have h := SSet.yonedaEquiv.symm.injective h
  have h₀₁ (x : E _⦋2⦌) : E.δ 1 (E.δ 1 x) = E.δ 1 (E.δ 2 x) :=
    (ConcreteCategory.congr_hom (E.δ_comp_δ (i := 1) (j := 1) le_rfl) x).symm
  have h₀₀ (x : E _⦋2⦌) : E.δ 0 (E.δ 1 x) = E.δ 0 (E.δ 0 x) :=
    ConcreteCategory.congr_hom (E.δ_comp_δ (i := 0) (j := 0) le_rfl) x
  have h₁₀ (x : E _⦋2⦌) : E.δ 1 (E.δ 0 x) = E.δ 0 (E.δ 2 x) :=
    (ConcreteCategory.congr_hom (E.δ_comp_δ (i := 0) (j := 1) (by decide)) x).symm
  let a : Edge (E.δ 1 (E.δ 2 σ)) (E.δ 1 (E.δ 0 σ)) := Edge.mk (E.δ 2 σ) rfl (h₁₀ σ).symm
  let b : Edge (E.δ 1 (E.δ 0 σ)) (E.δ 1 (E.δ 0 τ)) := Edge.mk (E.δ 0 σ) rfl (by rw [h, h₁₀])
  let c : Edge (E.δ 1 (E.δ 0 τ)) (E.δ 0 (E.δ 0 τ)) := Edge.mk (E.δ 0 τ) rfl rfl
  let d : Edge (E.δ 1 (E.δ 2 σ)) (E.δ 1 (E.δ 0 τ)) := Edge.mk (E.δ 1 σ) (h₀₁ σ) (by
    rw [h₀₀, h, h₁₀])
  let e : Edge (E.δ 1 (E.δ 0 σ)) (E.δ 0 (E.δ 0 τ)) := Edge.mk (E.δ 1 τ) (by rw [h₀₁, h]) (h₀₀ τ)
  exact isCocartesianEdge_of_comp_of_comp hq (a := a) (b := b) (c := c) (d := d) (e := e)
    (Edge.CompStruct.mk σ rfl rfl rfl) (Edge.CompStruct.mk τ h.symm rfl rfl) hσ hτ

end HigherAlgebra.Quasicategory
