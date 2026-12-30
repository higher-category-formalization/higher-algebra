module

public import Mathlib.AlgebraicTopology.Quasicategory.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
import LeanFormalizations.Quasicategories.ArrowHomotopyFull

/-!
# Components of a morphism from a coproduct to a product

Let `i j : x j ⟶ Q` and `p k : P ⟶ y k` be two families of edges of a simplicial set. The components
of an edge `m : Q ⟶ P` are the composites of `i j`, `m` and `p k`. The predicate `HasComponents`
expresses these composites by a coherent family of 3-simplices. In a quasicategory it is enough to
check the composites in the homotopy category.
-/

public section

open CategoryTheory
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open SSet (Edge)
open SSet.HomotopyCategory (homMk homMk_comp_homMk)
open scoped Simplicial

universe w u

namespace HigherAlgebra.Quasicategories

variable {C : SSet.{u}} {J K : Type w} {x : J → C _⦋0⦌} {y : K → C _⦋0⦌} {Q P : C _⦋0⦌}

/-- The edge `m` has the components `M j k` with respect to the edges `i j` and `p k`. The
3-simplex `t j k` has the spine `i j`, `m`, `p k` and the long edge `M j k`. Its face `σ j` depends
only on `j` and its face `τ k` depends only on `k`. -/
@[expose] def HasComponents (i : ∀ j, Edge (x j) Q) (p : ∀ k, Edge P (y k))
    (M : ∀ j k, Edge (x j) (y k)) (m : Edge Q P) : Prop :=
  ∃ (σ : J → C _⦋2⦌) (τ : K → C _⦋2⦌) (t : J → K → C _⦋3⦌),
    (∀ j, C.δ 2 (σ j) = (i j).edge ∧ C.δ 0 (σ j) = m.edge) ∧
    (∀ k, C.δ 2 (τ k) = m.edge ∧ C.δ 0 (τ k) = (p k).edge) ∧
    ∀ j k, C.δ 3 (t j k) = σ j ∧ C.δ 0 (t j k) = τ k ∧ C.δ 1 (C.δ 1 (t j k)) = (M j k).edge

variable [C.Quasicategory]

/-- Three triangles with matching sides are the faces 0, 1 and 3 of a 3-simplex. -/
private theorem exists_threeSimplex (a b d : C _⦋2⦌) (h₁ : C.δ 2 a = C.δ 0 d)
    (h₂ : C.δ 0 b = C.δ 0 a) (h₃ : C.δ 2 b = C.δ 1 d) :
    ∃ t : C _⦋3⦌, C.δ 0 t = a ∧ C.δ 1 t = b ∧ C.δ 3 t = d := by
  obtain ⟨f, e₀, e₁, e₃⟩ := SSet.horn₃₂.exists_desc (SSet.yonedaEquiv.symm a)
    (SSet.yonedaEquiv.symm b) (SSet.yonedaEquiv.symm d)
    (by rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, h₃])
    (by rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, h₁])
    (by rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, h₂])
  obtain ⟨t, ht⟩ := SSet.Quasicategory.hornFilling
    (show (0 : Fin 4) < 2 by decide) (show (2 : Fin 4) < Fin.last 3 by decide) f
  have s₀ : SSet.stdSimplex.δ 0 ≫ t = SSet.yonedaEquiv.symm a := by simp [← e₀, ht]
  have s₁ : SSet.stdSimplex.δ 1 ≫ t = SSet.yonedaEquiv.symm b := by simp [← e₁, ht]
  have s₃ : SSet.stdSimplex.δ 3 ≫ t = SSet.yonedaEquiv.symm d := by simp [← e₃, ht]
  obtain ⟨t, rfl⟩ := SSet.yonedaEquiv.symm.surjective t
  simp only [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, EmbeddingLike.apply_eq_iff_eq] at s₀ s₁ s₃
  exact ⟨t, s₀, s₁, s₃⟩

private theorem exists_compStruct {a b c : C _⦋0⦌} (e : Edge a b) (f : Edge b c) :
    ∃ g : Edge a c, Nonempty (Edge.CompStruct e f g) := by
  obtain ⟨g, hg⟩ := exists_edge_of_homotopyCategory_hom (homMk e ≫ homMk f)
  exact ⟨g, compStruct_of_homMk_comp_eq hg.symm⟩

/-- In a quasicategory an edge has the components `M j k` exactly when `M j k` is the composite of
`i j`, `m` and `p k` in the homotopy category. -/
theorem hasComponents_iff {i : ∀ j, Edge (x j) Q} {p : ∀ k, Edge P (y k)}
    {M : ∀ j k, Edge (x j) (y k)} {m : Edge Q P} :
    HasComponents i p M m ↔ ∀ j k, homMk (i j) ≫ homMk m ≫ homMk (p k) = homMk (M j k) := by
  constructor
  · rintro ⟨σ, τ, t, h₂, h₃, h₄⟩ j k
    have e₁ : C.δ 1 (σ j) = C.δ 2 (C.δ 1 (t j k)) := by
      rw [← (h₄ j k).1]
      exact SSet.δ_comp_δ_apply (n := 1) (i := 1) (j := 2) (by decide) (t j k)
    have e₂ : C.δ 0 (C.δ 1 (t j k)) = (p k).edge := by
      rw [← (h₃ k).2, ← (h₄ j k).2.1]
      exact SSet.δ_comp_δ_apply (n := 1) (i := 0) (j := 0) (by decide) (t j k)
    let l : Edge (x j) P := .mk (C.δ 1 (σ j))
      ((SSet.δ_comp_δ_apply (n := 0) (i := 1) (j := 1) (by decide) (σ j)).symm.trans
        ((congrArg (C.δ 1) (h₂ j).1).trans (i j).src_eq))
      ((SSet.δ_comp_δ_apply (n := 0) (i := 0) (j := 0) (by decide) (σ j)).trans
        ((congrArg (C.δ 0) (h₂ j).2).trans m.tgt_eq))
    rw [← Category.assoc,
      homMk_comp_homMk (Edge.CompStruct.mk (e₀₂ := l) (σ j) (h₂ j).1 (h₂ j).2 rfl)]
    exact homMk_comp_homMk (Edge.CompStruct.mk _ e₁.symm e₂ (h₄ j k).2.2)
  · intro h
    choose l hl using fun j => exists_compStruct (i j) m
    choose l' hl' using fun k => exists_compStruct m (p k)
    let σ j := (hl j).some
    let τ k := (hl' k).some
    have hb (j k) : Nonempty (Edge.CompStruct (l j) (p k) (M j k)) :=
      compStruct_of_homMk_comp_eq (by
        rw [← h j k, ← Category.assoc, homMk_comp_homMk (σ j)])
    let b j k := (hb j k).some
    choose t h₀ h₁ h₃ using fun j k => exists_threeSimplex (τ k).simplex (b j k).simplex
      (σ j).simplex ((τ k).d₂.trans (σ j).d₀.symm) ((b j k).d₀.trans (τ k).d₀.symm)
      ((b j k).d₂.trans (σ j).d₁.symm)
    exact ⟨fun j => (σ j).simplex, fun k => (τ k).simplex, t, fun j => ⟨(σ j).d₂, (σ j).d₀⟩,
      fun k => ⟨(τ k).d₂, (τ k).d₀⟩,
      fun j k => ⟨h₃ j k, h₀ j k, by rw [h₁]; exact (b j k).d₁⟩⟩

end HigherAlgebra.Quasicategories
