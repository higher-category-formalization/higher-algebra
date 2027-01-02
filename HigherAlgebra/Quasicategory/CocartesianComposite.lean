module

public import HigherToposTheory.Chapter2.LocallyCartesianFibrations
public import HigherToposTheory.Chapter5.FactorizationSystems
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.MappingSpaceComponents

/-!
# Pairs of edges with a coCartesian composite

Let `q : X ⟶ S` be an inner fibration of quasicategories. A composite of two edges of `X` is only
defined up to homotopy. We say that two edges have a coCartesian composite if one of their
composites is coCartesian relative to `q`, and we show that then all composites are coCartesian
(`hasCocartesianComposite_iff`).
-/

public section

open CategoryTheory Opposite SSet
open HigherToposTheory (IsCocartesianEdge nerveEdge)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {S X : SSet.{u}} {q : X ⟶ S}

/-- There is a 2-simplex of `X` with first edge `a` and second edge `b` whose long edge is
coCartesian relative to `q`. -/
@[expose] def HasCocartesianComposite (q : X ⟶ S) (a b : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
  ∃ σ : (Δ[2] : SSet.{u}) ⟶ X, stdSimplex.δ 2 ≫ σ = a ∧ stdSimplex.δ 0 ≫ σ = b ∧
    IsCocartesianEdge q (stdSimplex.δ 1 ≫ σ)

/-- Two edges have a coCartesian composite if and only if a given composite is coCartesian. -/
theorem hasCocartesianComposite_iff [X.Quasicategory] [S.Quasicategory] [InnerFibration q]
    {x y z : X _⦋0⦌} {e : Edge x y} {f : Edge y z} {g : Edge x z}
    (h : homMk e ≫ homMk f = homMk g) :
    HasCocartesianComposite q (SSet.yonedaEquiv.symm e.edge) (SSet.yonedaEquiv.symm f.edge) ↔
      IsCocartesianEdge q (SSet.yonedaEquiv.symm g.edge) := by
  constructor
  · rintro ⟨σ, h₂, h₀, hσ⟩
    obtain ⟨_, _, _, e', f', g', τ, hτ⟩ :=
      Edge.CompStruct.exists_of_simplex (SSet.yonedaEquiv σ)
    have hδ (i : Fin 3) (k : X _⦋1⦌) (hk : X.δ i τ.simplex = k) :
        stdSimplex.δ i ≫ σ = SSet.yonedaEquiv.symm k := by
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, ← hk, hτ]
    have he : e'.edge = e.edge := SSet.yonedaEquiv.symm.injective ((hδ 2 _ τ.d₂).symm.trans h₂)
    have hf : f'.edge = f.edge := SSet.yonedaEquiv.symm.injective ((hδ 0 _ τ.d₀).symm.trans h₀)
    let g₁ : Edge x z := g'.ofEq (by rw [← e'.src_eq, he, e.src_eq])
      (by rw [← f'.tgt_eq, hf, f.tgt_eq])
    have h₁ : homMk g₁ = homMk g :=
      (HomotopyCategory.homMk_comp_homMk (τ.ofEq he hf (f₀₂ := g₁) rfl)).symm.trans h
    obtain ⟨τ'⟩ := nonempty_compStruct_iff.2
      (show homMk (Edge.id x) ≫ homMk g₁ = homMk g by
        rw [HomotopyCategory.homMk_id, Category.id_comp, h₁])
    rw [hδ 1 _ τ.d₁] at hσ
    have hid : IsIso (homMk (Edge.id x)) := by
      rw [HomotopyCategory.homMk_id]
      infer_instance
    exact (isCocartesianEdge_iff_of_compStruct τ' (isCocartesianEdge_of_isIso_homMk q _)).1 hσ
  · intro hg
    obtain ⟨τ⟩ := nonempty_compStruct_iff.2 h
    have hδ (i : Fin 3) (k : X _⦋1⦌) (hk : X.δ i τ.simplex = k) :
        stdSimplex.δ i ≫ SSet.yonedaEquiv.symm τ.simplex = SSet.yonedaEquiv.symm k := by
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hk]
    exact ⟨_, hδ 2 _ τ.d₂, hδ 0 _ τ.d₀, (hδ 1 _ τ.d₁).symm ▸ hg⟩

/-- The image of a commutative triangle of a category has a coCartesian composite if the image of
the composite is coCartesian. -/
theorem hasCocartesianComposite_map [X.Quasicategory] {C : Type u} [SmallCategory C]
    {a b c : C} {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c} (w : f ≫ g = h) (F : nerve C ⟶ X)
    (hF : IsCocartesianEdge q (nerveEdge h ≫ F)) :
    HasCocartesianComposite q (nerveEdge f ≫ F) (nerveEdge g ≫ F) := by
  obtain ⟨τ⟩ := (nerve.nonempty_compStruct_iff f g h).2 w
  have hδ (i : Fin 3) (k : (nerve C) _⦋1⦌) (hk : (nerve C).δ i τ.simplex = k) :
      stdSimplex.δ i ≫ SSet.yonedaEquiv.symm τ.simplex = SSet.yonedaEquiv.symm k := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hk]
  refine ⟨SSet.yonedaEquiv.symm τ.simplex ≫ F, ?_, ?_, ?_⟩
  · rw [← Category.assoc, hδ 2 _ τ.d₂]
    rfl
  · rw [← Category.assoc, hδ 0 _ τ.d₀]
    rfl
  · rw [← Category.assoc, hδ 1 _ τ.d₁]
    exact hF

end HigherAlgebra.Quasicategory
