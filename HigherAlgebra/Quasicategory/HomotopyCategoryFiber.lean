module

public import HigherAlgebra.Fibrations.FiberInclusion
public import HigherAlgebra.Quasicategory.HomotopyCategoryOver
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# The homotopy category of a fiber

Let `p : X ⟶ N(C)` be a map from a quasicategory and let `U : H ⟶ X` be the inclusion of the fiber
over an object `M` of `C`. Then the homotopy category of `H` is the fiber of the homotopy category
of `X` over `M` (`isFiberInclusion_mapHomotopyCategory`). A homotopy between two edges of the fiber
lies over a degenerate triangle, so it is a triangle of the fiber.
-/

public section

open CategoryTheory Limits Opposite SSet
open SSet.HomotopyCategory (homMk homMk_comp_homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {C : Type u} [SmallCategory C] {X H : SSet.{u}} {p : X ⟶ nerve C} {U : H ⟶ X}
  {t : H ⟶ Δ[0]} {M : C}

private theorem app_app (sq : IsPullback U t p (SSet.const (ComposableArrows.mk₀ M))) {n : ℕ}
    (σ : H _⦋n⦌) : p.app (op ⦋n⦌) (U.app (op ⦋n⦌) σ) =
      (nerve C).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op (ComposableArrows.mk₀ M) :=
  ConcreteCategory.congr_hom (congr_app sq.w (op ⦋n⦌)) σ

private theorem exists_app_eq (sq : IsPullback U t p (SSet.const (ComposableArrows.mk₀ M))) {n : ℕ}
    {σ : X _⦋n⦌} (h : p.app (op ⦋n⦌) σ =
      (nerve C).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op (ComposableArrows.mk₀ M)) :
    ∃ τ : H _⦋n⦌, U.app (op ⦋n⦌) τ = σ := by
  refine ⟨SSet.yonedaEquiv (sq.lift (SSet.yonedaEquiv.symm σ) (stdSimplex.isTerminalObj₀.from _)
    (SSet.yonedaEquiv.injective ?_)), ?_⟩
  · rw [SSet.yonedaEquiv_symm_comp, Equiv.apply_symm_apply]
    exact h
  · rw [← SSet.yonedaEquiv_comp, sq.lift_fst, Equiv.apply_symm_apply]

private theorem app_injective (sq : IsPullback U t p (SSet.const (ComposableArrows.mk₀ M)))
    (n : ℕ) : Function.Injective (U.app (op ⦋n⦌)) := fun σ τ h ↦ by
  apply SSet.yonedaEquiv.symm.injective
  refine sq.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h]

private theorem edgeOver_map (sq : IsPullback U t p (SSet.const (ComposableArrows.mk₀ M)))
    {x y : H _⦋0⦌} (e : Edge x y) : EdgeOver p (e.map U) (𝟙 M) :=
  (app_app sq e.edge).trans (nerve.σ₀_mk₀_eq M)

variable [X.Quasicategory] [H.Quasicategory]

omit [H.Quasicategory] in
private theorem homMk_eq (sq : IsPullback U t p (SSet.const (ComposableArrows.mk₀ M)))
    {x y : H _⦋0⦌} {c d : Edge x y} (h : homMk (c.map U) = homMk (d.map U)) :
    homMk c = homMk d := by
  obtain ⟨σ⟩ : Nonempty (Edge.CompStruct (c.map U) (Edge.id (U.app _ y)) (d.map U)) :=
    nonempty_compStruct_iff.2 (by rw [HomotopyCategory.homMk_id, Category.comp_id, h])
  have hy : EdgeOver p ((Edge.id y).map U) (𝟙 M) := edgeOver_map sq _
  have hσ := ((edgeOver_map sq c).app_simplex (EdgeOver.id hy.target) σ).trans
    (hy.app_simplex hy ((Edge.CompStruct.idCompId y).map U)).symm
  obtain ⟨τ, hτ⟩ := exists_app_eq sq (hσ.trans (app_app sq (Edge.CompStruct.idCompId y).simplex))
  have h' := homMk_comp_homMk (Edge.CompStruct.mk (e₀₁ := c) (e₁₂ := Edge.id y) (e₀₂ := d) τ
    (app_injective sq 1 (by rw [SSet.δ_naturality_apply, hτ]; exact σ.d₂))
    (app_injective sq 1 (by
      rw [SSet.δ_naturality_apply, hτ]
      exact σ.d₀.trans (SSet.σ_naturality_apply U _ _).symm))
    (app_injective sq 1 (by rw [SSet.δ_naturality_apply, hτ]; exact σ.d₁)))
  rwa [HomotopyCategory.homMk_id, Category.comp_id] at h'

/-- The homotopy category of the fiber over `M` is the fiber of the homotopy category over `M`. -/
theorem isFiberInclusion_mapHomotopyCategory
    (sq : IsPullback U t p (SSet.const (ComposableArrows.mk₀ M))) :
    IsFiberInclusion (homotopyCategoryToBase p) M (mapHomotopyCategory U) where
  isHomLift_map {x y} φ := by
    induction x using HomotopyCategory.rec with | mk x => ?_
    induction y using HomotopyCategory.rec with | mk y => ?_
    obtain ⟨e, rfl⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom φ
    exact isHomLift_homMk_iff.2 (edgeOver_map sq e)
  exists_obj_eq {w} hw := by
    induction w using HomotopyCategory.rec with | mk w => ?_
    obtain ⟨x, rfl⟩ := exists_app_eq sq
      ((homotopyCategoryToBase_obj_eq_iff.1 hw).trans (ComposableArrows.ext₀ rfl))
    exact ⟨HomotopyCategory.mk x, rfl⟩
  existsUnique_map_eq {x y} k hk := by
    induction x using HomotopyCategory.rec with | mk x => ?_
    induction y using HomotopyCategory.rec with | mk y => ?_
    obtain ⟨e, rfl⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom k
    obtain ⟨d, hd⟩ := exists_app_eq sq
      ((isHomLift_homMk_iff.1 hk).trans (nerve.σ₀_mk₀_eq M).symm)
    let d' : Edge x y := Edge.mk d
      (app_injective sq 0 (by rw [SSet.δ_naturality_apply, hd]; exact e.src_eq))
      (app_injective sq 0 (by rw [SSet.δ_naturality_apply, hd]; exact e.tgt_eq))
    refine ⟨homMk d', congrArg homMk (Edge.ext hd), fun φ hφ ↦ ?_⟩
    obtain ⟨c, rfl⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom φ
    exact homMk_eq sq (Eq.trans hφ (congrArg homMk (Edge.ext hd.symm)))

end HigherAlgebra.Quasicategory
