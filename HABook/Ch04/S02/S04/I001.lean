module

public import HASpec.Ch04.S02.S04.I001
import HigherAlgebra.Quasicategory.CocartesianEdgeLifts
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.HomotopyCategoryOver
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import LeanFormalizations.Quasicategories.CocartesianTriangleCancellation

open CategoryTheory HigherAlgebra.Quasicategory Opposite SSet
open HASpec.FreeLeftModules
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration IsEquivalenceEdge nerveEdge)
open scoped Simplicial

universe u

namespace HABook

private theorem edgeOver_of_comp_eq {C : Type u} [SmallCategory C] {O : SSet.{u}}
    {p : O ⟶ nerve C} {v : (Δ[1] : SSet.{u}) ⟶ O} {x y : O _⦋0⦌} (e : Edge x y)
    (hv : SSet.yonedaEquiv.symm e.edge = v) {X Y : C} {g : X ⟶ Y}
    (he : v ≫ p = nerveEdge g) : EdgeOver p e g := by
  apply (SSet.yonedaEquiv (X := nerve C) (n := ⦋1⦌)).symm.injective
  exact (SSet.yonedaEquiv_symm_comp e.edge p).symm.trans
    ((congrArg (· ≫ p) hv).trans he)

private theorem exists_actionTriangle {O : SSet.{u}} [O.Quasicategory] {q : O ⟶ LM.{u}}
    {mbar : LM.{u} ⟶ O} (hmbar : mbar ≫ q = 𝟙 _)
    (v : (Δ[1] : SSet.{u}) ⟶ O) (hv : v ≫ q = nerveEdge (𝟙 objAM))
    (h : stdSimplex.δ 0 ≫ v = stdSimplex.δ 1 ≫ nerveEdge actMor ≫ mbar) :
    ∃ σ : (Δ[2] : SSet.{u}) ⟶ O, σ ≫ q = nerveTwoSimplex (𝟙 objAM) actMor ∧
      stdSimplex.δ 2 ≫ σ = v ∧ stdSimplex.δ 0 ≫ σ = nerveEdge actMor ≫ mbar := by
  let a := Edge.mk' (SSet.yonedaEquiv (nerveEdge actMor ≫ mbar))
  have h₀ : O.δ 0 (SSet.yonedaEquiv v) =
      O.δ 1 (SSet.yonedaEquiv (nerveEdge actMor ≫ mbar)) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp, h]
  let e := Edge.mk (SSet.yonedaEquiv v) rfl h₀
  have he : EdgeOver q e (𝟙 objAM) :=
    edgeOver_of_comp_eq e (Equiv.symm_apply_apply _ _) hv
  have ha : EdgeOver q a actMor :=
    edgeOver_of_comp_eq a (Equiv.symm_apply_apply _ _) (by
      rw [Category.assoc, hmbar, Category.comp_id])
  obtain ⟨_, ⟨σ⟩⟩ := exists_compStruct e a
  refine ⟨SSet.yonedaEquiv.symm σ.simplex, ?_, ?_, ?_⟩
  · exact (SSet.yonedaEquiv_symm_comp _ _).trans (congrArg _ (he.app_simplex ha σ))
  · exact (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans
      ((congrArg SSet.yonedaEquiv.symm σ.d₂).trans (Equiv.symm_apply_apply _ _))
  · exact (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans
      ((congrArg SSet.yonedaEquiv.symm σ.d₀).trans (Equiv.symm_apply_apply _ _))

private theorem isCocartesianEdge_action_iff_isEquivalenceEdge {O : SSet.{u}} [O.Quasicategory] {q : O ⟶ LM.{u}} [InnerFibration q]
    (τ : (Δ[2] : SSet.{u}) ⟶ O)
    (hτ : τ ≫ q = nerveTwoSimplex actMor (𝟙 objM))
    (hc : IsCocartesianEdge q (stdSimplex.δ 2 ≫ τ)) :
    IsCocartesianEdge q (stdSimplex.δ 1 ≫ τ) ↔
      IsEquivalenceEdge (stdSimplex.δ 0 ≫ τ) := by
  have hlast : (stdSimplex.δ (0 : Fin 3) ≫ τ) ≫ q = nerveEdge (𝟙 objM) := by
    rw [Category.assoc, hτ]
    change stdSimplex.δ (0 : Fin 3) ≫
      (SSet.yonedaEquiv (X := nerve LMObj)).symm (ComposableArrows.mk₂ actMor (𝟙 objM)) = _
    erw [stdSimplex.δ_comp_yonedaEquiv_symm, nerve.δ₀_mk₂_eq]
    rfl
  let f := stdSimplex.δ (0 : Fin 3) ≫ τ
  let e := Edge.mk' (SSet.yonedaEquiv f)
  have heq : SSet.yonedaEquiv.symm e.edge = f := Equiv.symm_apply_apply _ _
  have hvert : EdgeOver q e (𝟙 objM) := edgeOver_of_comp_eq e heq hlast
  let x := O.δ 1 (SSet.yonedaEquiv f)
  have hdeg : (e.map q).edge = LM.σ 0 (q.app (op ⦋0⦌) x) :=
    hvert.trans ((nerve.σ₀_mk₀_eq objM).symm.trans (congrArg (LM.σ 0) hvert.source.symm))
  have hf : IsCocartesianEdge q f ↔ IsEquivalenceEdge f := by
    constructor
    · intro hf
      exact (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct e).2
        (nonempty_invStruct_of_isCocartesianEdge e (heq.symm ▸ hf)
          ⟨(Edge.InvStruct.invStructId (q.app (op ⦋0⦌) x)).ofEq hdeg.symm⟩)
    · intro hf
      have : IsIso (HomotopyCategory.homMk e) := hf
      simpa only [heq] using isCocartesianEdge_of_isIso_homMk q e
  apply Iff.trans _ hf
  simp only [HigherToposTheory.isCocartesianEdge_iff_shared] at hc ⊢
  exact (LeanFormalizations.Quasicategories.isCocartesianEdge_last_iff_long_of_isCocartesianEdge_first
    q τ hc).symm

private theorem actionTriangle_of_algebraProjection {O : SSet.{u}} [O.Quasicategory]
    {q : O ⟶ LM.{u}} {mbar : LM.{u} ⟶ O} (hmbar : mbar ≫ q = 𝟙 _)
    (σA : (Δ[2] : SSet.{u}) ⟶ O) (hA : σA ≫ q = nerveTwoSimplex (𝟙 objAM) ρA)
    (hA₀ : stdSimplex.δ 0 ≫ σA = nerveEdge ρA ≫ mbar) :
    ∃ σ : (Δ[2] : SSet.{u}) ⟶ O, σ ≫ q = nerveTwoSimplex (𝟙 objAM) actMor ∧
      stdSimplex.δ 2 ≫ σ = stdSimplex.δ 2 ≫ σA ∧
      stdSimplex.δ 0 ≫ σ = nerveEdge actMor ≫ mbar := by
  apply exists_actionTriangle hmbar
  · rw [Category.assoc, hA]
    change stdSimplex.δ (2 : Fin 3) ≫
      (SSet.yonedaEquiv (X := nerve LMObj)).symm (ComposableArrows.mk₂ (𝟙 objAM) ρA) = _
    erw [stdSimplex.δ_comp_yonedaEquiv_symm, nerve.δ₂_mk₂_eq]
    rfl
  · have h₁ :
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
          stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) :=
      CosimplicialObject.δ_comp_δ stdSimplex (i := 0) (j := 1) (by decide)
    rw [← Category.assoc, h₁, Category.assoc, hA₀, ← Category.assoc, ← Category.assoc]
    congr 1
    exact (nerve.edgeMk ρA).δ_one_yonedaEquiv_symm.trans
      (nerve.edgeMk actMor).δ_one_yonedaEquiv_symm.symm

private theorem exists_actionFactorization {O : SSet.{u}} {q : O ⟶ LM.{u}}
    (hq : IsCocartesianFibration q) {v : (Δ[1] : SSet.{u}) ⟶ O}
    (hv : v ≫ q = nerveEdge actMor) :
    ∃ (c f : (Δ[1] : SSet.{u}) ⟶ O) (τ : (Δ[2] : SSet.{u}) ⟶ O),
      c ≫ q = nerveEdge actMor ∧ IsCocartesianEdge q c ∧
      τ ≫ q = nerveTwoSimplex actMor (𝟙 objM) ∧
      stdSimplex.δ 2 ≫ τ = c ∧ stdSimplex.δ 1 ≫ τ = v ∧ stdSimplex.δ 0 ≫ τ = f := by
  let g := Edge.mk' (SSet.yonedaEquiv v)
  have hg : EdgeOver q g actMor := edgeOver_of_comp_eq g (Equiv.symm_apply_apply _ _) hv
  obtain ⟨_, c, hc, hc'⟩ := exists_cocartesian_edge hq (nerve.edgeMk actMor) hg.source
  have hcOver : EdgeOver q c actMor := hc
  obtain ⟨base⟩ := (nerve.nonempty_compStruct_iff actMor (𝟙 objM) actMor).2 (Category.comp_id _)
  obtain ⟨f, hf, ⟨τ⟩⟩ := exists_edge_of_compStruct hc' g base hc hg
  have hfOver : EdgeOver q f (𝟙 objM) := hf
  refine ⟨SSet.yonedaEquiv.symm c.edge, SSet.yonedaEquiv.symm f.edge,
    SSet.yonedaEquiv.symm τ.simplex, ?_, hc', ?_, ?_, ?_, ?_⟩
  · exact (SSet.yonedaEquiv_symm_comp _ _).trans (congrArg _ hcOver)
  · exact (SSet.yonedaEquiv_symm_comp _ _).trans
      (congrArg _ (hcOver.app_simplex hfOver τ))
  · exact (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans (congrArg _ τ.d₂)
  · exact (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans
      ((congrArg _ τ.d₁).trans (Equiv.symm_apply_apply _ _))
  · exact (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans (congrArg _ τ.d₀)

end HABook
