module

public import HigherAlgebra.Module.FreeLeftModules.Extension
-- for the images of equivalences and the coCartesian edges in a composite
import all HigherAlgebra.Module.FreeLeftModules.Extension

/-!
# Free left modules and equivalences of modules

Let `M` be a module with an arrow `lam` from `M₀` to its underlying object, and let `f : M ⟶ M'` be
an equivalence of modules. If `lam` exhibits `M` as the free module on `M₀`, then the composite of
`lam` and `f` exhibits `M'` as the free module on `M₀` (`FreeModulePattern.IsFree.of_isIso`).
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory Limits MonoidalClosed MonoidalCategory Opposite SSet
open HigherAlgebra.Nerve (WithIsolatedPoint restrictedValue valueMap)
open HigherToposTheory (nerveVertex overMappingSpace)
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom
  functionSpaceDiagramPoint)
open SSet.HomotopyCategory (homMk homMk_comp_homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Module

variable {C L P : Type u} [SmallCategory C] [SmallCategory L] [SmallCategory P]
  {r : L ⥤ FinitePointed.{u}} {i : P ⥤ L} {G : WithIsolatedPoint C ⥤ P}
  {X : SSet.{u}} [X.Quasicategory] {q : X ⟶ nerve L}
  {a : nerve C ⟶ nerve L} {v : (nerve L) _⦋0⦌}
  {res : overMappingSpace (Over.mk (𝟙 (nerve L))) (Over.mk q) ⟶
    overMappingSpace (Over.mk (nerveMap i)) (Over.mk q)}
  {κ₁ : overMappingSpace (Over.mk (nerveMap i)) (Over.mk q) ⟶
    overMappingSpace (Over.mk a) (Over.mk q)}
  {κ₂ : overMappingSpace (Over.mk (nerveMap i)) (Over.mk q) ⟶
    pullback q (SSet.const v : (Δ[0] : SSet.{u}) ⟶ nerve L)}

/-- Let `α` be an edge from `F` to the restriction of `M` and `f : M ⟶ M'` an equivalence. If the
condition of a left Kan extension holds for `α`, then it holds for the composite of `α` and `f`. -/
private theorem FreeModulePattern.IsCocartesianAt.comp_isIso [InnerFibration q]
    (H : FreeModulePattern r i G)
    (hres : res ≫ pullback.fst ((ihom _).map q) (functionSpaceDiagramPoint (nerveMap i)) =
      pullback.fst ((ihom _).map q) (functionSpaceDiagramPoint (𝟙 _)) ≫ (pre (nerveMap i)).app X)
    {F : (overMappingSpace (Over.mk (nerveMap i)) (Over.mk q)) _⦋0⦌}
    {M M' : (overMappingSpace (Over.mk (𝟙 (nerve L))) (Over.mk q)) _⦋0⦌}
    {α : Edge F (res.app (op ⦋0⦌) M)} {α' : Edge F (res.app (op ⦋0⦌) M')} {f : Edge M M'}
    (hf : IsIso (homMk f)) (τ : Edge.CompStruct α (f.map res) α') {x : L}
    (h : H.IsCocartesianAt hres α x) : H.IsCocartesianAt hres α' x := by
  obtain ⟨e, ⟨σ⟩⟩ := exists_compStruct (restrictedValue hres α (H.T x)) (valueMap M (H.ε x))
  obtain ⟨e', ⟨σ'⟩⟩ := exists_compStruct (restrictedValue hres α' (H.T x)) (valueMap M' (H.ε x))
  have he := (hasCocartesianComposite_iff (homMk_comp_homMk σ)).1 h
  have hx := isIso_homMk_map (overEvaluation (𝟙 _) q (nerveVertex x)) hf
  refine (hasCocartesianComposite_iff (homMk_comp_homMk σ')).2
    ((isCocartesianEdge_iff_of_comp ?_ he).1 (isCocartesianEdge_of_isIso_homMk q
      (f.map (overEvaluation (𝟙 _) q (nerveVertex x)))))
  rw [← homMk_comp_homMk σ, ← homMk_comp_homMk σ', Category.assoc,
    Nerve.homMk_valueMap_naturality f (H.ε x), ← Nerve.homMk_restrictedValue_comp hres τ,
    Category.assoc]

/-- Let `lam` exhibit `M` as the free module on `M₀`, and let `f : M ⟶ M'` be an equivalence. Then
the composite of `lam` and `f` exhibits `M'` as the free module on `M₀`. -/
theorem FreeModulePattern.IsFree.of_isIso [InnerFibration q] {H : FreeModulePattern r i G}
    [(overMappingSpace (Over.mk (nerveMap i)) (Over.mk q)).Quasicategory]
    [(overMappingSpace (Over.mk a) (Over.mk q)).Quasicategory]
    {hres : res ≫ pullback.fst ((ihom _).map q) (functionSpaceDiagramPoint (nerveMap i)) =
      pullback.fst ((ihom _).map q) (functionSpaceDiagramPoint (𝟙 _)) ≫ (pre (nerveMap i)).app X}
    {M M' : (overMappingSpace (Over.mk (𝟙 (nerve L))) (Over.mk q)) _⦋0⦌}
    {M₀ : (pullback q (SSet.const v : (Δ[0] : SSet.{u}) ⟶ nerve L)) _⦋0⦌}
    {lam : Edge M₀ ((res ≫ κ₂).app (op ⦋0⦌) M)} {lam' : Edge M₀ ((res ≫ κ₂).app (op ⦋0⦌) M')}
    (hlam : H.IsFree κ₁ hres lam) {f : Edge M M'} (hf : IsIso (homMk f))
    (h : homMk lam ≫ homMk (f.map (res ≫ κ₂)) = homMk lam') : H.IsFree κ₁ hres lam' := by
  obtain ⟨S, hS⟩ := hlam
  obtain ⟨α', ⟨τ⟩⟩ := exists_compStruct S.arrow (f.map res)
  have h₁ : IsIso (homMk (f.map (res ≫ κ₁))) := isIso_homMk_map _ hf
  have hβ := S.isIso_β₁
  obtain ⟨β, hβ'⟩ : ∃ β : Edge ((res ≫ κ₁).app (op ⦋0⦌) M') (κ₁.app (op ⦋0⦌) S.F),
      homMk β = @inv _ _ _ _ (homMk (f.map (res ≫ κ₁))) h₁ ≫ homMk S.β₁ := by
    obtain ⟨β, hβ'⟩ := exists_edge_of_homotopyCategory_hom
      (@inv _ _ _ _ (homMk (f.map (res ≫ κ₁))) h₁ ≫ homMk S.β₁)
    exact ⟨β, hβ'⟩
  have k₁ : homMk (S.arrow.map κ₁) ≫ homMk (f.map (res ≫ κ₁)) = homMk (α'.map κ₁) :=
    homMk_comp_homMk (τ.map κ₁)
  have k₂ : homMk (S.arrow.map κ₂) ≫ homMk (f.map (res ≫ κ₂)) = homMk (α'.map κ₂) :=
    homMk_comp_homMk (τ.map κ₂)
  refine ⟨⟨S.F, S.preservesInert, α', β, S.β₂, ?_, S.isIso_β₂, ?_, ?_⟩,
    FreeModulePattern.IsCocartesianAt.comp_isIso H hres hf τ hS⟩
  · exact hβ' ▸ @IsIso.comp_isIso _ _ _ _ _ _ _ (@IsIso.inv_isIso _ _ _ _ _ h₁) hβ
  · have h₂ : homMk S.β₁ ≫ homMk (α'.map κ₁) = homMk (f.map (res ≫ κ₁)) :=
      (congrArg (homMk S.β₁ ≫ ·) k₁.symm).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ homMk (f.map (res ≫ κ₁))) S.comp₁).trans (Category.id_comp _)))
    refine (congrArg (· ≫ homMk (α'.map κ₁)) hβ').trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) h₂).trans ?_))
    exact @IsIso.inv_hom_id _ _ _ _ _ h₁
  · exact (congrArg (homMk S.β₂ ≫ ·) k₂.symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ homMk (f.map (res ≫ κ₂))) S.comp₂).trans h))

end HigherAlgebra.Module
