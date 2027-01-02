module

public import HigherToposTheory.Chapter4.Idempotents
public import HigherToposTheory.Chapter5.SectionsOverFinitePosets
import HigherAlgebra.Quasicategory.DiscreteFunctionSpaces

/-!
# Sections over discrete simplicial sets

Let `q : X ⟶ S` be a map of simplicial sets, and let `a` be a map from the nerve of a discrete
category to `S`. A lift of `a` to `X` is a family of objects of the fibers of `q`. We show this for
simplicial sets of sections: evaluation at all vertices is an isomorphism to the product of the
fibers (`isIso_piLift_sectionSpaceEval`).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed SSet
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {S X : SSet.{u}} {q : X ⟶ S}

/-- Sections over a discrete simplicial set are families of objects of the fibers. -/
theorem isIso_piLift_sectionSpaceEval {J : Type u} {a : nerve (Discrete J) ⟶ S}
    {x : J → ((Δ[0] : SSet.{u}) ⟶ S)}
    (hx : ∀ j, SSet.const (nerveVertex (Discrete.mk j)) ≫ a = x j) :
    IsIso (Pi.lift fun j ↦ sectionSpaceEval q a _ (hx j)) := by
  have hX := isIso_piLift_evalAtVertex_discrete (J := J) (D := X)
  have hS := isIso_piLift_evalAtVertex_discrete (J := J) (D := S)
  have hS' {K : SSet.{u}} {f g : K ⟶ (ihom (nerve (Discrete J))).obj S}
      (h : ∀ j, f ≫ evalAtVertex (nerveVertex (Discrete.mk j)) S =
        g ≫ evalAtVertex (nerveVertex (Discrete.mk j)) S) : f = g := by
    rw [← cancel_mono (Pi.lift fun j : J ↦ evalAtVertex (nerveVertex (Discrete.mk j)) S)]
    exact Pi.hom_ext _ _ fun j ↦ by simpa using h j
  let t : (∏ᶜ fun j ↦ pullback q (x j)) ⟶ (ihom (nerve (Discrete J))).obj X :=
    Pi.lift (fun j ↦ Pi.π _ j ≫ pullback.fst _ _) ≫
      inv (Pi.lift fun j : J ↦ evalAtVertex (nerveVertex (Discrete.mk j)) X)
  have ht (j : J) : t ≫ evalAtVertex (nerveVertex (Discrete.mk j)) X =
      Pi.π _ j ≫ pullback.fst _ _ := by
    rw [← Limits.Pi.lift_comp_π (fun j : J ↦ evalAtVertex (nerveVertex (Discrete.mk j)) X) j,
      Category.assoc, IsIso.inv_hom_id_assoc, Limits.Pi.lift_comp_π]
  refine ⟨pullback.lift t (stdSimplex.isTerminalObj₀.from _) (hS' fun j ↦ ?_), ?_, ?_⟩
  · rw [Category.assoc, ihom_map_comp_evalAtVertex, reassoc_of% ht, pullback.condition,
      Category.assoc, functionSpaceDiagramPoint_comp_evalAtVertex, hx, ← Category.assoc]
    exact congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  · refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, pullback.lift_fst, Category.id_comp,
      ← cancel_mono (Pi.lift fun j : J ↦ evalAtVertex (nerveVertex (Discrete.mk j)) X)]
    refine Pi.hom_ext _ _ fun j ↦ ?_
    simp only [Category.assoc, Limits.Pi.lift_comp_π, ht, Limits.Pi.lift_comp_π_assoc,
      sectionSpaceEval_fst]
  · refine Pi.hom_ext _ _ fun j ↦ pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    simp only [Category.assoc, Limits.Pi.lift_comp_π, Category.id_comp]
    rw [sectionSpaceEval_fst, pullback.lift_fst_assoc, ht]

end HigherAlgebra.Quasicategory
