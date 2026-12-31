module

public import HigherAlgebra.Quasicategory.MappingSpaceOver
public import LeanFormalizations.Quasicategories.WeakContractibility
import HigherToposTheory.Chapter5.FilteredContractible

/-!
# Mapping spaces over an arrow for faithful functors

For a faithful functor the lifts of an arrow between fixed objects are unique when they exist.
The corresponding part of the right mapping space of the nerve is discrete, so a single lift
makes it a point.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (IsWeaklyContractible rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

/-- For the nerve of a faithful functor, the mapping space between two objects over a specified
arrow is weakly contractible exactly when the arrow lifts between those objects. -/
theorem isWeaklyContractible_mappingSpaceOver_nerveMap_iff
    {E C : Type u} [SmallCategory E] [SmallCategory C] (F : E ⥤ C) [F.Faithful]
    (a b : E) (f : F.obj a ⟶ F.obj b) :
    IsWeaklyContractible (mappingSpaceOver (nerveMap.{u, u} F) (nerveEquiv.symm a)
      (nerveEquiv.symm b) f : SSet.{u}) ↔ ∃ g : a ⟶ b, F.map g = f := by
  let A : SSet.{u} := mappingSpaceOver (nerveMap.{u, u} F) (nerveEquiv.symm a) (nerveEquiv.symm b) f
  let e := rightMappingSpaceVertexEquiv (X := nerve E) (nerveEquiv.symm a) (nerveEquiv.symm b)
  have lift (s : A _⦋0⦌) : ∃ g : a ⟶ b, F.map g = f ∧ nerve.edgeMk g = e s.val := by
    obtain ⟨g, hg⟩ := nerve.edgeMk_surjective (e s.val)
    have h := mem_mappingSpaceOver_zero.1 s.property
    change EdgeOver (nerveMap.{u, u} F) (e s.val) f at h
    rw [← hg] at h
    exact ⟨g, mk₁_injective ((nerveMap_app_mk₁ F g).symm.trans h), hg⟩
  constructor
  · intro h
    obtain ⟨s⟩ := HigherToposTheory.IsWeaklyContractible.nonempty
      ((HigherToposTheory.isWeaklyContractible_iff_shared A).2 h)
    obtain ⟨g, hg, -⟩ := lift s
    exact ⟨g, hg⟩
  · rintro ⟨g, rfl⟩
    let v : A _⦋0⦌ := by
      refine ⟨e.symm (nerve.edgeMk g), mem_mappingSpaceOver_zero.2 ?_⟩
      change EdgeOver (nerveMap.{u, u} F) (e (e.symm (nerve.edgeMk g))) (F.map g)
      rw [Equiv.apply_symm_apply]
      exact nerveMap_app_mk₁ F g
    have unique (s t : A _⦋0⦌) : s = t := by
      obtain ⟨i, hi, si⟩ := lift s
      obtain ⟨j, hj, tj⟩ := lift t
      exact Subtype.ext (e.injective (si.symm.trans
        ((congrArg nerve.edgeMk (F.map_injective (hi.trans hj.symm))).trans tj)))
    -- Every simplex is the degeneracy of any one of its vertices.
    have collapse {n : SimplexCategoryᵒᵖ} (s : A.obj n) :
        A.map (SimplexCategory.const n.unop ⦋0⦌ 0).op v = s := by
      rw [unique v (A.map (SimplexCategory.const ⦋0⦌ n.unop 0).op s),
        ← ConcreteCategory.comp_apply, ← Functor.map_comp]
      exact (show A.map _ s = A.map (𝟙 n) s from
        Subtype.ext (rightMappingSpace_nerve_map_eq _ _ s.val)).trans (by simp)
    have : IsIso (terminal.from A) :=
      ⟨⟨SSet.const v, by
        ext n s
        exact collapse s, terminal.hom_ext _ _⟩⟩
    unfold IsWeaklyContractible
    infer_instance

end HigherAlgebra.Quasicategory
