module

public import HigherToposTheory.Chapter1.FullSubcategory

/-!
# Maps to a full simplicial subset

A map factors through a full simplicial subset exactly when it sends every vertex to an object of
the subset. The factorization is then unique.
-/

public section

open CategoryTheory Opposite HigherToposTheory
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

/-- A map factors uniquely through the full simplicial subset on the objects with the property `P`
exactly when its values at the vertices have this property. -/
theorem existsUnique_comp_fullSubcategory_ι_iff {K X : SSet.{u}}
    (P : ObjectProperty X.HomotopyCategory) (g : K ⟶ X) :
    (∃! h : K ⟶ (fullSubcategory X P : SSet.{u}), h ≫ (fullSubcategory X P).ι = g) ↔
      ∀ k : K _⦋0⦌, P (SSet.HomotopyCategory.mk (g.app (op ⦋0⦌) k)) := by
  constructor
  · rintro ⟨h, rfl, -⟩ k
    exact (mem_fullSubcategory_obj_zero _ _).1 (h.app (op ⦋0⦌) k).property
  · exact fun h ↦ ⟨SSet.Subcomplex.lift g (range_le_fullSubcategory_of_vertices _ _ h),
      SSet.Subcomplex.lift_ι _ _, fun h' e ↦ by
        rw [← cancel_mono (fullSubcategory X P).ι, e, SSet.Subcomplex.lift_ι]⟩

end HigherAlgebra.Quasicategory
