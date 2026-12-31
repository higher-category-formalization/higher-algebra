module

public import HASpec.Ch01.S04.S02.I001
import HigherAlgebra.Excision.Reduction
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences

open CategoryTheory MonoidalClosed Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsFinal)
open HigherAlgebra.Excision SimplicialMap
open scoped Simplicial

universe u

/-- HA Definition 1.4.2.1. Excision and reduction separately span full subcategories,
and their conjunction spans the intersection. -/
public theorem HABook.reducedExcisiveFunctors : HASpec.reducedExcisiveFunctors.{u} := by
  intro C D _ _ Spanned Exc Red
  let sub (P : (C ⟶ D) → Prop) := fullSubcategory ((ihom C).obj D) fun X ↦
    P ((functionSpaceVertexEquiv C D).symm (HomotopyCategory.objEquiv X))
  have span (P Q : (C ⟶ D) → Prop) (e : ∀ F, P F ↔ Q F) : Spanned (sub P) Q := by
    refine ⟨fullSubcategory_quasicategory _, fun K g ↦ ⟨?_, ?_⟩⟩
    · rintro ⟨h, rfl, -⟩ k
      exact (e _).mp ((mem_fullSubcategory_obj_zero _ _).mp (h.app (op ⦋0⦌) k).property)
    · intro hg
      have hr : Subcomplex.range g ≤ sub P :=
        range_le_fullSubcategory_of_vertices _ g fun k ↦ (e _).mpr (hg k)
      exact ⟨Subcomplex.lift g hr, rfl, fun h hh ↦ (cancel_mono (sub P).ι).mp hh⟩
  have red (t : C _⦋0⦌) (ht : IsFinal C t) (F : C ⟶ D) : IsReduced F ↔ Red t F := by
    unfold HigherAlgebra.Excision.IsReduced Red
    simp only [← isHFinal_iff_isFinal]
    exact preservesFinal_iff F ((isHFinal_iff_isFinal t).mpr ht)
  refine ⟨fun _ ↦ ⟨fun _ ↦ Iff.rfl, span IsExcisive Exc fun _ ↦ Iff.rfl⟩,
    fun t ht ↦ ⟨red t ht, span IsReduced (Red t) (red t ht)⟩, ?_⟩
  intro _ t ht
  refine ⟨rfl, ?_⟩
  have hinter : HigherAlgebra.Excision.reducedExcisiveFunctors C D =
      sub (fun F ↦ IsExcisive F ∧ IsReduced F) := by
    ext d x
    exact forall_and.symm
  rw [hinter]
  exact span _ _ fun F ↦ and_congr Iff.rfl (red t ht F)
