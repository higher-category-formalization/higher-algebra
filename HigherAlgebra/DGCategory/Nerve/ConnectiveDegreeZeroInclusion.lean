module

public import HigherAlgebra.DGCategory.Nerve.DegreeZeroInclusion

/-!
# The inclusion in degree zero and the connective part

Let `A` be an abelian category, and let `M` be the nerve of the complexes of projective objects of
`A` that vanish in low degrees. The inclusion of the projective objects in degree zero has values in
the connective part of `M`. So there is exactly one such map from the nerve of the projective
objects to the connective part. We also write the family of a chain of projective objects in each
degree.
-/

public section

open CategoryTheory CategoryTheory.Limits Finset Opposite HigherToposTheory HigherAlgebra.Homology
open scoped Simplicial

universe v u

namespace HigherAlgebra.DGCategory.NerveModel

variable {A : Type u} [Category.{v} A] [Abelian A]
  {M : (fullChainComplexDGCategory (boundedBelow (isProjective A).FullSubcategory)).NerveModel}

/-- The condition for the inclusion in degree zero, with the values of the family in each degree.
The elements of degree zero are the composites of the chain, and the other elements are zero. -/
theorem isDegreeZeroInclusion_iff
    {j : (CategoryTheory.nerve (isProjective A).FullSubcategory : SSet.{max u v}) ⟶ M.toSSet} :
    M.IsDegreeZeroInclusion j ↔
      ∀ (n : ℕ) (s : ComposableArrows (isProjective A).FullSubcategory n),
        (M.equiv n (j.app (op ⦋n⦌) s)).1 =
          ⟨fun i ↦ (degreeZeroComplex A).obj (s.obj i), fun I {a b m} h k ↦ if hm : m = 0 then
            ((HomologicalComplex.single _ (.down ℤ) 0).map (s.map (homOfLE h.2.2.1.le))).f k ≫
              (HomologicalComplex.XIsoOfEq _ (by lia)).hom else 0⟩ := by
  refine forall₂_congr fun n s ↦ Eq.congr_right ?_
  rw [ofComposableArrows_fullChainMapEquivZeroCycles]
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext I a b m h k
  have h' := h.2.2.2.2
  by_cases hm : m = 0
  · refine (dite_eq_left (by lia)).trans (Eq.symm ?_)
    exact dite_eq_left hm
  · refine (dite_eq_right (by lia)).trans (Eq.symm ?_)
    exact dite_eq_right hm

/-- The inclusion in degree zero has values in the connective part. -/
theorem IsDegreeZeroInclusion.range_le
    {j : (CategoryTheory.nerve (isProjective A).FullSubcategory : SSet.{max u v}) ⟶ M.toSSet}
    (hj : M.IsDegreeZeroInclusion j) :
    SSet.Subcomplex.range j ≤ fullSubcategory M.toSSet M.connective :=
  range_le_fullSubcategory_of_vertices _ _ fun x ↦ (hj.mem_heart (SSet.HomotopyCategory.mk x)).1

/-- The inclusion in degree zero factors through the connective part. -/
theorem IsDegreeZeroInclusion.exists_comp_ι
    {j : (CategoryTheory.nerve (isProjective A).FullSubcategory : SSet.{max u v}) ⟶ M.toSSet}
    (hj : M.IsDegreeZeroInclusion j) :
    ∃ j₀ : (CategoryTheory.nerve (isProjective A).FullSubcategory : SSet.{max u v}) ⟶
        (fullSubcategory M.toSSet M.connective : SSet.{max u v}),
      j₀ ≫ (fullSubcategory M.toSSet M.connective).ι = j :=
  ⟨SSet.Subcomplex.lift _ hj.range_le, SSet.Subcomplex.lift_ι _ _⟩

variable (M) in
/-- There is exactly one inclusion in degree zero with values in the connective part. -/
theorem existsUnique_isDegreeZeroInclusion_connective :
    ∃! j₀ : (CategoryTheory.nerve (isProjective A).FullSubcategory : SSet.{max u v}) ⟶
        (fullSubcategory M.toSSet M.connective : SSet.{max u v}),
      M.IsDegreeZeroInclusion (j₀ ≫ (fullSubcategory M.toSSet M.connective).ι) := by
  obtain ⟨j, hj, h⟩ := M.existsUnique_isDegreeZeroInclusion
  obtain ⟨j₀, rfl⟩ := hj.exists_comp_ι
  exact ⟨j₀, hj, fun j₁ h₁ ↦ (cancel_mono _).1 (h _ h₁)⟩

end HigherAlgebra.DGCategory.NerveModel
