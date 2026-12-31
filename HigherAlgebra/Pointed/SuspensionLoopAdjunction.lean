module

public import HigherAlgebra.Pointed.LoopFunctor
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
import HigherAlgebra.Quasicategories.SectionAdjunction
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.OppositeYonedaColimitEnlargement
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import LeanFormalizations.Quasicategories.FibrationDuality

/-!
# Suspension is left adjoint to loops

Let `Z` be the quasicategory of squares in `C` with zero objects at the vertices 10 and 01. A
functorial choice of suspension squares is left adjoint to the evaluation `Z ⟶ C` at 00, because a
suspension square is a left Kan extension of its span. Dually, a functorial choice of loop squares
is right adjoint to the evaluation at 11. The composite of the two adjunctions is the adjunction
between the suspension functor and the loop functor. It exists as soon as the two functors exist.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherAlgebra.Limits HigherAlgebra.Quasicategories
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse)
open SSet (opFunctor opObjEquiv)
open scoped Simplicial

universe u

namespace HigherAlgebra.Pointed

variable {C : SSet.{u}} [C.Quasicategory]

/-- Let `j : Z ⟶ Fun(Δ¹ × Δ¹, C)` be fully faithful with values in the squares with zero objects at
10 and 01. If a functorial choice of suspension squares factors as `f ≫ j`, then `f` is left adjoint
to the evaluation of `j` at 00. -/
private theorem isQuasicategoryLeftAdjoint_evalAtVertex {Z : SSet.{u}} [Z.Quasicategory]
    {j : Z ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C} (hj : SimplicialMap.IsFullyFaithful j)
    (hz : ∀ q : Z _⦋0⦌, ∃ X Y, IsZeroSquare X Y (j.app _ q)) {f : C ⟶ Z}
    (hf : IsSuspensionSection (f ≫ j)) :
    IsQuasicategoryLeftAdjoint f (j ≫ evalAtVertex (squareShapeVertex 0 0) C) := by
  have := quasicategory_ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1]) C
  refine isQuasicategoryLeftAdjoint_of_section
    ((Category.assoc _ _ _).symm.trans hf.comp_evalAtVertex_zero_zero) fun x q => ?_
  refine hasSimplicialHomotopyInverse_rightMappingSpaceMap_comp
    ((SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap
      j).1 hj _ _) ?_
  have hx := (hf.isSuspensionSquare x).isPushoutSquare
  obtain ⟨X, Y, hq⟩ := hz q
  obtain ⟨σ, hσ⟩ := (SSet.functionSpaceVertexEquiv _ C).surjective ((f ≫ j).app _ x)
  obtain ⟨τ, hτ⟩ := (SSet.functionSpaceVertexEquiv _ C).surjective (j.app _ q)
  rw [← hσ, Equiv.symm_apply_apply] at hx
  have h₁₀ := hq.one_zero.2
  have h₀₁ := hq.zero_one.2
  rw [← hτ, evalAtVertex_app_functionSpaceVertexEquiv] at h₁₀ h₀₁
  have h := hasSimplicialHomotopyInverse_rightMappingSpaceMap_evalAtVertex_zero_zero hx h₁₀ h₀₁
  rw [hσ, hτ] at h
  exact h

/-- **Suspension is left adjoint to loops.** Let `σ` be a functorial choice of suspension squares
and let `τ` be a functorial choice of loop squares in a quasicategory. Then the suspension functor
of `σ` is left adjoint to the loop functor of `τ`. -/
theorem isQuasicategoryLeftAdjoint_suspension_loopFunctor
    {σ τ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C} (hσ : IsSuspensionSection σ)
    (hτ : IsLoopSection τ) : IsQuasicategoryLeftAdjoint (suspension σ) (loopFunctor τ) := by
  have := quasicategory_ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1]) C
  let P : ObjectProperty ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C).HomotopyCategory := fun q =>
    ∃ X Y, IsZeroSquare X Y (SSet.HomotopyCategory.objEquiv q)
  let Z := HigherToposTheory.fullSubcategory _ P
  have hι : SimplicialMap.IsFullyFaithful Z.ι := isFullyFaithful_fullSubcategory_ι P
  have hZ (q : (Z : SSet.{u}) _⦋0⦌) : ∃ X Y, IsZeroSquare X Y (Z.ι.app _ q) :=
    (mem_fullSubcategory_obj_zero _ _).1 q.2
  let σ' : C ⟶ (Z : SSet.{u}) := SSet.Subcomplex.lift σ (range_le_fullSubcategory_of_vertices _ _
    fun x => ⟨_, _, (hσ.isSuspensionSquare x).toIsZeroSquare⟩)
  let τ' : C ⟶ (Z : SSet.{u}) := SSet.Subcomplex.lift τ (range_le_fullSubcategory_of_vertices _ _
    fun x => ⟨_, _, (hτ.isLoopSquare x).toIsZeroSquare⟩)
  have hσ' : σ' ≫ Z.ι = σ := SSet.Subcomplex.lift_ι _ _
  have hτ' : τ' ≫ Z.ι = τ := SSet.Subcomplex.lift_ι _ _
  have h₁ : IsQuasicategoryLeftAdjoint σ' (Z.ι ≫ evalAtVertex (squareShapeVertex 0 0) C) :=
    isQuasicategoryLeftAdjoint_evalAtVertex hι hZ (hσ'.symm ▸ hσ)
  -- The second adjunction is the first one for the opposite quasicategory.
  have h₂ : IsQuasicategoryLeftAdjoint (Z.ι ≫ evalAtVertex (squareShapeVertex 1 1) C) τ' := by
    have : C.op.Quasicategory := quasicategory_op
    have : (Z : SSet.{u}).op.Quasicategory := quasicategory_op
    have : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C).op.Quasicategory := quasicategory_op
    have := quasicategory_ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1]) C.op
    have hj : SimplicialMap.IsFullyFaithful (opFunctor.map Z.ι ≫ (squaresOpIso C).hom) := by
      rw [SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap]
      exact fun x y => hasSimplicialHomotopyInverse_rightMappingSpaceMap_comp
        ((SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap
          _).1 (SimplicialMap.isFullyFaithful_op hι) x y)
        (hasSimplicialHomotopyInverse_rightMappingSpaceMap_of_isIso _ _ _)
    have h := isQuasicategoryLeftAdjoint_evalAtVertex hj (fun q => by
      obtain ⟨q, rfl⟩ := opObjEquiv.symm.surjective q
      obtain ⟨X, Y, h⟩ := hZ q
      exact ⟨_, _, isZeroSquare_squaresOpIso_iff.2 h⟩) (f := opFunctor.map τ') (by
        have h := hτ.isSuspensionSection_oppositeSection
        rwa [oppositeSection, ← hτ', Functor.map_comp, Category.assoc] at h)
    rw [Category.assoc, squaresOpIso_hom_comp_evalAtVertex, ← Functor.map_comp] at h
    exact isQuasicategoryLeftAdjoint_of_op h
  have h := isQuasicategoryLeftAdjoint_comp _ _ _ _ h₁ h₂
  rwa [← Category.assoc, ← Category.assoc, hσ', hτ'] at h

end HigherAlgebra.Pointed
