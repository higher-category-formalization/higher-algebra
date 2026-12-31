module

public import HigherToposTheory.Chapter3.CartesianExponentials
public import LeanFormalizations.Quasicategories.InitialObjects
import HigherAlgebra.Limits.ArrowKanExtension
import HigherAlgebra.Quasicategories.MappingSpaceEquivalences
import HigherToposTheory.Chapter7.CompactGlobalSectionsMate
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import HigherToposTheory.Chapter7.PresheafProductTopoi

/-!
# Maps out of an arrow with initial source

Let `X` be an ∞-category, and let `F` be an arrow of `X` whose source is an initial object.
Evaluation at the target gives an equivalence from the maps `F ⟶ G` in the ∞-category of arrows to
the maps between the targets (`hasSimplicialHomotopyInverse_evalAtVertex_one`). The reason is that
`F` is a left Kan extension of its restriction to the vertex `1` of the interval
(`HigherAlgebra.Limits.isPointwiseLeftKan_targetVertex_iff`).

The corresponding statement for evaluation at the source, where `F` is a constant arrow, is
`hasSimplicialHomotopyInverse_cylinderMappingFiberMap_evalAtVertex_zero`.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite
open HigherAlgebra.Limits (targetVertex isPointwiseLeftKan_targetVertex_iff)
open HigherToposTheory hiding rightMappingSpaceMap rightMappingSpace
open HigherToposTheory.CompactGlobalSectionsMate
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpaceMap
  IsInitial)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategories

variable {X : SSet.{u}} [X.Quasicategory]

private noncomputable def lastInclusion :
    (Δ[0] : SSet.{u}) ⟶ (HigherToposTheory.fullSubcategory _ targetVertex : SSet.{u}) :=
  SSet.Subcomplex.lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1))
    (range_le_fullSubcategory_of_vertices _ _ fun _ ↦ rfl)

private instance : IsIso lastInclusion.{u} := by
  refine ⟨SSet.stdSimplex.isTerminalObj₀.from _, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _, ?_⟩
  rw [← cancel_mono (HigherToposTheory.fullSubcategory _ _).ι]
  ext n x
  refine SSet.stdSimplex.ext _ _ fun j ↦ ?_
  have h := (mem_fullSubcategory_obj _ _).1 x.2 (SimplexCategory.const ⦋0⦌ n.unop j)
  exact (congrArg (fun z : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ SSet.stdSimplex.obj₀Equiv z) h).symm

private theorem equivalence_eval_point (F G : ((ihom (Δ[0] : SSet.{u})).obj X) _⦋0⦌) :
    HasSimplicialHomotopyInverse
      (rightMappingSpaceMap (evalAtVertex (SSet.stdSimplex.obj₀Equiv.symm 0) X) F G) := by
  have := PresheafProductTopoi.isIso_evalAtVertex_of_hom_ext (C := X)
    (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u}) _⦋0⦌)
    fun f g ↦ SSet.stdSimplex.isTerminalObj₀.hom_ext f g
  exact hasSimplicialHomotopyInverse_rightMappingSpaceMap_of_isIso _ _ _

/-- Let `F` be an arrow with initial source. Evaluation at the target is an equivalence on the maps
from `F` to every arrow. -/
theorem hasSimplicialHomotopyInverse_evalAtVertex_one {F : (Δ[1] : SSet.{u}) ⟶ X}
    (hF : IsInitial X (F.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)))
    (G : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌) : HasSimplicialHomotopyInverse
      (rightMappingSpaceMap (evalAtVertex (SSet.stdSimplex.obj₀Equiv.symm 1) X)
        (SSet.functionSpaceVertexEquiv _ X F) G) := by
  obtain ⟨G, rfl⟩ := (SSet.functionSpaceVertexEquiv _ X).surjective G
  have (K : SSet.{u}) := quasicategory_ihom K X
  have hE : (pre (HigherToposTheory.fullSubcategory _ targetVertex.{u}).ι).app X ≫
      (pre lastInclusion).app X ≫ evalAtVertex (SSet.stdSimplex.obj₀Equiv.symm 0) X =
        evalAtVertex (SSet.stdSimplex.obj₀Equiv.symm 1) X := by
    rw [pre_app_comp_evalAtVertex, pre_app_comp_evalAtVertex]
    rfl
  have h (K L : SSet.{u}) (f : K ⟶ L) [IsIso f] : IsIso ((pre f).app X) :=
    inferInstanceAs (IsIso ((internalHom.map f.op).app X))
  rw [← hE]
  refine hasSimplicialHomotopyInverse_rightMappingSpaceMap_comp ?_
    (hasSimplicialHomotopyInverse_rightMappingSpaceMap_comp
      (hasSimplicialHomotopyInverse_rightMappingSpaceMap_of_isIso _ _ _)
      (equivalence_eval_point _ _))
  exact hasSimplicialHomotopyInverse_rightMappingSpaceMap_of_geometric
    (simplicialGeometricWeakEquivalences_of_trivialKanFibrations
      (trivialKanFibrations_rightMappingSpace_pre_of_isPointwiseLeftKan targetVertex F G
        ((isPointwiseLeftKan_targetVertex_iff F).2 hF)))

end HigherAlgebra.Quasicategories
