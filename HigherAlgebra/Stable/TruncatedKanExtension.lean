module

public import HigherAlgebra.SimplexCategory.KanExtensionOnFaces
public import HigherAlgebra.Stable.StableQuasicategory
import HigherAlgebra.Stable.Cubes

/-!
# Kan extensions of truncated augmented simplicial objects

Let `C` be a stable quasicategory. For functors to `C` from the opposite of the category of the
finite ordinals `[k]` with `-1 ≤ k ≤ n`, left Kan extensions from the objects with `0 ≤ k` are the
same as right Kan extensions from the objects with `k ≤ n - 1`
(`isPointwiseLeftKan_iff_isPointwiseRightKan_truncated`).

Both conditions depend only on the restriction to the faces of the `n`-simplex. The faces, with the
empty face, form a cube of dimension `n + 1`. The first condition says that this cube is a colimit
diagram, and the second condition says that it is a limit diagram. In a stable quasicategory these
are equivalent.
-/

public section

open CategoryTheory Opposite HigherToposTheory SSet
open HigherAlgebra.Limits HigherAlgebra.SimplexCategory HigherAlgebra.SimplicialSet
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

/-- Let `F` be a functor from the opposite of the category of the ordinals `[k]` with `-1 ≤ k ≤ n`
to a stable quasicategory. Then `F` is a left Kan extension of its restriction to the objects with
`0 ≤ k` if and only if it is a right Kan extension of its restriction to the objects with
`k ≤ n - 1`. -/
theorem isPointwiseLeftKan_iff_isPointwiseRightKan_truncated {C : SSet.{u}} [C.Quasicategory]
    (hC : IsStable C) {n : ℕ} (F : nerve (AugmentedTruncatedOp.{u} n) ⟶ C) :
    IsPointwiseLeftKan (fun x ↦ 0 ≤ truncatedDegree x) F ↔
      IsPointwiseRightKan (fun x ↦ truncatedDegree x ≤ n - 1) F := by
  obtain ⟨e, h₁, h₀⟩ := Face.exists_iso_cube.{u} n
  obtain ⟨K, g, hg⟩ := isRightConePoint_cubeVertex.{u} (n + 1)
  obtain ⟨L, g', hg'⟩ := isLeftConePoint_cubeVertex.{u} (n + 1)
  rw [isPointwiseLeftKan_iff_isColimitConeAt_faces,
    isPointwiseRightKan_iff_isLimitDiagram_faces (e := g' ≪≫ e.symm)
      (by rw [Iso.trans_hom, reassoc_of% hg', Iso.symm_hom, ← h₀]; simp),
    isColimitConeAt_iff (e := g ≪≫ e.symm)
      (by rw [Iso.trans_hom, reassoc_of% hg, Iso.symm_hom, ← h₁]; simp),
    Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc]
  exact isColimitDiagram_cube_iff_isLimitDiagram hC hg hg' _

end HigherAlgebra.Stable
