module

public import HASpec.Ch02.S04.S01.I008
import HigherAlgebra.Operad.Cartesian.SymmetricMonoidalFunctors

public section

open CategoryTheory HigherAlgebra.Operad Opposite SSet
open scoped Simplicial

universe u

namespace HABook

/-- Higher Algebra, Corollary 2.4.1.8. Symmetric monoidal functors from a Cartesian symmetric
monoidal ∞-category to `D×` are the functors between the underlying ∞-categories that preserve
finite products. A Cartesian symmetric monoidal ∞-category with underlying ∞-category `C` is
equivalent to `C×`. -/
theorem cartesianSymmetricMonoidalFunctors : HASpec.cartesianSymmetricMonoidalFunctors.{u} := by
  intro X D _ _ p C jC h hC hD
  have h' : IsCartesianMonoidal p := fun e T K₀ H₀ K H hK₀ hH₀ hK hH ↦
    h.2 e T K₀ H₀ K H
      ⟨fun i ↦ i.down.elim0, hK₀.isCocartesianFamily.1, hK₀.isCocartesianFamily.2⟩ hH₀
      ⟨fun i ↦ ⟨⟨(hK.isCocartesianFamily_ρ i).1, (hK.isCocartesianFamily_ρ i).2⟩, hK.ι₀_comp i,
        hK.ι₁_comp i⟩, hK.isCocartesianFamily.1, hK.isCocartesianFamily.2⟩ hH
  have hP {B E : SSet.{u}} [B.Quasicategory] {q : E ⟶ HigherAlgebra.FinitePointed.nerve.{u}}
      (ev : Limits.pullback q
        (nerveMap HigherAlgebra.FinitePointed.ChosenSubset.projection.{u}) ⟶ B)
      (w : E.HomotopyCategory) := (productObjects_iff (ev := ev) w
    (N := (q.app (op ⦋0⦌) (HomotopyCategory.objEquiv w)).obj 0) (ComposableArrows.ext₀ rfl)).symm
  refine ⟨fun E q ev h₁ ↦ ⟨?_, fun G ↦ ?_⟩, fun E q ev h₁ ↦ ?_⟩
  · exact IsSubsetDiagramObject.isFullyFaithful_restrictSymmetricMonoidal h₁ (hP ev) h' h.1.1 h.1.2
  · exact IsSubsetDiagramObject.essImage_restrictSymmetricMonoidal_iff h₁ (hP ev) h' h.1.1 h.1.2 G
  · exact IsSubsetDiagramObject.exists_symmetricMonoidal_equivalence h₁ (hP ev) h' h.1.1 h.1.2 hC

end HABook
