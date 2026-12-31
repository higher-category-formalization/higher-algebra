module

public import HASpec.Ch02.S04.S01.I007
import HigherAlgebra.Operad.Cartesian.Algebras

public section

open CategoryTheory HigherAlgebra.Operad Opposite SSet
open scoped Simplicial

universe u

namespace HABook

/-- Higher Algebra, Proposition 2.4.1.7. Maps of ∞-operads to `D×` are lax Cartesian structures, and
symmetric monoidal functors to `D×` are weak Cartesian structures. -/
theorem cartesianStructureAlgebras : HASpec.cartesianStructureAlgebras.{u} := by
  intro O D _ _ r hr _
  refine ⟨⟨_, _, _, isSubsetDiagramObject_classifier D⟩, fun E q ev h ↦ ?_⟩
  have hP (w : E.HomotopyCategory) := (productObjects_iff (ev := ev) w
    (N := (q.app (op ⦋0⦌) (HomotopyCategory.objEquiv w)).obj 0) (ComposableArrows.ext₀ rfl)).symm
  refine ⟨?_, fun hr' ↦ ?_⟩
  · have key := IsSubsetDiagramObject.exists_trivialKanFibrations_isOperadMap h hP hr.1
    rw [show IsOperadMonoid (C := D) r = _ from
      funext fun _ ↦ propext isOperadMonoid_iff_isProductCone] at key
    exact key
  · have key := IsSubsetDiagramObject.exists_trivialKanFibrations_symmetricMonoidal h hP hr hr'.1
    rw [show IsWeakCartesianStructure (D := D) r = _ from
      funext fun _ ↦ propext (and_congr_left' isOperadMonoid_iff_isProductCone)] at key
    exact key

end HABook
