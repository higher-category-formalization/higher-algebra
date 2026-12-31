module

public import HASpec.Ch02.S01.S04.I012
import HigherAlgebra.Operad.PreoperadNotRightProper
import HigherAlgebra.Operad.TrivialOperadFiber
import HigherAlgebra.Operad.TrivialOperadSlice
import HigherAlgebra.Operad.UnderlyingCategoryAdjoint

public section

open CategoryTheory HigherAlgebra HigherAlgebra.MarkedOver HigherAlgebra.Operad HomotopicalAlgebra
open HigherAlgebra.Operad.SmallInfinityOperad
open HigherToposTheory (MarkedSSet MarkedSSetOver)
open scoped Simplicial

universe u

namespace HABook

/-- Higher Algebra, Remark 2.1.4.12. The base change along the inclusion of `⟨1⟩` into the trivial
∞-operad is a Quillen equivalence. The general results on the functor of underlying ∞-categories say
that its left adjoints are fully faithful and that their essential image consists of the ∞-operads
over the trivial ∞-operad. So both sides of the equivalence hold. -/
theorem trivialOperadQuillenEquivalence : HASpec.trivialOperadQuillenEquivalence.{u} := by
  obtain ⟨M, hC, hW, -, -, -, hf, -⟩ := exists_modelCategory.{u}
  let := M
  have hC' ⦃X Y : MarkedOver inertEdges.{u}⦄ (f : X ⟶ Y) :
      Cofibration f ↔ Mono f.hom.left.hom := by
    rw [cofibration_iff, hC]
    rfl
  let i : point const_vertexOne_mem.{u} ⟶ naturalPreoperad trivialOperad.{u} :=
    ObjectProperty.homMk (Over.homMk
      ⟨SSet.const (ComposableArrows.mk₀ ⟨FinitePointed.obj 1⟩), by
        rintro _ ⟨x, rfl⟩
        exact Or.inr ⟨_, rfl⟩⟩ (MarkedSSet.hom_ext (SSet.const_comp _ _)))
  have hi := isEquivalence_leftDerived_mapPullbackAdj_trivialOperad hW hf i (Iso.refl _) rfl
  exact ⟨inferInstanceAs FinitePointed.inert.{u}.IsMultiplicative, isInfinityOperad_inert, M,
    ⟨hC', fun X Y f ↦ (hW f).trans forall_isMarkedOperad_iff⟩, not_isRightProper hC' hW,
    fun h ↦ not_isMarkedOperad_point ((hf _).1 h), i, rfl,
    (hW i).2 fun Z hZ ↦
      simplicialGeometricWeakEquivalences_precomp_trivialOperad i (Iso.refl _) rfl hZ,
    hi, fun P ↦ (underlying P).2, underlyingMap, eId_comp_underlyingMap, eComp_comp_underlyingMap,
    underlyingMap_comp_homInclusion, exists_isQuasicategoryLeftAdjoint_underlyingFunctor,
    fun f h ↦ iff_of_true (isFullyFaithful_and_essImage_iff_exists_comp_trivialOperad h) hi⟩

end HABook
