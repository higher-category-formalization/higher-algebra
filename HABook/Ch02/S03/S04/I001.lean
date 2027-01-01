module

public import HASpec.Ch02.S03.S04.I001
import HigherAlgebra.Operad.Examples
import HigherAlgebra.Operad.ReducedOperads
import HigherAlgebra.Quasicategory.ContractibleKanComplexes
import HigherToposTheory.Chapter4.QuillenTheoremA

open HigherAlgebra.Operad HigherAlgebra.Quasicategory

universe u

/-- Higher Algebra, Definition 2.3.4.1, p. 274. -/
public theorem HABook.reducedInfinityOperad : HASpec.reducedInfinityOperad.{u} := by
  unfold HASpec.reducedInfinityOperad
  intro inert ρ β one fiber mapOver isInf inertEdge isOperadMap isUnital isReduced
  have hr (X : SSet.{u}) [X.Quasicategory] (p : X ⟶ HigherAlgebra.FinitePointed.nerve.{u}) :
      isReduced X p ↔ IsReduced p := by
    refine and_congr_left' (forall₄_congr fun x y hx hy ↦ ?_)
    exact HigherToposTheory.isWeaklyContractible_iff_shared _
  refine ⟨fun X _ p hp ↦ ⟨(hr X p).trans (isReduced_iff_isPointed hp), ?_, ?_⟩,
    fun X Y _ _ p q F hp hq hF h ↦ (hr X p).trans
      ((isReduced_iff_of_categoricalEquivalences hp hq hF.1 h).trans (hr Y q).symm),
    isInfinityOperad_id, (hr _ _).2 isReduced_id⟩
  · exact and_congr_right' kanComplex_and_isWeaklyContractible_iff_rightMappingSpace
  · exact and_congr_right' kanComplex_and_isWeaklyContractible_iff_categoricalEquivalences
