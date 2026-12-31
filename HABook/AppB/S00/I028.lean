module

public import HASpec.AppB.S00.I028
import HABook.AppB.S00.I021
import HigherAlgebra.MarkedSimplicialSet.ConstantCategoricalPattern

open CategoryTheory HomotopicalAlgebra Limits Opposite SSet
open HigherAlgebra HigherToposTheory
open scoped Simplicial

universe u

namespace HABook

private abbrev emptyDiagrams (S : SSet.{u}) (a : PEmpty.{u + 1}) :
    simplicialLeftCone (a.elim : SSet.{u}) ⟶ S := a.elim

public section

/-- Higher Algebra, Remark B.0.28. Constant diagrams of weakly contractible shape give the
same fibered objects and model structure as the canonical pattern. -/
theorem patternOfConstantDiagrams : HASpec.patternOfConstantDiagrams.{u} := by
  have hcanonical := HABook.canonicalCategoricalPattern.{u}
  dsimp only [HASpec.canonicalCategoricalPattern] at hcanonical
  dsimp only [HASpec.patternOfConstantDiagrams]
  intro S A K p _ hK hp
  have hfiber (X : MarkedSSetOver S) :
      IsPatternFibered Set.univ Set.univ p X ↔
        IsPatternFibered Set.univ Set.univ (emptyDiagrams S) X :=
    (isPatternFibered_univ_iff p hK hp X).trans
      (isPatternFibered_univ_iff (emptyDiagrams S) (fun a ↦ a.elim) (fun a ↦ a.elim) X).symm
  refine ⟨hfiber, ?_⟩
  obtain ⟨_, M, hgood, hM, huniq, hw⟩ := hcanonical S
  refine ⟨M, hgood, ?_, ?_, hw⟩
  · intro N
    constructor
    · rintro ⟨hc, hf⟩
      exact huniq N ⟨hc, fun X ↦ (hf X).trans (hfiber X.obj)⟩
    · rintro rfl
      exact ⟨hM.1, fun X ↦ (hM.2 X).trans (hfiber X.obj).symm⟩
  · intro N
    exact ⟨huniq N, fun h ↦ h ▸ hM⟩

end

end HABook
