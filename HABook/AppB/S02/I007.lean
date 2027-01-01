module

public import HASpec.AppB.S02.I007
import HABook.AppB.S00.I026
import HigherAlgebra.MarkedSimplicialSet.MarkedFibrations
import HigherAlgebra.MarkedSimplicialSet.PatternLifting
import HigherAlgebra.MarkedSimplicialSet.PatternModelFibrations

public section

open CategoryTheory Limits
open HigherAlgebra HigherAlgebra.MarkedOver
open HigherAlgebra.SimplicialCategory (IsLocal)
open scoped Simplicial

universe u w

namespace HABook

/-- The local objects for the pattern-anodyne maps are the fibered objects. In the library the local
objects are described by the extension of coCartesian sections from `K α` to its cone. By
Proposition B.0.26 this condition is the condition on classifying diagrams. -/
private theorem isLocal_iff_isFibered {S : SSet.{u}} {MS : Set ((Δ[1] : SSet.{u}) ⟶ S)}
    {T : Set ((Δ[2] : SSet.{u}) ⟶ S)} {A : Type w} {K : A → SSet.{u}}
    {p : ∀ α, HigherToposTheory.simplicialLeftCone (K α) ⟶ S} [HasTerminal (MarkedOver MS)]
    (hp : IsCategoricalPattern S MS T K p) (X : MarkedOver MS) :
    IsLocal (patternAnodyne MS T p) X ↔ HASpec.PatternFibrations.IsFibered MS T p X.obj := by
  have key (h : HasCocartesianMarking MS T X.obj) :=
    (fiberedObjectsByLimits S MS T A K p hp X.obj X.property h).2
  exact (isLocal_patternAnodyne_iff_hasCocartesianMarking hp X).trans
    ⟨fun ⟨h, hl, he⟩ ↦ ⟨h, (key h hl).1.2 he, hl⟩, fun ⟨h, hc, hl⟩ ↦ ⟨h, hl, (key h hl).1.1 hc⟩⟩

/-- Higher Algebra, Proposition B.2.7. The library theorem is stated for local objects instead of
fibered objects. -/
theorem categoricalPatternFibrationCriterion :
    HASpec.categoricalPatternFibrationCriterion.{u, w} := by
  unfold HASpec.categoricalPatternFibrationCriterion
  intro S _ MS T A K p hp hM hT _ hc hf Y hY X f
  have hp : IsCategoricalPattern S MS T K p := hp
  let _ : HomotopicalAlgebra.ModelCategory (MarkedOver MS) :=
    ‹HomotopicalAlgebra.ModelCategory (HASpec.PatternFibrations.OverPattern MS).FullSubcategory›
  have := hasTerminal_markedOver Y.obj.left.const_mem
  have : HomotopicalAlgebra.IsFibrant (C := MarkedOver MS) Y := (hf Y).2 hY
  have h := fibration_tfae_isCategoricalFibration_overTarget hc hp hM hT
    (fun X ↦ (hf X).trans (isLocal_iff_isFibered hp X).symm) (X := X) (Y := Y) f
  intro π M T' B lifted
  tfae_have 1 ↔ 2 := (h.out 1 2).trans (and_congr_left' (isLocal_iff_isFibered hp X))
  tfae_have 1 ↔ 3 :=
    (h.out 1 3).trans (isLocal_iff_isFibered (hp.induced Y.obj) (overTarget (X := X) (Y := Y) f))
  tfae_finish

end HABook
