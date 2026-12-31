module

public import HASpec.AppA.S08.I014
import HigherAlgebra.Recollements.Equivalence

public section

universe u

namespace HABook

/-- Higher Algebra, Proposition A.8.14: equivalence criterion for left exact functors between
recollements. -/
theorem recollementEquivalence : HASpec.recollementEquivalence.{u} := by
  intro C C' _ _ P₀ P₁ P₀' P₁' F hRec hRec' hF₀ hF₁ hLexF hLoc
  rcases hRec with ⟨hLim, ⟨hP₀, hP₁⟩, L₀, L₁, ⟨hAdj₀, hAdj₁⟩, ⟨hLex₀, hLex₁⟩, hFin, hCons⟩
  rcases hRec' with ⟨hLim', ⟨hP₀', hP₁'⟩, L₀', L₁', ⟨hAdj₀', hAdj₁'⟩, ⟨hLex₀', hLex₁'⟩, hFin', hCons'⟩
  rcases hF₀ with ⟨F₀, hF₀, hEq₀⟩
  rcases hF₁ with ⟨F₁, hF₁, hEq₁⟩
  exact HigherAlgebra.Recollements.categoricalEquivalences_of_recollement F
    hLim hP₀ hP₁ hAdj₀ hAdj₁ hLex₀ hLex₁ hFin hCons
    hLim' hP₀' hP₁' hAdj₀' hAdj₁' hLex₀' hLex₁' hFin' hCons'
    hF₀ hEq₀ hF₁ hEq₁ hLexF hLoc

end HABook
