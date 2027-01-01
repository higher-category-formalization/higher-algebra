module

public import HASpec.Ch01.S03.S04.I024
import HigherAlgebra.ModelCategory.HomotopyColimitRecognition

public section

universe w v u

namespace HABook

/-- Higher Algebra, Proposition 1.3.4.24: homotopy colimits of cofibrant objects in a combinatorial
model category are the colimits in the localization at the weak equivalences. -/
theorem modelHomotopyColimitRecognition :
    HASpec.modelHomotopyColimitRecognition.{w, v, u} :=
  fun _ _ _ hA _ _ _ c _ _ _ hL ↦
    HigherAlgebra.isHomotopyColimit_iff_isColimitDiagram hA c hL

end HABook
