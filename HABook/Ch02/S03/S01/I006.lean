module

public import HASpec.Ch02.S03.S01.I006
import HigherAlgebra.FinitePointed.SmashLaws
import HigherAlgebra.Operad.PointedOperadTensorSquare
import HigherToposTheory.Chapter2.InnerFibrationsJoyal

public section

open CategoryTheory HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory SSet
open HigherAlgebra.FinitePointed (atMostOnePreimage smashFunctor_eq)

universe u

namespace HABook

/-- Higher Algebra, Proposition 2.3.1.6, p. 245. The smash functor restricts to a bifunctor on
`𝔼₀` that exhibits `𝔼₀` as its own tensor square. -/
theorem pointedOperadTensorSquare : HASpec.pointedOperadTensorSquare.{u} := by
  refine ⟨inferInstanceAs atMostOnePreimage.{u}.IsMultiplicative,
    isInfinityOperad_atMostOnePreimage, fun F h ha ↦ ?_⟩
  obtain rfl := smashFunctor_eq F h ha
  refine ⟨pointedOperadSmash, isPointedBifunctor_pointedOperadSmash, fun X _ q hq ↦ ?_⟩
  have : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  exact ⟨quasicategory_algebraSubcomplex _ q,
    quasicategory_mapsOverSubcomplex _ q (IsPointedBifunctor q),
    exists_categoricalEquivalences_pointedOperadTensorSquare hq⟩

end HABook
