module

public import HASpec.Ch01.S04.S02.I009
import HigherAlgebra.Spectra.FunctorCategory

public section

universe u

namespace HABook

/-- Higher Algebra, Remark 1.4.2.9. Spectrum objects in a functor category
are canonically isomorphic to functors into spectrum objects. -/
theorem spectrumObjectsFunctorCategory : HASpec.spectrumObjectsFunctorCategory.{u} :=
  HigherAlgebra.Spectra.exists_spectrumObjectsFunctorCategoryIso

end HABook
