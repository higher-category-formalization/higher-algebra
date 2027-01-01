module

public import HASpec.Ch01.S03.S04.I021
import HigherAlgebra.ModelCategory.QuillenCofibrantNerve

public section

universe u z v w

namespace HABook

/-- Higher Algebra, Lemma 1.3.4.21. A left Quillen equivalence induces a weak equivalence
on the nerves of cofibrant objects marked by the inherited weak equivalences. -/
theorem leftQuillenEquivalenceCofibrantMarkedNerve :
    HASpec.leftQuillenEquivalenceCofibrantMarkedNerve.{u, z, v, w} :=
  fun _ _ _ _ _ _ hC hD _ _ _ q eqv ↦
    HigherAlgebra.ModelCategory.absoluteCartesianEquivalences_cofibrantMarkedNerveMap hC hD q eqv

end HABook
