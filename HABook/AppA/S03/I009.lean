module

public import HASpec.AppA.S03.I009
import HigherToposTheory.Chapter7.StalkwiseEquivalences

universe u

/-- Higher Algebra, Lemma A.3.9 (pp. 1416–1417). A morphism of sheaves of spaces
is infinity-connective exactly when its inverse image at every point is an
equivalence. This does not require hypercompleteness of the sheaf category. -/
public theorem HABook.infinityConnectiveIffStalkwiseEquivalence :
    HASpec.infinityConnectiveIffStalkwiseEquivalence.{u} :=
  @HigherToposTheory.isNConnective_top_iff_forall_isIso_map.{u}
