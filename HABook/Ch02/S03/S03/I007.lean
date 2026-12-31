module

public import HASpec.Ch02.S03.S03.I007
import HigherAlgebra.Operad.Approximation

open HigherAlgebra.Operad

universe u

/-- Higher Algebra, Remark 2.3.3.7 (September 2017, p. 260).
A specified factorization tests both kinds of approximation. -/
public theorem HABook.approximationFactorizationIndependence :
    HASpec.approximationFactorizationIndependence.{u} := by
  intro O hO p hp C hC f D hD i g w hi hg
  refine ⟨⟨?_, fun h ↦ ⟨D, hD, i, g, w, hi, hg, h⟩⟩,
    ⟨?_, fun h ↦ ⟨D, hD, i, g, w, hi, hg, h⟩⟩⟩
  · rintro ⟨E, _, j, r, w', hj, hr, h⟩
    exact (approximationConditions_iff_of_factorizations p hp.1 w' w hj hi hr hg).1.mp h
  · rintro ⟨E, _, j, r, w', hj, hr, h⟩
    exact (approximationConditions_iff_of_factorizations p hp.1 w' w hj hi hr hg).2.mp h
