module

public import HASpec.Ch02.S02.S04.I009
import HABook.Ch02.S02.S04.I015
import HigherAlgebra.Operad.RelativeEnvelope.UniversalProperty

open CategoryTheory HigherAlgebra.Operad.RelativeEnvelope HigherAlgebra.Quasicategory

universe u

/-- HA Proposition 2.2.4.9. Restriction along the canonical inclusion is a categorical
equivalence from monoidal functors out of the envelope to algebra maps over the base. -/
public theorem HABook.monoidalEnvelopeUniversalProperty :
    HASpec.monoidalEnvelopeUniversalProperty.{u} := by
  intro O C D _ _ _ r s p q hr hs hp hq
  obtain ⟨hproj, test⟩ := (HABook.monoidalEnvelopeCocartesianEdges O C r s p hr hs hp).2.2
  obtain ⟨i, hi, harrows, hip, hiop, R, hR, he⟩ :=
    exists_monoidalRestriction (r := r) (s := s) (p := p) (q := q) hr.1 hp.1 hq.1 hproj test
  refine ⟨i, hi, harrows, hip, hiop, R, ?_, he⟩
  simp only [mapsOverInclusion, Category.assoc] at hR
  exact hR
