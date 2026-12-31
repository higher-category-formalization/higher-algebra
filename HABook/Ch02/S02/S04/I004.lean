module

public import HASpec.Ch02.S02.S04.I004
import HABook.Ch02.S02.S04.I015
import HigherAlgebra.Operad.CocartesianFibrationCriterion
import HigherAlgebra.Operad.RelativeEnvelope.MappingSpaces
import HigherAlgebra.Operad.RelativeEnvelope.Objects
import HigherToposTheory.Chapter2.InnerFibrationsJoyal

open CategoryTheory HigherAlgebra.Operad HigherToposTheory SSet
open HigherAlgebra.Operad.RelativeEnvelope

universe u

/-- HA Proposition 2.2.4.4. The target projection of the relative monoidal
envelope is a coCartesian fibration of ∞-operads. Lemma 2.2.4.15 supplies
transport. The mapping space comparison and the assembly of objects use the
same inert partitions of the inputs of active arrows. -/
public theorem HABook.monoidalEnvelopeCocartesian :
    HASpec.monoidalEnvelopeCocartesian.{u} := by
  intro O C _ _ r s p hr hs hp
  have ⟨hq, test⟩ := (HABook.monoidalEnvelopeCocartesianEdges O C r s p hr hs hp).2.2
  have : InnerFibration (proj r p) :=
    ((isCocartesianFibration_iff_exists_isCocartesianEdge _).mp hq).1
  let : (obj r p).Quasicategory := quasicategory_of_innerFibration (proj r p)
  exact ⟨inferInstance, hq, HasInertLifts.comp (r := r) hr.1 hq,
    hasSegalMappingSpaces (r := r) (s := s) (p := p) hr hs hp hq (fun e ↦ (test e).mp),
    hasSegalObjects (r := r) (s := s) (p := p) hr hs hp.1.1 (fun e ↦ (test e).mpr)⟩
