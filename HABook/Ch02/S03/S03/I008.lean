module

public import HASpec.Ch02.S03.S03.I008
import HABook.Ch02.S03.S03.I007
import HigherAlgebra.FactorizationSystems.CartesianLift
import HigherAlgebra.Operad.InertActiveFactorization
import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration

open CategoryTheory HigherAlgebra
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence)

universe u

/-- Higher Algebra, Remark 2.3.3.8 (September 2017, p. 260).
Apply the Cartesian dual of Proposition 2.1.2.5 to the inert–active system. -/
public theorem HABook.approximationFactorizationSystem :
    HASpec.approximationFactorizationSystem.{u} := by
  intro O _ p hp C _ f hf ha
  -- Test the approximation on the factorization through the identity of C.
  have h := (HABook.approximationFactorizationIndependence O p hp C f C (𝟙 C) f
    (Category.id_comp f) (IsCategoricalEquivalence.id C) hf).1.mp ha
  have := hf.innerFibration
  exact FactorizationSystems.isFactorizationSystem_of_exists_isCartesianEdge f
    (Operad.HasInertLifts.isFactorizationSystem (p := p) hp.1) h.2
