module

public import HASpec.Ch05.S02.S01.I003
import HigherAlgebra.Quasicategories.TwistedArrow
import LeanFormalizations.Quasicategories.TwistedArrowHorn

open HigherAlgebra.Quasicategories
open LeanFormalizations.Quasicategories (rightFibrations_twistedArrowProjection)

universe u

/-- Higher Algebra, Proposition 5.2.1.3 (p. 805). For an ∞-category `X`, the canonical projection
from `twistedArrow X` to `X × Xᵒᵖ` is uniquely determined by its block restrictions, is a right
fibration, and implies that `twistedArrow X` is an ∞-category. -/
public theorem HABook.twistedArrowsRightFibration : HASpec.twistedArrowsRightFibration.{u} :=
  ⟨fun _ p ↦ eq_twistedArrowProjection_iff p,
    fun X _ ↦ ⟨rightFibrations_twistedArrowProjection X, quasicategory_twistedArrow X⟩⟩
