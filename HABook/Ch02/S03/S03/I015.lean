module

public import HASpec.Ch02.S03.S03.I015
import HigherAlgebra.Operad.TupleCounterexample

open CategoryTheory Opposite HigherAlgebra.Operad.Tuples
open scoped Simplicial

universe u

/-- Higher Algebra, Remark 2.3.3.15 (September 2017, p. 263).
The tuple comparison has Kan target. Its source need not be Kan,
as witnessed by the walking arrow over arity zero. -/
public theorem HABook.tupleComparisonKan : HASpec.tupleComparisonKan.{u} := by
  constructor
  · intro O hO p hp hu C hC f _ c
    exact kanComplex_target p hp hu (f.app (op ⦋0⦌) c)
  · obtain ⟨O, hO, p, hp, hu, C, hC, f, c, hl, _, hn⟩ := exists_nonKan_source.{u}
    exact ⟨O, hO, p, hp, hu, C, hC, f, c, hl, hn⟩
