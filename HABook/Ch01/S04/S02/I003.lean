module

public import HASpec.Ch01.S04.S02.I003
import HigherAlgebra.Excision.PointwiseLimits

open CategoryTheory MonoidalClosed SSet HigherToposTheory HigherAlgebra.Excision

/-- Higher Algebra, Remark 1.4.2.3. Limits in the ambient functor category
are computed pointwise, so the two closure tests apply independently. -/
public theorem HABook.limitsOfExcisiveFunctors : HASpec.limitsOfExcisiveFunctors := by
  intro K C D _ _ Admits Closed lim
  have ambient : Admits ((ihom C).obj D) := by
    intro p
    obtain ⟨q, h, hq, -⟩ := exists_pointwiseLimitDiagram p (fun _ => lim _)
    exact ⟨q, h, hq⟩
  constructor
  · intro _
    refine ⟨ambient, fun q hq => ?_⟩
    exact range_le_excisiveFunctors_of_pointwiseLimit q
      ((isLimitDiagram_functor_iff q (fun _ => lim _)).mp hq)
  · intro _
    refine ⟨ambient, fun q hq => ?_⟩
    exact range_le_reducedFunctors_of_pointwiseLimit q
      ((isLimitDiagram_functor_iff q (fun _ => lim _)).mp hq)
