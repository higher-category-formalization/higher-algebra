module

public import HASpec.Ch02.S03.S01.I004
import HABook.Ch02.S03.S01.I005
import HigherAlgebra.Operad.InitialObjects
import HigherAlgebra.Pointed.InitialFinal

open HigherAlgebra.Operad HigherAlgebra.Pointed

universe u

/-- Higher Algebra, Proposition 2.3.1.4, pp. 244–245. -/
public theorem HABook.pointedIffUnitalOperad : HASpec.pointedIffUnitalOperad.{u} := by
  intro X _ p over edgeOver cocartesian mapOver comparison one twoForAll three
    empty color β unital h
  obtain ⟨final_iff, s, hs, hfinal⟩ := HABook.finalObjectsOfOperad X p h
  constructor
  · rintro ⟨z, hz, hz'⟩ t y ht hy
    -- Every empty sum is final, so pointedness makes each of them initial.
    obtain ⟨e, src, tgt⟩ := hz'.exists_hom t
    have ht₀ := isZero_final_of_final_to_initial hz ((final_iff t).2 ht) e src tgt
    exact (isInitial_iff_isWeaklyContractible_nullary (p := p) h.1 h.2.1 ht).mp ht₀.1 y hy
  · intro hu
    refine ⟨s, ?_, hfinal⟩
    exact (isInitial_iff_isWeaklyContractible_nullary (p := p) h.1 h.2.1 hs).mpr
      (fun y hy => hu s y hs hy)
