module

public import HASpec.Ch01.S02.S03.I028
import HigherAlgebra.DoldKan.AlexanderWhitney.HomotopyEquivalence
import HigherAlgebra.DoldKan.QuasiInverse

public section

open CategoryTheory CategoryTheory.Limits HigherAlgebra.DoldKan HigherAlgebra.MultiAdditive

universe v v' u u'

namespace HABook

/-- Higher Algebra, Proposition 1.2.3.28. The normalized Alexander–Whitney map of a multi-additive
functor with values in an abelian category is a quasi-isomorphism. -/
theorem alexanderWhitneyQuasiIso : HASpec.alexanderWhitneyQuasiIso.{v, v', u, u'} := by
  intro n A _ _ _ _ B _ _ F hF α δ T ι h₁ h₂ h₃ N e NB eB
  have : HasFiniteBiproducts B := Abelian.hasFiniteBiproducts
  have hF : IsMultiAdditive F := (isMultiAdditive_iff_preservesFiniteCoproducts F).2 hF
  let t : NatTotalComplexData F T := ⟨ι, fun K m => (h₁ K m).some, h₂, h₃⟩
  refine ⟨fun i => Normalization.projection (e i), Normalization.projection eB,
    fun i => Normalization.ofQuasiInverse_r_f (e i), Normalization.ofQuasiInverse_r_f eB,
    fun X => ?_⟩
  have ha (m : ℕ) := alexanderWhitney_f_eq_sum hF t X m (Finset.Nat.antidiagonalTuple n m)
    fun _ => Finset.Nat.mem_antidiagonalTuple
  let s (i) := Normalization.ofQuasiInverse (e i) (X i)
  let sB := Normalization.ofQuasiInverse eB (Functor.pi' X ⋙ F)
  refine ⟨normalizedAlexanderWhitney hF t s sB, fun m c => ?_,
    quasiIso_normalizedAlexanderWhitney hF t s sB⟩
  exact Iff.trans (Eq.congr_right (congrArg (· ≫ _) (ha m).symm))
    (r_f_comp_eq_iff_eq_normalizedAlexanderWhitney_f hF t s sB m c)

end HABook
