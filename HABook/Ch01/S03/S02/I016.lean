module

public import HASpec.Ch01.S03.S02.I016
import HigherAlgebra.DoldKan.MappingSpacePushout
import HigherAlgebra.Homology.TruncationPullback

public section

open CategoryTheory CategoryTheory.Limits HigherAlgebra HigherAlgebra.Homology
open HigherAlgebra.MappingComplex

universe v u

namespace HABook

/-- Higher Algebra, Corollary 1.3.2.16. A pushout of chain complexes along a map that splits in
each degree is a homotopy pushout. -/
theorem splitHomotopyPushout : HASpec.splitHomotopyPushout.{v, u} := by
  intro A _ _ _ Map d IsTrunc DK U M M' N N' f g g' f' sq hf Q T i hT
  have := hasZeroObject_of_hasFiniteBiproducts A
  have hi (K : ChainComplex A ℤ) : IsTruncation (moduleComplex K Q) (T K) (i K) :=
    { map_d n x := ((hT K).1 n x).trans (moduleComplex_d_apply (Nat.cast_succ n).symm _).symm
      bijective := (hT K).2.1
      injective_zero := (hT K).2.2.1
      exists_eq_iff y := ((hT K).2.2.2 y).trans
        (Eq.congr_left (moduleComplex_d_apply (neg_add_cancel 1) y).symm) }
  choose t ht using fun {K L : ChainComplex A ℤ} (w : K ⟶ L) =>
    (hi L).exists_map (hi K) (moduleComplexPrecomp Q w)
  exact ⟨t, fun K L w n x k => congrFun (ht w n x) k,
    DoldKan.exists_isHomotopyPullback_of_isPushout sq hf Q (hi M) (hi M') (hi N) (hi N')
      (ht f) (ht g) (ht g') (ht f')⟩

end HABook
