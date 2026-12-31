module

public import HASpec.Ch05.S01.S01.I003
import HigherAlgebra.Topology.RectilinearEmbeddings

public section

universe u

namespace HABook

/-- Higher Algebra, Lemma 5.1.1.3. The subspace `U ⊆ Rect((-1, 1)^k × (I ⊕ J), (-1, 1)^k)` of
rectilinear embeddings covering `p : J → (-1, 1)^k` is open, and evaluation at the origin `0`
determines a homotopy equivalence `U ≃ₕ Conf(I; (-1, 1)^k \ p(J))`. -/
theorem rectilinearEvaluationHomotopyEquiv : HASpec.rectilinearEvaluationHomotopyEquiv.{u} :=
  HigherAlgebra.Topology.rectilinearEvaluation_homotopyEquiv.{u}

end HABook
