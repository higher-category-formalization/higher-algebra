module

public import HASpec.Ch02.S01.S02.I002
import HigherAlgebra.FinitePointed.OrthogonalFactorization

public section

universe u

namespace HABook

/-- Higher Algebra, Remark 2.1.2.2. Inert and active maps form a factorization
system on finite pointed sets, with unique comparison of factorizations. -/
theorem inertActiveFactorization : HASpec.inertActiveFactorization.{u} :=
  HigherAlgebra.FinitePointed.inert_active_factorization_system

end HABook
