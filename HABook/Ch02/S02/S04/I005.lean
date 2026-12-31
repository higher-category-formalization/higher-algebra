module

public import HASpec.Ch02.S02.S04.I005
import HABook.Ch02.S02.S04.I003
import HigherAlgebra.Operad.MonoidalEnvelope

/-!
# Canonical symmetric monoidal structure on the active subcategory

[Higher Algebra, Corollary 2.2.4.5](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=212).
For an ∞-operad `p : C ⟶ N(Fin∗)`, the symmetric monoidal envelope `Env = C ×_{N(Fin∗)} Act(N(Fin∗))`
is a quasicategory whose target evaluation `q : Env ⟶ N(Fin∗)` is a symmetric monoidal ∞-category,
and whose fiber over `⟨1⟩` is canonically isomorphic over `C` to the active subcategory `Cact`.
-/

open CategoryTheory HigherAlgebra

universe u

namespace HABook

/-- Higher Algebra, Corollary 2.2.4.5. The symmetric monoidal envelope of an ∞-operad `p : C ⟶ N(Fin∗)`
exhibits a canonical symmetric monoidal structure on the active subcategory `Cact`. -/
public theorem activeSymmetricMonoidal : HASpec.activeSymmetricMonoidal.{u} := by
  intro C _ p hp
  obtain ⟨hEnv, hcocart, hop⟩ := Operad.monoidalEnvelope_isSymmetricMonoidal p hp
  obtain ⟨hCact, -, -, hIso⟩ := symmetricEnvelopeFiber C p hp
  refine ⟨hEnv, ⟨hcocart, ?_⟩, hCact, hIso⟩
  change Operad.IsInfinityOperad (Operad.monoidalEnvelopeProj p ≫ 𝟙 _)
  rw [Category.comp_id]
  exact hop

end HABook
