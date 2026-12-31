module

public import HASpec.Ch02.S02.S05.I005
import HigherAlgebra.Operad.PreoperadSmashCharacterization

public section

open HigherAlgebra.Operad

universe u

namespace HABook

/-- Higher Algebra, Notation 2.2.5.5 and the following paragraph. The marked smash product of two
∞-preoperads is an ∞-preoperad, and a bifunctor exhibits a tensor product of ∞-operads if and only
if the induced map from the marked smash product to the naturally marked target is a weak
equivalence, equivalently a fibrant replacement. -/
theorem preoperadSmashAndTensorProduct : HASpec.preoperadSmashAndTensorProduct.{u} := by
  intro F h action
  have hF : ∀ {M M' N N' : HigherAlgebra.FinitePointed.{u}} (f : M ⟶ M') (g : N ⟶ N'),
      HigherAlgebra.FinitePointed.IsInert f → HigherAlgebra.FinitePointed.IsInert g →
      HigherAlgebra.FinitePointed.IsInert (F.map (CategoryTheory.Prod.mkHom f g)) :=
    fun f g hf hg ↦ isInert_map_of_smash F h action f g hf hg
  refine ⟨fun A B hA hB ↦ (preoperadProductOver F hF ⟨A, hA⟩ ⟨B, hB⟩).property,
    fun P Q _ _ p q hp hq ↦ preoperadSmash_tensorProduct_characterization F hF p q hp hq⟩

end HABook
