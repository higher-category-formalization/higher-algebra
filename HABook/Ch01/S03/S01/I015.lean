module

public import HASpec.Ch01.S03.S01.I015
import HigherAlgebra.SimplicialCategory.ThickeningFunctorEquiv

public section

open CategoryTheory Finset SimplicialThickening HigherAlgebra.SimplicialCategory

universe w v

namespace HABook

/-- Higher Algebra, Notation 1.3.1.15. The homotopy coherent nerve and the simplices for the
permutations. -/
theorem coherentNerveChains : HASpec.coherentNerveChains.{w, v} := by
  unfold HASpec.coherentNerveChains
  intro J P
  refine ⟨fun a b => homIsoNerve a b, fun n m a b t r => coe_pathSets t r,
    fun n m a b h => ⟨fun t => (Path.le (t.obj 0)).not_gt h⟩, fun n m a z r => pathSets_id z r,
    fun n m a b c s t r => ?_, fun C _ _ =>
      ⟨fun n => thickeningFunctorEquiv, fun n F => rfl, fun m n α F => ?_⟩,
    fun n m a b i hab hi hi' => ?_⟩
  -- the statement and the library decide equality in `J n` in two ways
  · convert pathSets_comp s t r <;> rfl
  · refine (thickeningData_functor_comp F α.toOrderHom.uliftMap).trans ?_
    refine Sigma.ext rfl (heq_of_eq ?_)
    funext a b
    refine congrArg (· ≫ _) (congrArg nerveMap ?_)
    refine CategoryTheory.Functor.ext (fun S => Subtype.ext ?_) fun _ _ _ => Subsingleton.elim _ _
    exact Finset.ext fun x => (@mem_image _ _ (_) _ _ _).trans (@mem_image _ _ (_) _ _ _).symm
  · convert existsUnique_flagSimplices hab hi.injective hi' <;> rfl

end HABook
