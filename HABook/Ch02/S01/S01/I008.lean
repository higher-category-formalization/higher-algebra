module

public import HASpec.Ch02.S01.S01.I008
import HigherAlgebra.FinitePointed.InertProjection
import HigherAlgebra.Operad.Examples

public section

open CategoryTheory HigherAlgebra HigherAlgebra.FinitePointed

universe u

namespace HABook

/-- Higher Algebra, Definition 2.1.1.8, with the projection characterization
and the checks for isomorphisms, composition and distinguished projections. -/
theorem inertMorphism : HASpec.inertMorphism.{u} := by
  refine ⟨isInert_iff_projection, ?_, fun _ _ _ f g => inert.comp_mem f g, ?_⟩
  · intro X Y e
    apply (isInert_iff_projection X Y e.hom).mpr
    refine ⟨0, e.symm, fun j => ?_⟩
    rw [dite_eq_left (show j.down.val < Y.arity from j.down.isLt)]
    exact congrArg (fun f : Y ⟶ Y => f.toFun (some j)) e.inv_hom_id
  · intro n i f hf
    have h : f = ρ (FinitePointed.obj n) i := by
      apply Pointed.Hom.ext
      funext x
      cases x with
      | none => exact f.map_point
      | some j => simp only [hf j, ρ_toFun, Option.some.injEq]
    exact h.symm ▸ isInert_ρ (FinitePointed.obj n) i

end HABook
