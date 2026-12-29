module

public import HASpec.Ch02.S01.S01.I009
import HigherAlgebra.Operad.OperadMap

public section

open CategoryTheory HigherAlgebra HigherAlgebra.FinitePointed

universe u

namespace HABook

/-- Higher Algebra, Remark 2.1.1.9. The projections obtained by precomposition
with an inert map determine the unique injection in the opposite direction. -/
theorem inertInjection : HASpec.inertInjection.{u} := by
  intro X Y f hf
  choose α hα using Operad.exists_comp_ρ_eq (f := f) hf
  have fiber (i : ULift.{u} (Fin Y.arity)) (x : Option (ULift.{u} (Fin X.arity))) :
      f.toFun x = some i ↔ x = some (α i) := by
    rw [← comp_ρ_toFun_eq_some_iff f i ⟨0⟩ x, hα i]
    exact comp_ρ_toFun_eq_some_iff (𝟙 X) (α i) ⟨0⟩ x
  refine ⟨α, ?_, fun β => ⟨?_, ?_⟩⟩
  · intro i j h
    have hi := (fiber i _).mpr rfl
    have hj := (fiber j _).mpr (congrArg some h)
    exact Option.some.inj (hi.symm.trans hj)
  · intro hβ
    funext i
    have hx : some (β i) ∈ f.toFun ⁻¹' {some i} := by
      rw [hβ i]
      exact Set.mem_singleton _
    exact Option.some.inj ((fiber i _).mp hx)
  · rintro rfl i
    exact Set.ext (fiber i)

end HABook
