module

public import HASpec.Ch02.S01.S02.I021
import HigherAlgebra.ColoredOperad.OperatorsComponents
import HigherAlgebra.Operad.SymmetricMonoidal
import HigherAlgebra.Operad.SymmetricMonoidalNerve

public section

open CategoryTheory HigherAlgebra.ColoredOperad

universe u v

namespace HABook

/-- Higher Algebra, Example 2.1.2.21. -/
theorem symmetricMonoidalNerve : HASpec.symmetricMonoidalNerve.{u, v} := by
  intro C _ _ _
  obtain ⟨⟨hp, h⟩, e, he⟩ := isSymmetricMonoidal_nerve_and_exists_iso C
  refine ⟨Operators.category (C := ofSymmetricMonoidal.{max u v} C),
    Operators.componentEquiv, fun _ ↦ rfl, fun _ _ _ _ _ ↦ rfl, Operators.component_id,
    fun A B D f g k m hm l hl hc hX ↦ Operators.component_comp f g k hm hl hc hX,
    fun A B α l hl φ ↦ Operators.existsUnique_component_eq α l hl φ, ⟨hp, ?_⟩,
    e, fun X Y f ↦ ⟨Operators.ofFamily (S := .obj 1) (X := fun _ ↦ X) (Y := fun _ ↦ Y) fun _ ↦ f,
      Operators.component_ofFamily (fun _ ↦ f) ⟨0⟩, he f⟩⟩
  exact (HigherAlgebra.Operad.isInfinityOperad_iff_forall_categoricalEquivalences hp).1 h

end HABook
