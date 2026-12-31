module

public import HASpec.Ch02.S04.S04.I004
import HigherAlgebra.Fibrations.ConeRestriction
import HigherAlgebra.Quasicategories.SimplexVertices

public section

open CategoryTheory MonoidalCategory SSet HigherAlgebra.Fibrations

universe u

namespace HABook

/-- Higher Algebra, Lemma 2.4.4.4. Transport along the cone legs extends maps from the base of the
cone to the whole cone. -/
theorem cocartesianConeRestriction : HASpec.cocartesianConeRestriction.{u} := by
  intro I _ S L j v leg pt fiber productCondition Fun map X Y p q ⟨hp, _⟩ ⟨hq, T, hT, h⟩
  refine exists_trivialKanFibrations_simplicialLeftCone hp hq (fun s ↦ ?_) h
  obtain ⟨e, a, h₀, h₁, ha, ha₀, ha₁, hc⟩ := hT s
  obtain ⟨g, rfl⟩ : ∃ g : Edge v (leg s), SSet.yonedaEquiv.symm g.edge = e :=
    h₀ ▸ h₁ ▸ HigherAlgebra.Quasicategories.exists_edge_eq e
  exact ⟨g, (β_ _ _).hom ≫ a, ha₀, ha₁, congr((β_ _ _).hom ≫ $ha), hc⟩

end HABook
