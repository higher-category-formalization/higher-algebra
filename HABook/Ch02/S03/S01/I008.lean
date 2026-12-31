module

public import HASpec.Ch02.S03.S01.I008
import HigherAlgebra.Operad.UnitalOperadLocalization

open CategoryTheory HigherAlgebra HigherAlgebra.Operad HigherAlgebra.SimplicialCategory SSet
open scoped Simplicial

universe u

/-- Higher Algebra, Corollary 2.3.1.8, p. 246. Right tensoring with `𝔼₀♮` induces a
localization of the ∞-category of small ∞-operads. -/
public theorem HABook.unitalOperadLocalization : HASpec.unitalOperadLocalization.{u} := by
  refine ⟨inferInstanceAs FinitePointed.atMostOnePreimage.{u}.IsMultiplicative,
    isInfinityOperad_atMostOnePreimage, ?_⟩
  intro F h ha
  obtain rfl := FinitePointed.smashFunctor_eq F h ha
  dsimp only
  intro M
  let _ : HomotopicalAlgebra.ModelCategory (MarkedOver inertEdges.{u}) := M
  intro hC hW hSimp
  have hW' : ∀ ⦃X Y : MarkedOver inertEdges.{u}⦄ (f : X ⟶ Y), HomotopicalAlgebra.WeakEquivalence f ↔
      ∀ Z, IsMarkedOperad Z →
        HigherToposTheory.simplicialGeometricWeakEquivalences (precomp f Z) := fun _ _ f ↦
    (hW f).trans (forall_isMarkedOperad_iff (P := fun Z ↦
      HigherToposTheory.simplicialGeometricWeakEquivalences (precomp f Z))).symm
  exact unitalOperadLocalization_of_modelCategory hC hW' hSimp
