module

public import HigherAlgebra.Operad.OperadFibration
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter3.CartesianExponentials
public import LeanFormalizations.Quasicategories.FunctionSpaceVertices

/-!
# The relative monoidal envelope

For HA 2.2.4.1, retain the source in the original operad and an active
arrow out of its image. The envelope projects to the target of this arrow.
-/

@[expose] public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open HigherToposTheory (evalAtVertex fullSubcategory nerveEdge)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad.RelativeEnvelope

noncomputable section

variable {C O : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (p : C ⟶ O)

/-- The full subcategory of arrows in the base operad over active maps. -/
abbrev activeArrows : ((ihom (Δ[1] : SSet.{u})).obj O).Subcomplex :=
  fullSubcategory ((ihom (Δ[1] : SSet.{u})).obj O) fun x ↦
    ∃ (M N : FinitePointed.{u}) (f : M ⟶ N),
      (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) O).symm (HomotopyCategory.objEquiv x) ≫ r =
        nerveEdge f ∧ f.toFun ⁻¹' {none} = {none}

/-- The relative monoidal envelope of `p`. -/
abbrev obj : SSet.{u} :=
  pullback p ((activeArrows r).ι ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) O)

/-- The object in the original operad. -/
abbrev source : obj r p ⟶ C :=
  pullback.fst p ((activeArrows r).ι ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) O)

/-- The active arrow with source the image of the original object. -/
abbrev arrows : obj r p ⟶ (activeArrows r : SSet.{u}) :=
  pullback.snd p ((activeArrows r).ι ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) O)

/-- The target projection to the base operad. -/
abbrev proj : obj r p ⟶ O :=
  arrows r p ≫ (activeArrows r).ι ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) O

end

end HigherAlgebra.Operad.RelativeEnvelope
