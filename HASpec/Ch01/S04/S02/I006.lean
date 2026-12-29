module

public import HigherAlgebra.FiniteSpaces.Defs
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter4.FiniteColimits
public import HigherToposTheory.Chapter5.RightExact

open CategoryTheory Opposite SSet HigherToposTheory
open HigherAlgebra.FiniteSpaces
open scoped Simplicial

universe u

/-- Higher Algebra, Remark 1.4.2.6 (p. 141). For every quasicategory `D`
admitting finite colimits, evaluation at the one-point space induces an
equivalence from the full subcategory of right exact functors on finite
spaces to `D`.

The point is the generator of the finite colimit closure in 1.4.2.5.
The evaluation map is restricted along the full subcategory inclusion. -/
@[expose] public def HASpec.finiteSpacesUniversalProperty : Prop :=
  ∀ (D : SSet.{u+1}) [D.Quasicategory], AdmitsFiniteColimits D →
    let S : SSet.{u+1} := finiteSpaces.{u}
    let pt : S _⦋0⦌ :=
      (toColimitClosure (fun K => K.Finite) onePointSpaceVertex).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)
    let R := fullSubcategory ((ihom S).obj D) fun x =>
      IsRightExact ((functionSpaceVertexEquiv S D).symm (HomotopyCategory.objEquiv x))
    SimplicialMap.IsCategoricalEquivalence (R.ι ≫ evalAtVertex pt D)
