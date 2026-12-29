module

public import HigherAlgebra.Excision.Defs
public import HigherToposTheory.Chapter4.FiniteColimits
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter7.PointedObjects
public import LeanFormalizations.Quasicategories.StableQuasicategories

open CategoryTheory MonoidalClosed Opposite SSet HigherToposTheory
open HigherAlgebra.Excision
open LeanFormalizations.Quasicategories (IsFinal IsInitial IsStableQuasicategory)
open scoped Simplicial

universe u

/-- Higher Algebra, Lemma 1.4.2.19 (p. 146). Suppose that `C` admits finite
colimits and has a final object, and that `D` is stable. Precomposition with
a left adjoint to the forgetful functor from pointed objects of `C` induces
an equivalence from reduced excisive functors on pointed objects to excisive
functors on `C` taking initial objects to final objects of `D`.

The intersection defining `Exc₀` tests every initial vertex. The equality
after inclusion specifies the map on the entire simplicial set. -/
@[expose] public def HASpec.excisionAlongFreePointing : Prop :=
  ∀ (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory],
    AdmitsFiniteColimits C → (∃ t, IsFinal C t) → IsStableQuasicategory D →
    ∀ f : C ⟶ (pointedObjects C : SSet.{u}), IsQuasicategoryLeftAdjoint f (pointedObjectsTarget C) →
      let Exc₀ := excisiveFunctors C D ⊓ fullSubcategory ((ihom C).obj D) fun x =>
        let F := (functionSpaceVertexEquiv C D).symm (HomotopyCategory.objEquiv x)
        ∀ i, IsInitial C i → IsFinal D (F.app (op ⦋0⦌) i)
      let E := reducedExcisiveFunctors (pointedObjects C) D
      ∃ φ : (E : SSet.{u}) ⟶ (Exc₀ : SSet.{u}),
        φ ≫ Exc₀.ι = E.ι ≫ (pre f).app D ∧ SimplicialMap.IsCategoricalEquivalence φ
