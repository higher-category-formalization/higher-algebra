module

public import HigherAlgebra.Excision.Defs
public import HigherToposTheory.Chapter4.FiniteColimits

open CategoryTheory MonoidalClosed SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsFinal)
open HigherAlgebra.Excision
open scoped Simplicial

universe u

/-- Higher Algebra, Remark 1.4.2.3 (p. 141). Suppose that `D` admits limits indexed
by a simplicial set `K`. If `C` admits pushouts, then the functor category admits
these limits and the excisive functors are closed under them. The analogous
assertion for reduced functors assumes that `C` has a final object.

In each case the limits are taken in the ambient functor category. Closure means
that whenever the base diagram lands in the specified full subcategory, the
entire limit cone lands there. The shape `K` need not be finite or nonempty. -/
@[expose] public def HASpec.limitsOfExcisiveFunctors : Prop :=
  ∀ (K C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory],
    let Admits (X : SSet.{u}) : Prop :=
      ∀ p : K ⟶ X, ∃ c : simplicialLeftCone K ⟶ X,
        simplicialLeftConeDiagram.app K ≫ c = p ∧ IsLimitDiagram c
    let Closed (A : ((ihom C).obj D).Subcomplex) : Prop :=
      ∀ q : simplicialLeftCone K ⟶ (ihom C).obj D, IsLimitDiagram q →
        Subcomplex.range (simplicialLeftConeDiagram.app K ≫ q) ≤ A → Subcomplex.range q ≤ A
    Admits D →
      (AdmitsPushouts C → Admits ((ihom C).obj D) ∧ Closed (excisiveFunctors C D)) ∧
      ((∃ t : C _⦋0⦌, IsFinal C t) → Admits ((ihom C).obj D) ∧ Closed (reducedFunctors C D))
