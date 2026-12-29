module

public import HigherAlgebra.Excision.Defs
public import HigherToposTheory.Chapter4.FiniteColimits

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsFinal)
open HigherAlgebra.Excision
open scoped Simplicial

universe u

/-- Higher Algebra, Definition 1.4.2.1 (p. 141). For quasicategories in the same universe,
excision tests the images of pushout squares, and reduction tests the image of a single
specified final object. The two assumptions on the source are independent. The test at `t`
compares the printed convention with `IsReduced`, which tests every final object.

We characterize a full subcategory by unique factorization of arbitrary diagrams through
its inclusion when all vertices satisfy the indicated predicate. This also checks that the
three subcomplexes are quasicategories. With both hypotheses the third subcategory is the
intersection of the first two inside the same functor category. -/
@[expose] public def HASpec.reducedExcisiveFunctors : Prop :=
  ∀ (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory],
    let Spanned (A : ((ihom C).obj D).Subcomplex) (P : (C ⟶ D) → Prop) : Prop :=
      (A : SSet.{u}).Quasicategory ∧
      ∀ (K : SSet.{u}) (g : K ⟶ (ihom C).obj D),
        (∃! h : K ⟶ (A : SSet.{u}), h ≫ A.ι = g) ↔
          ∀ k : K _⦋0⦌, P ((functionSpaceVertexEquiv C D).symm (g.app (op ⦋0⦌) k))
    let Exc (F : C ⟶ D) : Prop :=
      ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsPushoutSquare σ → IsPullbackSquare (σ ≫ F)
    let Red (t : C _⦋0⦌) (F : C ⟶ D) : Prop := IsFinal D (F.app (op ⦋0⦌) t)
    (AdmitsPushouts C →
      (∀ F : C ⟶ D, IsExcisive F ↔ Exc F) ∧ Spanned (excisiveFunctors C D) Exc) ∧
    (∀ t : C _⦋0⦌, IsFinal C t →
      (∀ F : C ⟶ D, IsReduced F ↔ Red t F) ∧ Spanned (reducedFunctors C D) (Red t)) ∧
    (AdmitsPushouts C → ∀ t : C _⦋0⦌, IsFinal C t →
      HigherAlgebra.Excision.reducedExcisiveFunctors C D =
        excisiveFunctors C D ⊓ reducedFunctors C D ∧
      Spanned (HigherAlgebra.Excision.reducedExcisiveFunctors C D) (fun F => Exc F ∧ Red t F))
