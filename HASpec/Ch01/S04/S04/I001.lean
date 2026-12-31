module

public import HigherToposTheory.Chapter4.KappaSmallColimits
public import HigherToposTheory.Chapter5.KappaCompactLeftFibrations
public import HigherToposTheory.Chapter5.PresheafAmbient
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.StableQuasicategories
public import Mathlib.CategoryTheory.Limits.Shapes.Products

open CategoryTheory Limits MonoidalCategory Opposite SSet HigherToposTheory
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits PreservesSmallColimits)
open LeanFormalizations.Quasicategories (IsStableQuasicategory IsZero)
open scoped Simplicial

universe u

/-- Higher Algebra, Proposition 1.4.4.1 (p. 154). Smallness is relative
to universe `u`. For coproducts the bound is the cardinal of that universe.

1. A stable ∞-category admits small colimits iff it admits small coproducts.
2. Between stable ∞-categories admitting small colimits, an exact functor
   preserves small colimits iff it preserves small coproducts.
3. In such a category an object is compact iff every map from it into a
   small coproduct factors up to homotopy through a finite subcoproduct.

In (3) the legs of an ∞-categorical coproduct exhibit a coproduct in the
homotopy category. We use arbitrary colimiting cofans there. The comparison
from the subcoproduct is induced by the original injections. Equality of
morphisms in the homotopy category expresses factorization up to homotopy. -/
@[expose] public def HASpec.stableColimitsAndCompactness : Prop :=
  let κ := Cardinal.univ.{u, u+1}
  let Fiber {C : SSet.{u+1}} (σ : (Δ[1] : SSet.{u+1}) ⊗ Δ[1] ⟶ C) :=
    IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 0 1)) ∧ IsPullbackSquare σ
  let Exact {C D : SSet.{u+1}} (F : C ⟶ D) :=
    (∀ x, IsZero C x → IsZero D (F.app (op ⦋0⦌) x)) ∧
    ∀ σ : (Δ[1] : SSet.{u+1}) ⊗ Δ[1] ⟶ C, Fiber σ → Fiber (σ ≫ F)
  ∀ (C : SSet.{u+1}) [C.Quasicategory], IsStableQuasicategory C →
    (AdmitsSmallColimits.{u} C ↔ AdmitsKappaSmallCoproducts C κ) ∧
    (AdmitsSmallColimits.{u} C →
      (∀ (D : SSet.{u+1}) [D.Quasicategory], IsStableQuasicategory D →
        AdmitsSmallColimits.{u} D → ∀ F : C ⟶ D, Exact F →
          (PreservesSmallColimits.{u} F ↔ PreservesKappaSmallCoproducts F κ)) ∧
      ∀ X : C _⦋0⦌, IsCompactObject.{u+1, u} X ↔
        ∀ (I : Type (u+1)) [Small.{u} I] (Y : I → C.HomotopyCategory) (c : Cofan Y),
          Nonempty (IsColimit c) → ∀ f : HomotopyCategory.mk X ⟶ c.pt,
          ∃ (s : Finset I) (d : Cofan (fun i : ↥s => Y i.val)) (hd : IsColimit d)
            (g : HomotopyCategory.mk X ⟶ d.pt),
            g ≫ Cofan.IsColimit.desc hd (fun i => c.inj i.val) = f)
