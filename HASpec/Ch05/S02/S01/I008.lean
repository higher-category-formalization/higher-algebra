module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter2.InitialFinalObjects
public import LeanFormalizations.Quasicategories.FinalObjects
public import LeanFormalizations.Quasicategories.LeftRightFibrations

open CategoryTheory Limits Opposite HigherToposTheory
open LeanFormalizations.Quasicategories (IsFinal boundaryLastVertex rightFibrations)
open scoped Simplicial

universe u

/-- Higher Algebra, Definition 5.2.1.8 (p. 807). Let `p : M ⟶ C × D` be a pairing of ∞-categories,
that is, a right fibration as in 5.2.1.5. The definition has a left and a right version. They are
the same notions for the two components `q` of `p`, the map from `M` to `C` for the left version and
the map from `M` to `D` for the right version.

`fiber q b` is the fiber product of `M` with the point `b`. `Universal q m` is the printed condition
that `m` is a final object of the fiber through `m`. Here `IsHFinal` is the definition of final
objects in Higher Topos Theory by mapping spaces. So `Universal (p ≫ prod.fst) m` says that `m` is
left universal and `Universal (p ≫ prod.snd) m` says that `m` is right universal. `Spanned q` is
the full subcategory of `M` on the universal objects, the printed `M^L` or `M^R`.
`Representable q` says that there is a universal object over each object of the target. For the two
components this is the printed left and right representable.

For both components the clauses check that these notions make sense and compare them with other
descriptions.
1. The fibers are ∞-categories.
2. An object `m` is universal exactly when each boundary of a simplex of positive dimension which
   lies in the fiber through `m` and has last vertex `m` can be filled in this fiber.
3. A simplex of `M` is in `Spanned q` exactly when all its vertices are universal. This simplicial
   set is an ∞-category.
4. `Representable q` holds exactly when each fiber of `q` has a final object, in the sense of the
   library's `IsFinal`. -/
@[expose] public def HASpec.universalObjectsOfPairings : Prop :=
  let fiber {M B : SSet.{u}} (q : M ⟶ B) (b : B _⦋0⦌) : SSet.{u} :=
    pullback q (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)
  let Universal {M B : SSet.{u}} (q : M ⟶ B) (m : M _⦋0⦌) : Prop :=
    ∃ z : (fiber q (q.app (op ⦋0⦌) m)) _⦋0⦌,
      (pullback.fst q (SSet.const (q.app (op ⦋0⦌) m) : (Δ[0] : SSet.{u}) ⟶ B)).app (op ⦋0⦌) z = m ∧
        SimplicialMap.IsHFinal z
  let Spanned {M B : SSet.{u}} (q : M ⟶ B) : M.Subcomplex :=
    fullSubcategory M fun X ↦ ∃ m, SSet.HomotopyCategory.mk m = X ∧ Universal q m
  let Representable {M B : SSet.{u}} (q : M ⟶ B) : Prop :=
    ∀ b : B _⦋0⦌, ∃ m : M _⦋0⦌, q.app (op ⦋0⦌) m = b ∧ Universal q m
  let Claims {M B : SSet.{u}} (q : M ⟶ B) : Prop :=
    (∀ b : B _⦋0⦌, (fiber q b).Quasicategory) ∧
    (∀ m : M _⦋0⦌, Universal q m ↔
      ∀ (n : ℕ) (f : (∂Δ[n + 1] : SSet.{u}) ⟶ M),
        f.app (op ⦋0⦌) (boundaryLastVertex n) = m → f ≫ q = SSet.const (q.app (op ⦋0⦌) m) →
          ∃ g : Δ[n + 1] ⟶ M, ∂Δ[n + 1].ι ≫ g = f ∧ g ≫ q = SSet.const (q.app (op ⦋0⦌) m)) ∧
    ((∀ (n : ℕ) (s : M _⦋n⦌), s ∈ (Spanned q).obj (op ⦋n⦌) ↔
        ∀ i : Fin (n + 1), Universal q (M.map (⦋0⦌.const ⦋n⦌ i).op s)) ∧
      (Spanned q : SSet.{u}).Quasicategory) ∧
    (Representable q ↔ ∀ b : B _⦋0⦌, ∃ z : (fiber q b) _⦋0⦌, IsFinal (fiber q b) z)
  ∀ (C D M : SSet.{u}) [C.Quasicategory] [D.Quasicategory] (p : M ⟶ C ⨯ D), rightFibrations p →
    Claims (p ≫ prod.fst) ∧ Claims (p ≫ prod.snd)
