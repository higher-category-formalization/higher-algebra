module

public import HigherAlgebra.Excision.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter4.FiniteColimits
public import HigherToposTheory.Chapter4.Idempotents
public import LeanFormalizations.Quasicategories.FunctionSpaceVertices
public import Mathlib.Data.Set.Card

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open SSet.HomotopyCategory (homMk)
open HigherAlgebra.Excision (IsExcisive excisiveFunctors)
open scoped Simplicial

universe u

/-- Higher Algebra, Definition 6.1.1.3 (p. 1015). Let `C` have finite colimits and let `D` have
finite limits. A functor `F` is `n`-excisive if it carries strongly coCartesian `S`-cubes in `C` to
Cartesian `S`-cubes in `D`, where `S` is the set `{0, ..., n}`, here lifted to the universe `u`.
This is the condition `Excisive n F`.

`Cartesian` and `StronglyCocartesian` are the conditions of Definition 6.1.1.2, written with the
unique cone and cocones described there.

The clauses are:
(1) The full subcategory `Exc n` of `Fun(C, D)` on the `n`-excisive functors is an ∞-category. A
diagram in `Fun(C, D)` factors through it, in a unique way, if and only if all its vertices are
`n`-excisive functors.
(2) `F` is `0`-excisive if and only if it carries every edge of `C` to an equivalence in `D`.
(3) `F` is `1`-excisive if and only if it is excisive in the sense of Definition 1.4.2.1, that is,
if it carries pushout squares to pullback squares. So the two full subcategories agree.
Clause (1) is the definition. Clauses (2) and (3) are tests of the indexing by `n`. They are the
conclusions of the two examples after the definition. -/
@[expose] public def HASpec.nExcisiveFunctors : Prop :=
  let Cartesian {S : Type u} {C : SSet.{u}} (X : nerve (Set S) ⟶ C) : Prop :=
    ∃ c : simplicialJoin (Δ[0] : SSet.{u}) (nerve {T : Set S // T.Nonempty}) ⟶ nerve (Set S),
      simplicialJoinInl _ _ ≫ c = SSet.const (nerveVertex (∅ : Set S)) ∧
      simplicialJoinInr _ _ ≫ c = nerveMap (Subtype.mono_coe _).functor ∧ IsLimitDiagram (c ≫ X)
  let StronglyCocartesian {S : Type u} {C : SSet.{u}} (X : nerve (Set S) ⟶ C) : Prop :=
    ∀ T : Set S, ∃ c : simplicialJoin (nerve {T' : Set S // T' ⊆ T ∧ T'.encard ≤ 1})
        (Δ[0] : SSet.{u}) ⟶ nerve (Set S),
      simplicialJoinInl _ _ ≫ c = nerveMap (Subtype.mono_coe _).functor ∧
      simplicialJoinInr _ _ ≫ c = SSet.const (nerveVertex T) ∧ IsColimitDiagram (c ≫ X)
  let Excisive {C D : SSet.{u}} (n : ℕ) (F : C ⟶ D) : Prop :=
    ∀ X : nerve (Set (ULift.{u} (Fin (n + 1)))) ⟶ C,
      StronglyCocartesian X → Cartesian (X ≫ F)
  let FiniteLimits (A : SSet.{u}) : Prop :=
    ∀ (K : SSet.{u}) [K.Finite] (p : K ⟶ A), ∃ q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ A,
      simplicialJoinInr _ _ ≫ q = p ∧ IsLimitDiagram q
  ∀ (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory], AdmitsFiniteColimits C → FiniteLimits D →
    let Exc (n : ℕ) : ((ihom C).obj D).Subcomplex := fullSubcategory _ fun x ↦
      Excisive n ((functionSpaceVertexEquiv C D).symm (SSet.HomotopyCategory.objEquiv x))
    (∀ n, (Exc n : SSet.{u}).Quasicategory ∧
      ∀ (K : SSet.{u}) (g : K ⟶ (ihom C).obj D),
        (∃! h : K ⟶ (Exc n : SSet.{u}), h ≫ (Exc n).ι = g) ↔
          ∀ k : K _⦋0⦌, Excisive n ((functionSpaceVertexEquiv C D).symm (g.app (op ⦋0⦌) k))) ∧
    (∀ F : C ⟶ D, Excisive 0 F ↔
      ∀ (x y : C _⦋0⦌) (e : SSet.Edge x y), IsIso (homMk (e.map F))) ∧
    (∀ F : C ⟶ D, Excisive 1 F ↔ IsExcisive F) ∧ Exc 1 = excisiveFunctors C D
