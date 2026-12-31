module

public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter4.FiniteColimits
public import HigherToposTheory.Chapter4.Idempotents
public import HigherToposTheory.Chapter5.Localizations
public import LeanFormalizations.Quasicategories.FunctionSpaceVertices
public import LeanFormalizations.Quasicategories.InitialObjects
public import Mathlib.Data.Set.Card

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

/-- Higher Algebra, Theorem 6.1.1.10 (p. 1016). Let `C` have finite colimits and a final object, and
let `D` be differentiable. Let `Exc` be the full subcategory of `Fun(C, D)` on the `n`-excisive
functors.
(1) The inclusion of `Exc` has a left adjoint `P : Fun(C, D) ⟶ Exc`.
(2) Every such left adjoint is left exact: it carries limit cones over finite simplicial sets to
limit cones in `Exc`.
The number `n` is any natural number. Adjoint functors are those of Higher Topos Theory, Definition
5.2.2.1. Left adjoints are unique up to equivalence, so (2) is about the functor in (1).

`Cartesian` and `StronglyCocartesian` are the conditions of Definition 6.1.1.2, written with the
unique cone and cocones described there.
`Excisive n` is the condition of Definition 6.1.1.3. `Differentiable` lists the conditions (a), (b)
and (c) of Definition 6.1.1.6. Both ∞-categories lie in the same universe. No size condition is
printed, and none is added. -/
@[expose] public def HASpec.nExcisiveApproximation : Prop :=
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
  let sequence : SSet.{u} := nerve (ULift.{u} ℕ)
  let IsColimitFunctor {C : SSet.{u}} (L : (ihom sequence).obj C ⟶ C) : Prop :=
    ∃ s : (ihom sequence).obj C ⟶ (ihom (simplicialJoin sequence (Δ[0] : SSet.{u}))).obj C,
      s ≫ (pre (simplicialJoinInl _ _)).app C = 𝟙 _ ∧
      s ≫ (pre (simplicialJoinInr _ _)).app C ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) C = L ∧
      ∀ x, IsColimitDiagram ((functionSpaceVertexEquiv _ C).symm (s.app (op ⦋0⦌) x))
  let LeftExact {A B : SSet.{u}} (F : A ⟶ B) : Prop :=
    ∀ (K : SSet.{u}) [K.Finite] (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ A),
      IsLimitDiagram q → IsLimitDiagram (q ≫ F)
  let SequentialColimits (C : SSet.{u}) : Prop :=
    ∀ p : sequence ⟶ C, ∃ q : simplicialJoin sequence (Δ[0] : SSet.{u}) ⟶ C,
      simplicialJoinInl _ _ ≫ q = p ∧ IsColimitDiagram q
  let Differentiable (C : SSet.{u}) : Prop :=
    FiniteLimits C ∧ SequentialColimits C ∧ ∀ L, IsColimitFunctor (C := C) L → LeftExact L
  ∀ (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory],
    AdmitsFiniteColimits C → (∃ t : C _⦋0⦌, IsFinal C t) → Differentiable D → ∀ n : ℕ,
      let Exc : ((ihom C).obj D).Subcomplex := fullSubcategory _ fun x ↦
        Excisive n ((functionSpaceVertexEquiv C D).symm (SSet.HomotopyCategory.objEquiv x))
      (∃ P : (ihom C).obj D ⟶ (Exc : SSet.{u}), IsQuasicategoryLeftAdjoint P Exc.ι) ∧
      ∀ P : (ihom C).obj D ⟶ (Exc : SSet.{u}), IsQuasicategoryLeftAdjoint P Exc.ι → LeftExact P
