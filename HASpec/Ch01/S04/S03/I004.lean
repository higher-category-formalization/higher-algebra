module

public import HigherAlgebra.Spectra.Defs
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SlicePresentability
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects

open CategoryTheory MonoidalCategory Opposite SSet HigherToposTheory
open HigherAlgebra.FiniteSpaces HigherAlgebra.Spectra
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (IsFinal IsPointed IsZero)
open scoped Simplicial

universe u

/-- Higher Algebra, Proposition 1.4.3.4 (pp. 150–151). Let `C` be a presentable ∞-category, and
let `Sp(C)≤-1` be the full subcategory of `Sp(C)` spanned by those objects `X` such that
`Ω∞(X)` is a final object of `C`. Then `Sp(C)≤-1` determines an accessible t-structure on `Sp(C)`
in the sense of Definition 1.4.4.12.

The 0-sphere `s0` in `pointedFiniteSpaces.{u}` is characterized as any vertex isomorphic in the
homotopy category to the image of the generating one-point finite space under a left adjoint to
the forgetful functor `pointedObjectsTarget : pointedFiniteSpaces ⟶ finiteSpaces` (adjoining a
disjoint basepoint). The existence of such an `s0` is asserted explicitly, and for every such
`s0`, the evaluation functor `Ω∞ : Sp(C) ⟶ C` is `(spectrumObjects C).ι ≫ evalAtVertex s0 C`.

`Stable` lists the three conditions of Definition 1.1.1.9, and `IsTStructure P Q` lists the
conditions of Definition 1.2.1.4 with `shift Q (-1)` representing `Sp(C)≤-1`. Accessibility of
the t-structure is Definition 1.4.4.12: the full subcategory `Sp(C)≥0` on `P` is presentable. -/
@[expose] public def HASpec.spectrumObjectsTStructure : Prop :=
  let vertex {D : SSet.{u + 1}} (σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ D) (i j : Fin 2) : D _⦋0⦌ :=
    σ.app (op ⦋0⦌) (squareShapeVertex i j)
  let FiberSequence {D : SSet.{u + 1}} (σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ D) : Prop :=
    IsZero D (vertex σ 0 1) ∧ IsPullbackSquare σ
  let CofiberSequence {D : SSet.{u + 1}} (σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ D) : Prop :=
    IsZero D (vertex σ 0 1) ∧ IsPushoutSquare σ
  let Stable (D : SSet.{u + 1}) : Prop :=
    IsPointed D ∧
    (∀ f : Δ[1] ⟶ D, (∃ σ, FiberSequence σ ∧ squareRightEdge σ = f) ∧
      ∃ σ, CofiberSequence σ ∧ squareTopEdge σ = f) ∧
    ∀ σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ D, IsZero D (vertex σ 0 1) →
      (FiberSequence σ ↔ CofiberSequence σ)
  let Suspension {D : SSet.{u + 1}} (x y : D _⦋0⦌) : Prop :=
    ∃ σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ D, CofiberSequence σ ∧ IsZero D (vertex σ 1 0) ∧
      vertex σ 0 0 = x ∧ vertex σ 1 1 = y
  let shift {D : SSet.{u + 1}} (P : ObjectProperty D.HomotopyCategory) (n : ℤ) :
      ObjectProperty D.HomotopyCategory := fun X ↦
    ∃ s : ℤ → D _⦋0⦌, (∀ k, Suspension (s k) (s (k + 1))) ∧
      P (HomotopyCategory.mk (s 0)) ∧ HomotopyCategory.mk (s n) = X
  let IsTStructure {D : SSet.{u + 1}} (P Q : ObjectProperty D.HomotopyCategory) : Prop :=
    P.IsClosedUnderIsomorphisms ∧ Q.IsClosedUnderIsomorphisms ∧
    (∀ X Y, P X → shift Q (-1) Y → Subsingleton (X ⟶ Y)) ∧
    (shift P 1 ≤ P ∧ shift Q (-1) ≤ Q) ∧
    ∀ x : D _⦋0⦌, ∃ σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ D, FiberSequence σ ∧ vertex σ 1 0 = x ∧
      P (HomotopyCategory.mk (vertex σ 0 0)) ∧
      shift Q (-1) (HomotopyCategory.mk (vertex σ 1 1))
  let pt : (finiteSpaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
    (toColimitClosure (fun K => K.Finite) onePointSpaceVertex).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0)
  let IsZeroSphere (s0 : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌) : Prop :=
    ∃ f : (finiteSpaces.{u} : SSet.{u + 1}) ⟶ (pointedFiniteSpaces.{u} : SSet.{u + 1}),
      IsQuasicategoryLeftAdjoint f (pointedObjectsTarget (finiteSpaces.{u} : SSet.{u + 1})) ∧
        Nonempty (HomotopyCategory.mk (f.app (op ⦋0⦌) pt) ≅ HomotopyCategory.mk s0)
  (∃ s0, IsZeroSphere s0) ∧
  ∀ (C : SSet.{u + 1}) [C.Quasicategory], IsPresentableQuasicategory.{u, u + 1} C →
    let SpC : SSet.{u + 1} := spectrumObjects C
    SpC.Quasicategory ∧ Stable SpC ∧ IsPresentableQuasicategory.{u, u + 1} SpC ∧
    ∀ s0, IsZeroSphere s0 →
      let Ωinf : SpC ⟶ C := (spectrumObjects C).ι ≫ evalAtVertex s0 C
      let belowNeg1 : ObjectProperty SpC.HomotopyCategory := fun X ↦
        IsFinal C (Ωinf.app (op ⦋0⦌) (HomotopyCategory.objEquiv X))
      (∃! PQ : ObjectProperty SpC.HomotopyCategory × ObjectProperty SpC.HomotopyCategory,
        IsTStructure PQ.1 PQ.2 ∧ shift PQ.2 (-1) = belowNeg1) ∧
      ∀ (P Q : ObjectProperty SpC.HomotopyCategory),
        IsTStructure P Q → shift Q (-1) = belowNeg1 →
          IsPresentableQuasicategory.{u, u + 1} (fullSubcategory SpC P : SSet.{u + 1})
