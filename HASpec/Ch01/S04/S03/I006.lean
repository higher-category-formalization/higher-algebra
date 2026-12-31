module

public import HigherAlgebra.Spectra.Defs
public import HigherToposTheory.Chapter1.DiscreteSpaces
public import HigherToposTheory.Chapter1.WeakContractibility
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter5.Localizations
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SlicePresentability
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.InitialObjects
public import Mathlib.Algebra.Category.Grp.Basic

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open CartesianMonoidalCategory (snd lift)
open HigherAlgebra.FiniteSpaces HigherAlgebra.Spectra
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (IsPointed IsZero opEdgeMap)
open scoped Simplicial

universe u

/-- Higher Algebra, Proposition 1.4.3.6 (pp. 151–152).
1. The ∞-category `Sp = spectrumObjects spaces.{u}` of spectra is stable.
2. Let `Sp≤-1` denote the full subcategory of `Sp` spanned by those objects `X` such that the space
   `Ω∞(X) ∈ S` is contractible (`IsWeaklyContractible` of its underlying Kan complex). Then
   `Sp≤-1` determines an accessible t-structure on `Sp` (Definition 1.4.4.12: `Sp≥0` is
   presentable).
3. This t-structure on `Sp` is both left complete and right complete, and its heart `Sp♥` is
   canonically equivalent to `nerve AddCommGrpCat.{u}`: there is a categorical equivalence
   `F : Sp♥ ⟶ nerve AddCommGrpCat.{u}` whose composite with the forgetful functor to sets and
   `discreteSpaces.{u}` is homotopic to `Ω∞` restricted to `Sp♥`.

`Stable` lists the three conditions of Definition 1.1.1.9. `IsTStructure P Q`, `LeftComplete Q`,
and `RightComplete P` follow Definitions 1.2.1.4 and 1.2.1.17 and Remark 1.2.1.20. The 0-sphere
`s0` in `pointedFiniteSpaces.{u}` is characterized as any vertex equivalent to the image of the
generating one-point finite space under a left adjoint to `pointedObjectsTarget`. -/
@[expose] public def HASpec.spectraTStructure : Prop :=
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
  let Z : SSet.{u + 1} := nerve (ULift.{u + 1} ℤ)
  let point (n : ℤ) : Z _⦋0⦌ := ComposableArrows.mk₀ (ULift.up n)
  let arrow (m n : ℤ) (h : m ≤ n) : (Δ[1] : SSet.{u + 1}) ⟶ Z :=
    SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (homOfLE (ULift.up_le.2 h)))
  let diagram {K D : SSet.{u + 1}} (X : ((ihom K).obj D).HomotopyCategory) : K ⟶ D :=
    (functionSpaceVertexEquiv K D).symm (HomotopyCategory.objEquiv X)
  let IsTower {D : SSet.{u + 1}} (Q : ObjectProperty D.HomotopyCategory) (F : Z ⟶ D) : Prop :=
    (∀ n, shift Q (-n) (HomotopyCategory.mk (F.app (op ⦋0⦌) (point n)))) ∧
    ∀ (m n : ℤ) (h : m ≤ n), IsLocalizationMorphism (shift Q (-n)) (arrow m n h ≫ F)
  let completion {D : SSet.{u + 1}} (Q : ObjectProperty D.HomotopyCategory) :
      ((ihom Z).obj D).Subcomplex :=
    fullSubcategory ((ihom Z).obj D) fun X ↦ IsTower Q (diagram X)
  let Canonical {D : SSet.{u + 1}} (Q : ObjectProperty D.HomotopyCategory)
      (θ : D ⟶ completion Q) : Prop :=
    ∃ η : SSet.Homotopy (snd Z D) (uncurry (θ ≫ (completion Q).ι)), ∀ (n : ℤ) (x : D _⦋0⦌),
      IsLocalizationMorphism (shift Q (-n)) (lift (SSet.const (point n, x)) (𝟙 Δ[1]) ≫ η.h)
  let LeftComplete {D : SSet.{u + 1}} (Q : ObjectProperty D.HomotopyCategory) : Prop :=
    ∃ θ : D ⟶ completion Q, Canonical Q θ ∧ SSet.categoricalEquivalences θ
  let opposite {D : SSet.{u + 1}} (R : ObjectProperty D.HomotopyCategory) :
      ObjectProperty D.op.HomotopyCategory := fun X ↦
    R (HomotopyCategory.mk (SSet.opObjEquiv (HomotopyCategory.objEquiv X)))
  let IsCotower {D : SSet.{u + 1}} (P : ObjectProperty D.HomotopyCategory) (F : Z ⟶ D) : Prop :=
    (∀ n, shift P (-n) (HomotopyCategory.mk (F.app (op ⦋0⦌) (point n)))) ∧
    ∀ (m n : ℤ) (h : m ≤ n),
      IsLocalizationMorphism (opposite (shift P (-m))) (opEdgeMap (arrow m n h ≫ F))
  let cocompletion {D : SSet.{u + 1}} (P : ObjectProperty D.HomotopyCategory) :
      ((ihom Z).obj D).Subcomplex :=
    fullSubcategory ((ihom Z).obj D) fun X ↦ IsCotower P (diagram X)
  let Cocanonical {D : SSet.{u + 1}} (P : ObjectProperty D.HomotopyCategory)
      (θ : D ⟶ cocompletion P) : Prop :=
    ∃ η : SSet.Homotopy (uncurry (θ ≫ (cocompletion P).ι)) (snd Z D), ∀ (n : ℤ) (x : D _⦋0⦌),
      IsLocalizationMorphism (opposite (shift P (-n)))
        (opEdgeMap (lift (SSet.const (point n, x)) (𝟙 Δ[1]) ≫ η.h))
  let RightComplete {D : SSet.{u + 1}} (P : ObjectProperty D.HomotopyCategory) : Prop :=
    ∃ θ : D ⟶ cocompletion P, Cocanonical P θ ∧ SSet.categoricalEquivalences θ
  let pt : (finiteSpaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
    (toColimitClosure (fun K => K.Finite) onePointSpaceVertex).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0)
  let IsZeroSphere (s0 : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌) : Prop :=
    ∃ f : (finiteSpaces.{u} : SSet.{u + 1}) ⟶ (pointedFiniteSpaces.{u} : SSet.{u + 1}),
      IsQuasicategoryLeftAdjoint f (pointedObjectsTarget (finiteSpaces.{u} : SSet.{u + 1})) ∧
        Nonempty (HomotopyCategory.mk (f.app (op ⦋0⦌) pt) ≅ HomotopyCategory.mk s0)
  let Sp : SSet.{u + 1} := spectrumObjects spaces.{u}
  Sp.Quasicategory ∧ Stable Sp ∧ (∃ s0, IsZeroSphere s0) ∧
  ∀ s0, IsZeroSphere s0 →
    let Ωinf : Sp ⟶ spaces.{u} := (spectrumObjects spaces.{u}).ι ≫ evalAtVertex s0 spaces.{u}
    let belowNeg1 : ObjectProperty Sp.HomotopyCategory := fun X ↦
      IsWeaklyContractible (spaces.vertexEquiv (Ωinf.app (op ⦋0⦌) (HomotopyCategory.objEquiv X))).obj
    (∃! PQ : ObjectProperty Sp.HomotopyCategory × ObjectProperty Sp.HomotopyCategory,
      IsTStructure PQ.1 PQ.2 ∧ shift PQ.2 (-1) = belowNeg1) ∧
    ∀ (P Q : ObjectProperty Sp.HomotopyCategory),
      IsTStructure P Q → shift Q (-1) = belowNeg1 →
        IsPresentableQuasicategory.{u, u + 1} (fullSubcategory Sp P : SSet.{u + 1}) ∧
        LeftComplete Q ∧ RightComplete P ∧
        let heart : Sp.Subcomplex := fullSubcategory Sp (P ⊓ Q)
        ∃ F : (heart : SSet.{u + 1}) ⟶ nerve AddCommGrpCat.{u},
          SimplicialMap.IsCategoricalEquivalence F ∧
          AreHomotopic (F ≫ nerveMap (forget AddCommGrpCat.{u}) ≫ discreteSpaces.{u})
            (heart.ι ≫ Ωinf)
