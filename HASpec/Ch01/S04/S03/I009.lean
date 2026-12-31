module

public import HigherAlgebra.Spectra.Defs
public import HigherToposTheory.Chapter1.WeakContractibility
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter5.SiftedSimplicialSets
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects

open CategoryTheory MonoidalCategory Opposite SSet HigherToposTheory
open HigherAlgebra.FiniteSpaces HigherAlgebra.Spectra
open LeanFormalizations.Quasicategories (IsZero)
open scoped Simplicial

universe u

/-- Higher Algebra, Proposition 1.4.3.9 (p. 153). The functor `Ω∞ : Sp≥0 ⟶ S` preserves small
sifted colimits.

Here `Sp = spectrumObjects spaces.{u}` is the ∞-category of spectra, `s0` is any 0-sphere in
`pointedFiniteSpaces.{u}` (equivalent to the image of the generating one-point finite space under
a left adjoint to `pointedObjectsTarget`), `Ω∞` is evaluation at `s0`, and `(P, Q)` is the
canonical t-structure of Proposition 1.4.3.6 characterized by `shift Q (-1)` consisting of those
spectra `X` whose space `Ω∞(X)` is contractible. `Sp≥0` is the full subcategory on `P`.

A small sifted simplicial set is a `u`-small simplicial set `K : SSet.{u + 1}` satisfying
`IsSifted K` (HTT, Definition 5.5.8.1). Although the printed proof cites HTT Lemma 7.2.2.10
(which omits a finite-limits hypothesis in the printed HTT text), the corrected pinned HTT 7.2.2.10
(`HigherToposTheory/Chapter7/PointedGroupObjects.lean#L1688-L1693`) takes finite limits of the
ambient category (`S`, which admits all finite limits) and restricts the ambient
group-object/delooping comparison by connectivity, and the final application on HA p. 153 is at `S`
directly, so the statement of Proposition 1.4.3.9 is unaffected. -/
@[expose] public def HASpec.omegaInfinityPreservesSiftedColimits : Prop :=
  let vertex {D : SSet.{u + 1}} (σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ D) (i j : Fin 2) : D _⦋0⦌ :=
    σ.app (op ⦋0⦌) (squareShapeVertex i j)
  let FiberSequence {D : SSet.{u + 1}} (σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ D) : Prop :=
    IsZero D (vertex σ 0 1) ∧ IsPullbackSquare σ
  let CofiberSequence {D : SSet.{u + 1}} (σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ D) : Prop :=
    IsZero D (vertex σ 0 1) ∧ IsPushoutSquare σ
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
  let Sp : SSet.{u + 1} := spectrumObjects spaces.{u}
  (∃ s0, IsZeroSphere s0) ∧
  ∀ s0, IsZeroSphere s0 →
    let Ωinf : Sp ⟶ spaces.{u} := (spectrumObjects spaces.{u}).ι ≫ evalAtVertex s0 spaces.{u}
    let belowNeg1 : ObjectProperty Sp.HomotopyCategory := fun X ↦
      IsWeaklyContractible (spaces.vertexEquiv (Ωinf.app (op ⦋0⦌) (HomotopyCategory.objEquiv X))).obj
    ∀ (P Q : ObjectProperty Sp.HomotopyCategory),
      IsTStructure P Q → shift Q (-1) = belowNeg1 →
      let SpGe0 : Sp.Subcomplex := fullSubcategory Sp P
      ∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K], IsSifted K →
        ∀ q : simplicialRightCone K ⟶ (SpGe0 : SSet.{u + 1}),
          IsColimitDiagram q → IsColimitDiagram (q ≫ SpGe0.ι ≫ Ωinf)
