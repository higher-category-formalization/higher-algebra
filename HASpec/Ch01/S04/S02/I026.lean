module

public import HigherToposTheory.Chapter1.WeakContractibility
public import HigherToposTheory.Chapter5.CompactlyGeneratedCategories
public import HigherToposTheory.Chapter5.Filtered
public import HigherToposTheory.Chapter5.LiteralPresentableSections
public import HigherToposTheory.Chapter5.LocalObjectsAndEquivalences
public import HigherToposTheory.Chapter5.PresheafAmbient
public import HigherToposTheory.Chapter5.PrintedPresheafDensity
public import LeanFormalizations.Quasicategories.InitialObjects

open CategoryTheory MonoidalClosed Opposite SSet HigherToposTheory
open HigherToposTheory.LiteralPresentableSections (IsAccessibleLocalization)
open LeanFormalizations.Quasicategories (IsZero IsPointed IsInitial IsFinal)
open scoped Simplicial

universe u v

/-- Higher Algebra, Lemma 1.4.2.26 (pp. 147–148). The pointed presheaves on
a small pointed quasicategory are the presheaves taking every zero object
to a final space. They form the localization at a map from an initial
presheaf to a final one.

We use the printed Yoneda embedding in the universe of the space classifier.
The same factorization appears in the assertions about zero objects, the
universal property and limit preservation. For the universal property the
ambient lift permits larger targets while keeping the bound on small diagrams
fixed at `u`. The closure assertions concern cones in the ambient presheaf
category. Compact generation uses the regular cardinal ω. -/
@[expose] public def HASpec.pointedPresheaves : Prop :=
  ∀ (C : SSet.{u}) [C.Quasicategory], IsPointed C →
    let A := (SSet.uliftFunctor.{u+1, u}).obj C
    let B := (SSet.uliftFunctor.{u+1, u}).obj C.op
    let P := printedPresheaves C
    let R : ObjectProperty P.HomotopyCategory := fun z =>
      let F := (functionSpaceVertexEquiv B spaces.{u}).symm (HomotopyCategory.objEquiv z)
      ∀ x : C _⦋0⦌, IsZero C x →
        IsFinal spaces.{u} (F.app (op ⦋0⦌) (printedYonedaEvaluationVertex x))
    let E := fullSubcategory P R
    let FromInitialToFinal (f : (Δ[1] : SSet.{u+1}) ⟶ P) :=
      IsInitial P (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) ∧
        IsFinal P (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))
    let ClosedColimits (K : SSet.{u+1}) :=
      ∀ q : simplicialRightCone K ⟶ P, IsColimitDiagram q →
        Subcomplex.range (simplicialRightConeDiagram.app K ≫ q) ≤ E → Subcomplex.range q ≤ E
    ((∃ f, FromInitialToFinal f) ∧
      ∀ f, FromInitialToFinal f → E = localObjectsSubcategory {f}) ∧
    (IsAccessibleLocalization.{u} R ∧ IsPresentableQuasicategory.{u, u+1} (E : SSet.{u+1})) ∧
    ∃ j : A ⟶ (E : SSet.{u+1}),
      (j ≫ E.ι = printedYonedaEmbedding C ∧ SimplicialMap.IsFullyFaithful j ∧
        ∀ x : C _⦋0⦌, IsZero C x → IsZero (E : SSet.{u+1}) (j.app (op ⦋0⦌) (ULift.up x))) ∧
      (∀ (D : SSet.{max (u+1) v}) [D.Quasicategory], PresheafAmbient.AdmitsSmallColimits.{u} D →
        let L := PresheafAmbient.ambientLift.{u, v}
        let FunL := fullSubcategory ((ihom (L.obj (E : SSet.{u+1}))).obj D) fun z =>
          PresheafAmbient.PreservesSmallColimits.{u}
            ((functionSpaceVertexEquiv _ D).symm (HomotopyCategory.objEquiv z))
        let Fun₀ := fullSubcategory ((ihom (L.obj A)).obj D) fun z =>
          let F := (functionSpaceVertexEquiv _ D).symm (HomotopyCategory.objEquiv z)
          ∀ x : C _⦋0⦌, IsZero C x →
            IsInitial D (F.app (op ⦋0⦌) (ULift.up (ULift.up x)))
        ∃ r : (FunL : SSet.{max (u+1) v}) ⟶ (Fun₀ : SSet.{max (u+1) v}),
          r ≫ Fun₀.ι = FunL.ι ≫ (pre (L.map j)).app D ∧ SimplicialMap.IsCategoricalEquivalence r) ∧
      IsPointed (E : SSet.{u+1}) ∧
      (∀ (K : SSet.{u+1}) [FunctorToTypes.Small.{u} K],
        (∀ q : simplicialLeftCone K ⟶ P, IsLimitDiagram q →
          Subcomplex.range (simplicialLeftConeDiagram.app K ≫ q) ≤ E → Subcomplex.range q ≤ E) ∧
        (IsWeaklyContractible K → ClosedColimits K) ∧
        (HigherToposTheory.IsFiltered K → ClosedColimits K)) ∧
      PreservesSmallLimitDiagrams.{u} j ∧
      IsCompactlyGeneratedQuasicategory.{u, u+1} (E : SSet.{u+1})
