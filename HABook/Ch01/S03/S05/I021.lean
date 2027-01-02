module

public import HASpec.Ch01.S03.S05.I021
import HigherAlgebra.GrothendieckAbelian.PresentableTStructure.DerivedCategory
import HigherToposTheory.Chapter5.FullSubcategoryCocompletion
import HigherToposTheory.Chapter5.SiftedPresheafGeneration

/-! # Proof of Higher Algebra, Proposition 1.3.5.21 -/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open CartesianMonoidalCategory (lift snd)
open LeanFormalizations.Quasicategories (opEdgeMap)
open SSet.HomotopyCategory (mk)
open HigherAlgebra HigherAlgebra.DGCategory HigherAlgebra.GrothendieckAbelian
open HigherAlgebra.Nerve HigherAlgebra.Stable
open HigherToposTheory.PointwiseKanExtension (oppositeObjectProperty oppositeObjectProperty_mk)
open scoped Simplicial ZeroObject

universe w v u

/-- Right completeness, with the opposite of a class written out. -/
private theorem exists_of_isRightComplete {C : SSet.{u}} {P : ObjectProperty C.HomotopyCategory}
    {O : ObjectProperty C.HomotopyCategory → ObjectProperty C.op.HomotopyCategory}
    (hO : O = oppositeObjectProperty) (h : IsRightComplete P) :
    let diagram (X : ((ihom intNerve).obj C).HomotopyCategory) : intNerve ⟶ C :=
      (SSet.functionSpaceVertexEquiv intNerve C).symm (SSet.HomotopyCategory.objEquiv X)
    let R : ((ihom intNerve).obj C).Subcomplex :=
      fullSubcategory ((ihom intNerve).obj C) fun X ↦
        (∀ n, HigherAlgebra.Stable.shift P (-n) (mk ((diagram X).app (op ⦋0⦌) (intVertex n)))) ∧
          ∀ (m n : ℤ) (h : m ≤ n), IsLocalizationMorphism
            (O (HigherAlgebra.Stable.shift P (-m))) (opEdgeMap (intArrow m n h ≫ diagram X))
    ∃ θ : C ⟶ R, (∃ η : SSet.Homotopy (uncurry (θ ≫ R.ι)) (snd intNerve C),
      ∀ (n : ℤ) (x : C _⦋0⦌), IsLocalizationMorphism (O (HigherAlgebra.Stable.shift P (-n)))
        (opEdgeMap (lift (SSet.const (intVertex n, x)) (𝟙 Δ[1]) ≫ η.h))) ∧
      SSet.categoricalEquivalences θ := by
  subst hO
  exact h

/-- Higher Algebra, Proposition 1.3.5.21. For every Grothendieck abelian category `A`, the derived
∞-category `D(A)` is presentable, and `(D(A)≥0, D(A)≤0)` is a t-structure on it that is accessible,
right complete and compatible with filtered colimits. -/
theorem HABook.grothendieckDerivedPresentableTStructure :
    HASpec.grothendieckDerivedPresentableTStructure.{w, v, u} := by
  intro A _ _ _ trivialCofibrations Fibrant Map d comp IsSub Fam Eqn op NerveData vertex
    FiberSequence CofiberSequence Stable Suspension shift IsTStructure Z point arrow diagram
    opposite IsCotower cocompletion Cocanonical RightComplete N e cx geZero leZero
  let M : (fullChainComplexDGCategory Fibrant).NerveModel :=
    ⟨N, fun n => (e.1 n).trans (Equiv.subtypeEquivRight fun x =>
        (isCoherent_fullChainComplexDGCategory_iff x).symm),
      fun m n α s => (e.2 m n α s).trans
        (pullback_fullChainComplexDGCategory α.toOrderHom (e.1 n s).1).symm⟩
  have htriv : trivialCofibrations =
      MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A _ := by
    ext X Y i
    exact and_congr_left' ⟨fun hi => HomologicalComplex.mono_of_mono_f i hi,
      fun (_ : Mono i) _ => inferInstance⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := presentable_stable_tStructure_of_fibrant.{w}
    (fun X ↦ Iff.of_eq (congrArg (fun P ↦ P.rlp (0 : X ⟶ 0)) htriv)) M
  have hop : @opposite N = oppositeObjectProperty := by
    funext R X
    induction X using SSet.HomotopyCategory.rec with | mk x => ?_
    exact propext (oppositeObjectProperty_mk R (SSet.opObjEquiv x)).symm
  refine ⟨h₁, h₂, h₃, h₄, h₅, ?_, fun K _ hK q hq hbase ↦ ?_⟩
  · exact exists_of_isRightComplete hop h₆
  · have hv (k : K _⦋0⦌) := (mem_fullSubcategory_obj_zero leZero _).1 (hbase _ ⟨k, rfl⟩)
    obtain ⟨r, rfl, -⟩ := hq.exists_lift_fullSubcategory hv
      (stableUnderColimitsOfShape_iff.1 (h₇ K hK) q hq hv)
    rintro n _ ⟨x, rfl⟩
    exact (r.app n x).property
