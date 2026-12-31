module

public import HASpec.Ch01.S02.S04.I012
import HigherAlgebra.Stable.CompleteSemisimplicialColimits
import HigherAlgebra.Stable.HeartHomological

/-!
# Semisimplicial objects with exact rows for a complete t-structure

The library theorem gives a colimit and shows that the image of every colimit is a cokernel
augmentation. We rewrite the second statement in terms of the map from `X 0` to the colimit.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open CartesianMonoidalCategory (lift snd)
open HigherAlgebra HigherAlgebra.Nerve HigherAlgebra.Pointed HigherAlgebra.SemiSimplicial
open HigherAlgebra.Stable
open HigherToposTheory.PointwiseKanExtension (oppositeObjectProperty oppositeObjectProperty_mk)
open LeanFormalizations.Quasicategories (opEdgeMap)
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u v w

/-- Right completeness, with the opposite of a class written out. -/
private theorem isRightComplete_of {C : SSet.{u}} {P : ObjectProperty C.HomotopyCategory}
    {O : ObjectProperty C.HomotopyCategory → ObjectProperty C.op.HomotopyCategory}
    (hO : O = oppositeObjectProperty)
    (hP : let diagram (X : ((ihom intNerve).obj C).HomotopyCategory) : intNerve ⟶ C :=
        (SSet.functionSpaceVertexEquiv intNerve C).symm (SSet.HomotopyCategory.objEquiv X)
      let R : ((ihom intNerve).obj C).Subcomplex :=
        fullSubcategory ((ihom intNerve).obj C) fun X ↦
          (∀ n, shift P (-n) (mk ((diagram X).app (op ⦋0⦌) (intVertex n)))) ∧
            ∀ (m n : ℤ) (h : m ≤ n), IsLocalizationMorphism (O (shift P (-m)))
              (opEdgeMap (intArrow m n h ≫ diagram X))
      ∃ θ : C ⟶ R, (∃ η : SSet.Homotopy (uncurry (θ ≫ R.ι)) (snd intNerve C),
        ∀ (n : ℤ) (x : C _⦋0⦌), IsLocalizationMorphism (O (shift P (-n)))
          (opEdgeMap (lift (SSet.const (intVertex n, x)) (𝟙 Δ[1]) ≫ η.h))) ∧
        SSet.categoricalEquivalences θ) : IsRightComplete P := by
  subst hO
  exact hP

public theorem HABook.completeExactColimit : HASpec.completeExactColimit.{v, w} := by
  intro C _ P Q (hC : IsStable C) (h : IsTStructure P Q) s hs hD T below above heart Pi₀ _ ι A _ _
    π₀ e hπ he c π face d
  obtain ⟨τle, τge, hle, hge, hπ⟩ := hπ
  replace hs : IsSuspensionSection s :=
    isSuspensionSection_iff.2 ⟨hs.1, fun x ↦ ⟨(hs.2 x).1, (hs.2 x).2.1, (hs.2 x).2.2⟩⟩
  replace hπ : IsDoubleTruncation P Q π₀ := h.isDoubleTruncation_of_shift_zero hC hle hge hπ
  obtain ⟨_, _, _, _, -, H, hG⟩ := hπ.exists_isHomological hC h he hs ι
  refine ⟨fun M n ↦ differential_comp_differential M n, ?_⟩
  intro K hQ hP X hK
  replace hP : IsRightComplete P := by
    refine isRightComplete_of (O := fun R X ↦
      R (mk (SSet.opObjEquiv (SSet.HomotopyCategory.objEquiv X)))) ?_ hP
    funext R X
    induction X using SSet.HomotopyCategory.rec with | mk x => ?_
    exact propext (oppositeObjectProperty_mk R (SSet.opObjEquiv x)).symm
  obtain ⟨h₁, h₂⟩ := exists_isColimitOf_and_isCokernelAugmentation.{v, w} hC h hQ hP hπ he hs H
    (X := X) hK
  exact ⟨h₁, fun W hW a ha q ↦
    (isCokernelAugmentation_iff (homotopyObjectFunctor π₀ e q) hW.1 ha).1 (h₂ W hW q)⟩
