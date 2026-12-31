module

public import HASpec.Ch03.S01.S01.I009
import HigherAlgebra.RelativeSlices.UndercategoryComparisonFamilies
import LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory
import LeanFormalizations.Quasicategories.SimplicialSubcomplexPullbacks

/-!
# Comparison of undercategories for families of weak operadic colimit diagrams

The general statement about families of diagrams is applied to the map of active subcategories.
This map is a base change of the given fibration, so it is an inner fibration.
-/

open CategoryTheory HigherAlgebra HigherAlgebra.RelativeSlices HigherToposTheory Limits
  MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open LeanFormalizations.Quasicategories (isPullback_simplicialJoinInl_color)
open scoped Simplicial

universe u

namespace HABook

/-- The binary product with the canonical projections of the product over `Fin 2`. -/
private noncomputable def piFinTwoIso (K : Fin 2 → SSet.{u}) : ∏ᶜ K ≅ K 0 ⊗ K 1 where
  hom := lift (Pi.π K 0) (Pi.π K 1)
  inv := Pi.lift (Fin.cons (CartesianMonoidalCategory.fst _ _)
    (Fin.cons (CartesianMonoidalCategory.snd _ _) finZeroElim))
  hom_inv_id := by
    refine Pi.hom_ext _ _ fun i ↦ ?_
    fin_cases i
    · simp
    · simp
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp

/-- A map between subcomplexes that is the base change of an inner fibration is an inner
fibration. -/
private theorem innerFibration_of_preimage {X Y : SSet.{u}} (q : X ⟶ Y) [InnerFibration q]
    {R : X.Subcomplex} {S : Y.Subcomplex} (h : R = S.preimage q)
    (f : (R : SSet.{u}) ⟶ (S : SSet.{u})) (hf : f ≫ S.ι = R.ι ≫ q) : InnerFibration f := by
  subst h
  obtain rfl : f = S.fromPreimage q :=
    (cancel_mono S.ι).1 (hf.trans (S.fromPreimage_ι q).symm)
  exact (innerFibration_iff _).2
    (innerFibrations.of_isPullback (S.isPullback_fromPreimage q).flip (mem_innerFibrations q))

/-- Higher Algebra, Lemma 3.1.1.9 (p. 321). -/
public theorem weakOperadicColimitRelativeComparison :
    HASpec.weakOperadicColimitRelativeComparison.{u} := by
  delta HASpec.weakOperadicColimitRelativeComparison
  intro inert active ρ isInfinityOperad inertEdge activeEdge isOperadMap isOperadFibration actSub
    fiberOne fiberOneToAct underOneAct comparison IsWeakOperadicColimit O C _ _ r q _ _ hq K p' h
  have : InnerFibration q := IsCategoricalFibration.innerFibration hq.2
  have hpre : actSub (q ≫ r) = (actSub r).preimage q := by
    ext n s
    refine forall_congr' fun α ↦ ?_
    rw [← NatTrans.naturality_apply, ← yonedaEquiv_symm_comp]
    simp only [activeEdge, Category.assoc]
  have : Mono (simplicialRightConeDiagram.app (K 1)) :=
    MorphismProperty.of_isPullback (P := MorphismProperty.monomorphisms SSet.{u})
      (isPullback_simplicialJoinInl_color (K 1) Δ[0]).flip
      (inferInstanceAs (Mono (stdSimplex.δ (1 : Fin 2))))
  let qAct : (actSub (q ≫ r) : SSet.{u}) ⟶ (actSub r : SSet.{u}) :=
    Subcomplex.lift ((actSub (q ≫ r)).ι ≫ q) (by
      rintro n _ ⟨s, rfl⟩
      exact (congrArg (fun R : C.Subcomplex ↦ s.1 ∈ R.obj n) hpre).mp s.2)
  let qOne : fiberOne (q ≫ r) ⟶ fiberOne r :=
    pullback.lift (pullback.fst _ _ ≫ q) (pullback.snd _ _)
      (by rw [Category.assoc, pullback.condition])
  have hqOne : qOne ≫ fiberOneToAct r = fiberOneToAct (q ≫ r) ≫ qAct := by
    apply (cancel_mono (actSub r).ι).1
    change qOne ≫ pullback.fst _ _ = pullback.fst _ _ ≫ q
    exact pullback.lift_fst _ _ _
  have : InnerFibration qAct := innerFibration_of_preimage q hpre qAct rfl
  have he : (piFinTwoIso K).hom ≫ K 0 ◁ simplicialRightConeDiagram.app (K 1) =
      lift (Pi.π K 0) (Pi.π K 1 ≫ simplicialRightConeDiagram.app (K 1)) := by
    simp [piFinTwoIso]
  exact trivialKanFibrations_underAlongComparison_of_vertices hqOne
    (simplicialRightConeDiagram.app (K 1)) p' h (piFinTwoIso K) he rfl rfl rfl
    (Category.assoc _ _ _).symm

end HABook
