module

public import HASpec.Ch02.S02.S04.I001
import HigherAlgebra.Operad.Examples
import HigherAlgebra.Operad.InertActiveFactorization
import HigherAlgebra.Operad.OperadFibration
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter4.FullSubcategoryIsofibration
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration
import HigherToposTheory.Chapter7.CellLikePullback.RTopSquareCriterion
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import HigherToposTheory.Chapter7.PresheafProductTopoi

public section

open CategoryTheory HigherAlgebra HigherToposTheory Limits MonoidalClosed SSet
open HigherToposTheory.SimplicialMap (IsCategoricalFibration isCategoricalFibration_iff_categoricalFibrations)
open scoped Simplicial

universe u

/-- Higher Algebra, Construction 2.2.4.1. Active arrows form the right class of the
inert–active factorization system. Their full subcategory is closed under equivalences,
so restriction of source evaluation gives the categorical fibration used in the envelope. -/
theorem HABook.monoidalEnvelope : HASpec.monoidalEnvelope.{u} := by
  delta HASpec.monoidalEnvelope
  intro inert active ρ isInfinityOperad inertEdge activeEdge isOperadMap isOperadFibration
    vertex Arrow Act ev₀ Env
  refine ⟨?_, Operad.isInfinityOperad_id, fun _ _ _ ↦ Operad.IsInfinityOperad.isOperadFibration⟩
  intro O _ r hr
  let edge := (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) O).symm
  let P : ObjectProperty (Arrow O).HomotopyCategory :=
    fun X ↦ activeEdge r (edge (HomotopyCategory.objEquiv X))
  have : (Arrow O).Quasicategory := quasicategory_ihom _ O
  have : P.IsClosedUnderIsomorphisms := by
    refine ⟨fun {X Y} i h ↦ ?_⟩
    refine (Operad.HasInertLifts.isFactorizationSystem (p := r) hr.1).right_retract
      (g := edge (HomotopyCategory.objEquiv X)) ?_ h
    have eq (Z : (Arrow O).HomotopyCategory) :
        HomotopyCategory.mk (arrowVertex (edge (HomotopyCategory.objEquiv Z))) = Z :=
      congrArg HomotopyCategory.mk (edge.symm_apply_apply (HomotopyCategory.objEquiv Z))
    delta IsEdgeRetract
    rw [eq, eq]
    exact ⟨⟨i.inv, i.hom, i.inv_hom_id⟩⟩
  have hi : categoricalFibrations (Act O r).ι := categoricalFibrations_fullSubcategory_ι P
  have he : categoricalFibrations (ev₀ O) :=
    categoricalFibrations_of_quasicategoryIsofibrations
      (CellLikePullback.quasicategoryIsofibrations_evalAtVertex _)
  have ha := categoricalFibrations.comp_mem _ _ hi he
  refine ⟨fullSubcategory_quasicategory P, IsCategoricalFibration.of_categoricalFibrations hi,
    IsCategoricalFibration.of_categoricalFibrations ha, ?_⟩
  intro C _ s p _ hp
  have sq := IsPullback.of_hasPullback p ((Act O r).ι ≫ ev₀ O)
  have hf : IsCategoricalFibration (pullback.fst p ((Act O r).ι ≫ ev₀ O)) :=
    IsCategoricalFibration.of_categoricalFibrations (categoricalFibrations.of_isPullback sq.flip ha)
  have hs : IsCategoricalFibration (pullback.snd p ((Act O r).ι ≫ ev₀ O)) :=
    IsCategoricalFibration.of_categoricalFibrations (categoricalFibrations.of_isPullback sq
      ((isCategoricalFibration_iff_categoricalFibrations p).1 hp.2))
  have := hf.innerFibration
  refine ⟨quasicategory_of_innerFibration (pullback.fst p ((Act O r).ι ≫ ev₀ O)), hf, hs, ?_⟩
  intro res₀ const₀
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have : IsIso (evalAtVertex pt O) :=
    PresheafProductTopoi.isIso_evalAtVertex_of_hom_ext pt (fun f g ↦ stdSimplex.isTerminalObj₀.hom_ext f g)
  have hc : const₀ ≫ evalAtVertex pt O = 𝟙 O := by
    rw [comp_evalAtVertex]
    simp only [const₀, uncurry_curry, CartesianMonoidalCategory.lift_snd]
  have : IsIso const₀ := IsIso.of_isIso_fac_right hc
  have hres : ev₀ O ≫ const₀ = res₀ := by
    apply (cancel_mono (evalAtVertex pt O)).1
    rw [Category.assoc, hc, Category.comp_id]
    dsimp only [res₀]
    rw [pre_app_comp_evalAtVertex, stdSimplex.δ_one_eq_const]
    rfl
  let j := pullback.map p ((Act O r).ι ≫ ev₀ O) (p ≫ const₀) ((Act O r).ι ≫ res₀)
    (𝟙 C) (𝟙 _) const₀ (by simp) (by rw [Category.assoc, hres, Category.id_comp])
  exact ⟨asIso j, by simp [j, pullback.map], by simp [j, pullback.map]⟩
