module

public import HASpec.Ch02.S02.S06.I011
import HigherAlgebra.Operad.InertTransport
import HigherAlgebra.Operad.NormMappingSpaces.NormCylinder
import HigherAlgebra.Quasicategories.MappingSpaceEquivalences
import HigherAlgebra.Quasicategory.MappingSpaceEndpoints

/-!
# Mapping spaces in a norm of ∞-operads

This file proves `HASpec.dayConvolutionMultimorphismSpace` (Higher Algebra, Proposition 2.2.6.11)
from the library results in `HigherAlgebra.Operad.NormMappingSpaces`.
-/

open CategoryTheory CartesianMonoidalCategory HigherAlgebra HigherAlgebra.Operad
  HigherAlgebra.Operad.NormMappingSpaces HigherAlgebra.Quasicategory HomotopicalAlgebra Limits
  MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory (AreHomotopic IsCocartesianFibration functorSimplicialSet_quasicategory
  overMappingSpaceHomEquiv)
open HigherToposTheory.PresentableFibrations (strictFiber)
open LeanFormalizations.Quasicategories
open HigherAlgebra.Operad.Corolla (activeEdge_comp_corollaProj)
open scoped Simplicial

universe u

namespace HABook

/-- The equivalence of mapping spaces can be composed with the change of endpoints. -/
private theorem mappingSpaces_of_endpoints {A B B' : SSet.{u}} {Q : (A ⟶ B) → Prop} {H H' : Prop}
    [B.KanComplex] [B'.KanComplex] (h : H) (h' : H')
    (hψ : ∃ ψ, Q ψ ∧ A.KanComplex ∧ HasSimplicialHomotopyInverse ψ)
    (he : ∃ e : B ⟶ B', HasSimplicialHomotopyInverse e) :
    (∃ ψ, Q ψ ∧ HasSimplicialHomotopyInverse ψ) ∧ H ∧ H' ∧
      ∃ χ : A ⟶ B', HasSimplicialHomotopyInverse χ := by
  obtain ⟨ψ, hψ, _, hψ'⟩ := hψ
  obtain ⟨e, he⟩ := he
  exact ⟨⟨ψ, hψ, hψ'⟩, h, h', ψ ≫ e, Quasicategories.hasSimplicialHomotopyInverse_comp hψ' he⟩

/-- Higher Algebra, Proposition 2.2.6.11: active multimorphism spaces in a norm of ∞-operads are
homotopy equivalent to mapping spaces in `Fun(∏ C_{X_i}, D_φ)`. -/
public theorem dayConvolutionMultimorphismSpace : HASpec.dayConvolutionMultimorphismSpace.{u} := by
  unfold HASpec.dayConvolutionMultimorphismSpace
  dsimp only
  intro O C D E _ _ _ _ r p q qE α hO hp hD hq hE hqE hNorm hα N Xi φ hXi hφ gX hgX
    Fi G vFi vG vF eF FC eC T M RD Ftilde hFi hG heF hFC heC hM₀ hM₁ hMp hMc hRD hFtilde
  change IsInfinityOperad r at hO
  change IsCocartesianFibration p ∧ IsInfinityOperad (p ≫ r) at hp
  change IsInfinityOperad (q ≫ r) at hD
  change IsOperadFibration (q ≫ r) r q at hq
  change IsInfinityOperad (qE ≫ r) at hE
  change IsOperadFibration (qE ≫ r) r qE at hqE
  change IsDirectSum r Xi _ gX at hgX
  obtain ⟨_, hα_op, algNorm⟩ := hNorm
  change IsOperadMap (pullback.snd qE p ≫ p ≫ r) (pullback.fst p q ≫ p ≫ r) α at hα_op
  have hFC' : ∀ i, ∃ H, IsEdgeTransport p (gX i) (FC i) H :=
    fun i ↦ let ⟨H, h0, h1, hp', hc⟩ := hFC i; ⟨H, ⟨h0, h1, hp', hc⟩⟩
  have hRD' : ∀ i, ∃ H, IsEdgeTransport q (gX i) (RD i) H :=
    fun i ↦ let ⟨H, h0, h1, hq', hc⟩ := hRD i; ⟨H, ⟨h0, h1, hq', hc⟩⟩
  have iq : InnerFibration q :=
    HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration hq.2
  have hβ : (α ≫ pullback.snd p q) ≫ q = pullback.snd qE p ≫ p := by
    rw [Category.assoc, ← pullback.condition, reassoc_of% hα]
  have hβ' := isInertEdge_comp_snd hO hp.1 hp.2 hD hq hα_op
  have heC' := categoricalEquivalences_of_areHomotopic_lift hO hp.1 hp.2 hgX hFC' heC
  have h₀ : AreHomotopic (eC ≫ normEvaluation p q qE α hα _ vF) Ftilde :=
    areHomotopic_comp_of_isDirectSum hO hp.1 hp.2 hD hq hE hqE hβ hβ' hgX heF hFC' hRD'
      (F' := fun i ↦ normEvaluation p q qE α hα (Xi i) (vFi i)) (pullback.lift_fst _ _ _)
      (fun i ↦ pullback.lift_fst _ _ _) hFi heC hFtilde
  have : InnerFibration (pullback.fst φ q) := (innerFibration_iff _).2
    (innerFibrations.of_isPullback (IsPullback.of_hasPullback φ q).flip (mem_innerFibrations q))
  have : (pullback φ q).Quasicategory := quasicategory_of_innerFibration (pullback.fst φ q)
  have := functorSimplicialSet_quasicategory (∏ᶜ fun i ↦ strictFiber p (Xi i)) (pullback φ q)
  have hM (x y : ((ihom (∏ᶜ fun i ↦ strictFiber p (Xi i))).obj (pullback φ q)) _⦋0⦌) :=
    cylinderMappingFiber_kanComplex x y
  have h₀' := h₀.comp_right (pullback.lift (SSet.const (stdSimplex.obj₀Equiv.symm 0))
    (pullback.fst q _) (by rw [SSet.const_comp, pullback.condition, SSet.comp_const]) :
      strictFiber q _ ⟶ pullback φ q)
  have h₁' := (hG.comp_right (pullback.lift (SSet.const (stdSimplex.obj₀Equiv.symm 1))
    (pullback.fst q _) (by rw [SSet.const_comp, pullback.condition, SSet.comp_const]) :
      strictFiber q _ ⟶ pullback φ q)).comp_left T
  rw [Category.assoc] at h₀'
  refine mappingSpaces_of_endpoints h₀' h₁' ?_
    (exists_hasSimplicialHomotopyInverse_cylinderMappingFiber_of_areHomotopic h₀' h₁')
  have hl (i : Fin 2) (A : SSet.{u}) : lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
      lift (snd A Δ[1]) (fst A Δ[1]) = leftCylinderEndpoint i A := by simp [leftCylinderEndpoint]
  have hm₀ : eC ≫ pullback.fst p _ = ι₀ ≫ lift (snd _ _) (fst _ _) ≫ M := by
    rw [← hM₀, ← hl, Category.assoc]; rfl
  have hm₁ : T ≫ pullback.fst p _ = ι₁ ≫ lift (snd _ _) (fst _ _) ≫ M := by
    rw [← hM₁, ← hl, Category.assoc]; rfl
  refine exists_normCylinder (β := α ≫ pullback.snd p q) hO hp.1 hp.2 hD hq hE hqE (hβ := hβ)
    (fun f hA hf ↦ exists_normAlgebras hO hp.1 hp.2 hD hq hα hβ hA hf (algNorm _ f hA hf))
    (hφ.trans (activeEdge_comp_corollaProj N).symm) (m := lift (snd _ _) (fst _ _) ≫ M)
    (by rw [Category.assoc, hMp, lift_fst_assoc]) (fun c ↦ by
      rw [← Category.assoc, comp_lift, lift_snd, lift_fst]
      exact hMc c) heC' hm₀ (v₀ := vF) (v₁ := vG) ?_ ?_ (fun w ↦ ?_) (fun w ↦ ?_)
    ?_ ?_ (IsPullback.of_hasPullback _ _) ?_ ?_
  · rw [Category.assoc, Category.assoc, pullback.lift_fst, SSet.comp_const, SSet.comp_const]
  · rw [Category.assoc, Category.assoc, pullback.lift_fst, SSet.comp_const, SSet.comp_const]
  · exact .trans (by rw [Category.assoc, Category.assoc, pullback.lift_snd]; rfl)
      (comp_normEvaluation_fst p q qE α hα vF eC hm₀ w)
  · exact .trans (by rw [Category.assoc, Category.assoc, pullback.lift_snd]; rfl)
      (comp_normEvaluation_fst p q qE α hα vG T hm₁ w)
  · rw [pullback.lift_fst, overMappingSpaceHomEquiv_eq]; rfl
  · rw [pullback.lift_fst, overMappingSpaceHomEquiv_eq]; rfl
  · exact pullback.lift_fst _ _ _
  · rw [pullback.lift_snd]
    exact associator_comp_eq_normFamily _
      (congrArg Subtype.val (Equiv.congr_fun (overMappingSpaceHomEquiv_eq qE φ _) _)) rfl _ _ _ _

end HABook
