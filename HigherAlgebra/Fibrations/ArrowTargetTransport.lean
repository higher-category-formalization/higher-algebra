module

public import HigherAlgebra.Fibrations.CocartesianArrows
public import HigherAlgebra.Quasicategory.EdgeTransport
public import HigherToposTheory.Chapter4.RelativeColimitEdgeTransport
import HigherAlgebra.Fibrations.ProductFibers
import HigherAlgebra.Quasicategory.MapsOverBaseChange
import HigherAlgebra.Quasicategory.RelativelyFinal
import HigherToposTheory.Chapter2.CartesianFiberSequences
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations

/-!
# Target evaluation for families of coCartesian arrows

Over one parameter, source evaluation is a trivial Kan fibration. A section selects a family
of coCartesian arrows whose targets give transport between the endpoint fibers. If transport
exhibits a product projection, the same is true of target evaluation on that parameter fiber.
The fiberwise product criterion then gives a locally coCartesian fibration.
-/

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open HigherToposTheory (IsCocartesianFibration IsLocallyCocartesianFibration baseChangeMap
  baseChangeMap_fst exists_section_of_trivialKanFibrations isPullback_baseChangeMap
  trivialKanFibrations trivialKanFibrations_eq_rlp_monomorphisms)
open HigherToposTheory.PresentableFibrations (strictFiber)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory.cocartesianArrows

variable {X B S : SSet.{u}} {q : X ⟶ B} {H : S ⊗ (Δ[1] : SSet.{u}) ⟶ B}
  {s : S _⦋0⦌} {x y : B _⦋0⦌} {e : Edge x y}

private theorem endpoints
    (he : lift (SSet.const s) (𝟙 (Δ[1] : SSet.{u})) ≫ H = SSet.yonedaEquiv.symm e.edge) :
    (ι₀ ≫ H).app (op ⦋0⦌) s = x ∧ (ι₁ ≫ H).app (op ⦋0⦌) s = y := by
  constructor
  · have h := congrArg (stdSimplex.δ 1 ≫ ·) he
    rw [← Category.assoc, δ_one_comp_lift_const_id, Category.assoc, SSet.const_comp,
      e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero] at h
    simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv h
  · have h := congrArg (stdSimplex.δ 0 ≫ ·) he
    rw [← Category.assoc, δ_zero_comp_lift_const_id, Category.assoc, SSet.const_comp,
      e.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero] at h
    simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv h

/-- Source evaluation on the fiber over a parameter, with values in the original fiber of q. -/
private theorem fiberSource (hq : IsCocartesianFibration q) (hx : (ι₀ ≫ H).app (op ⦋0⦌) s = x) :
    ∃ a : strictFiber (base q H) s ⟶ strictFiber q x,
      trivialKanFibrations a ∧ a ≫ pullback.fst _ _ = pullback.fst _ _ ≫ ι₀ ≫ arrow q H := by
  obtain ⟨i, hi⟩ := exists_fiber_iso_of_isPullback (.of_hasPullback q (ι₀ ≫ H)) hx
  refine ⟨baseChangeMap (source_snd q H) (SSet.const s) ≫ i.hom, ?_, ?_⟩
  · have hs := trivialKanFibrations_source (H := H) hq
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at hs ⊢
    exact MorphismProperty.comp_mem _ _ _
      (MorphismProperty.of_isPullback (isPullback_baseChangeMap (source_snd q H) _) hs)
      (MorphismProperty.of_isIso _ _)
  · rw [Category.assoc, hi, ← Category.assoc, baseChangeMap_fst, Category.assoc, source_fst]

/-- After taking a section of source evaluation, target evaluation is a transport along e. -/
private theorem sectionTransport
    (he : lift (SSet.const s) (𝟙 (Δ[1] : SSet.{u})) ≫ H = SSet.yonedaEquiv.symm e.edge)
    (σ : strictFiber q x ⟶ strictFiber (base q H) s)
    (hσ : σ ≫ pullback.fst _ _ ≫ ι₀ ≫ arrow q H = pullback.fst _ _)
    (U : strictFiber q x ⟶ strictFiber q y)
    (hU : U ≫ pullback.fst _ _ = σ ≫ pullback.fst _ _ ≫ ι₁ ≫ arrow q H) :
    IsEdgeTransport q e U ((σ ≫ pullback.fst _ _) ▷ _ ≫ arrow q H) := by
  refine ⟨?_, ?_, ?_, fun c ↦ ?_⟩
  · rw [ι₀_comp_assoc, Category.assoc, hσ]
  · rw [ι₁_comp_assoc, Category.assoc, hU]
  · have hk : (σ ≫ pullback.fst _ _) ≫ base q H = SSet.const s := by
      rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const]
    have hw : (SSet.const s : strictFiber q x ⟶ S) ▷ (Δ[1] : SSet.{u}) =
        snd _ _ ≫ lift (SSet.const s) (𝟙 _) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    rw [Category.assoc, arrow_comp, ← comp_whiskerRight_assoc, hk, hw, Category.assoc, he]
  · rw [lift_whiskerRight_assoc, SSet.const_comp]
    exact isCocartesianEdge_arrow _ _ _

private theorem fiberProduct (hq : IsCocartesianFibration q)
    (he : lift (SSet.const s) (𝟙 (Δ[1] : SSet.{u})) ≫ H = SSet.yonedaEquiv.symm e.edge)
    {D : SSet.{u}} (π : strictFiber q x ⟶ D)
    (h : ∀ {U HU}, IsEdgeTransport q e U HU → categoricalEquivalences (lift π U)) :
    ∃ f : strictFiber (base q H) s ⟶ D,
      categoricalEquivalences (lift f (baseChangeMap (target_snd q H) (SSet.const s))) := by
  obtain ⟨hx, hy⟩ := endpoints he
  obtain ⟨a, ha, ha'⟩ := fiberSource hq hx
  obtain ⟨σ, hσ⟩ := exists_section_of_trivialKanFibrations ha
  rw [trivialKanFibrations_eq_rlp_monomorphisms,
    ← categoricalFibrations_inf_categoricalEquivalences] at ha
  have hσ' : categoricalEquivalences σ :=
    categoricalEquivalences.of_postcomp σ a ha.2 (by
      rw [hσ]
      exact categoricalEquivalences.id_mem _)
  obtain ⟨i, hi⟩ := exists_fiber_iso_of_isPullback (.of_hasPullback q (ι₁ ≫ H)) hy
  let U := σ ≫ baseChangeMap (target_snd q H) (SSet.const s) ≫ i.hom
  have hU : IsEdgeTransport q e U ((σ ≫ pullback.fst _ _) ▷ _ ≫ arrow q H) := by
    refine sectionTransport he σ ?_ U ?_
    · rw [← ha', ← Category.assoc, hσ, Category.id_comp]
    · dsimp only [U]
      rw [Category.assoc, Category.assoc, hi, ← Category.assoc (baseChangeMap _ _),
        baseChangeMap_fst, Category.assoc _ (target _ _), target_fst]
  -- Compare the product maps via the source section and the target fiber isomorphism.
  refine ⟨a ≫ π, categoricalEquivalences.of_precomp σ _ hσ' ?_⟩
  refine categoricalEquivalences.of_postcomp _ (D ◁ i.hom)
    ((categoricalEquivalences.of_isIso i.hom).whiskerLeft D) ?_
  rw [comp_lift, ← Category.assoc, hσ, Category.id_comp, lift_whiskerLeft, Category.assoc]
  exact h hU

/-- Suppose the transport of q along each edge of H exhibits its source fiber as a product
of a quasicategory with its target fiber. Then target evaluation on the coCartesian arrows
over H is a locally coCartesian fibration. -/
public theorem isLocallyCocartesianFibration_target_of_transport
    {X B S : SSet.{u}} [X.Quasicategory] [B.Quasicategory] [S.Quasicategory]
    {q : X ⟶ B} {H : S ⊗ (Δ[1] : SSet.{u}) ⟶ B} (hq : IsCocartesianFibration q)
    (h : ∀ s : S _⦋0⦌, ∃ (x y : B _⦋0⦌) (e : Edge x y),
      lift (SSet.const s) (𝟙 (Δ[1] : SSet.{u})) ≫ H = SSet.yonedaEquiv.symm e.edge ∧
      ∃ (D : SSet.{u}) (_ : D.Quasicategory) (π : strictFiber q x ⟶ D),
        ∀ {U HU}, IsEdgeTransport q e U HU → categoricalEquivalences (lift π U)) :
    IsLocallyCocartesianFibration (target q H) := by
  have hf (s : S _⦋0⦌) : ∃ (D : SSet.{u}) (_ : D.Quasicategory)
      (f : strictFiber (base q H) s ⟶ D),
      categoricalEquivalences (lift f (baseChangeMap (target_snd q H) (SSet.const s))) := by
    obtain ⟨x, y, e, he, D, hD, π, hπ⟩ := h s
    exact ⟨D, hD, fiberProduct hq he π hπ⟩
  choose D hD f hf using hf
  exact isLocallyCocartesianFibration_of_fiberwise_prod (target_snd q H)
    (isCocartesianFibration_base hq) (categoricalFibrations_target hq)
    (isCocartesianEdge_comp_target hq) hf

end HigherAlgebra.Quasicategory.cocartesianArrows
