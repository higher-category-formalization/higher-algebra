module

public import HigherAlgebra.Operad.RelativeEnvelope.Basic
public import HigherToposTheory.Chapter2.CocartesianEdges
import all HigherAlgebra.Operad.RelativeEnvelope.ActiveArrows
import HigherAlgebra.Operad.CocartesianFibrationCriterion
import all HigherAlgebra.Operad.InertLimit
import HigherAlgebra.Operad.InertEdge
import all HigherAlgebra.Operad.MonoidalEnvelope
import HigherAlgebra.Quasicategory.DiscreteRelativeLimit
import HigherAlgebra.Quasicategory.RelativeLimit
import HigherToposTheory.Chapter1.FunctorSimplicialSets
import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
import HigherToposTheory.Chapter2.InnerFibrationsJoyal

/-!
# Mapping spaces of the relative monoidal envelope

A fan of inert projections in the envelope gives a partition of the
ordinary elements of its source. The two projections of the fan are
relative limit cones. Pullback and composition give the mapping space
condition for the envelope.
-/

open CategoryTheory HigherAlgebra.Quasicategory Limits MonoidalClosed Opposite SSet
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration evalAtVertex nerveEdge)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open HigherAlgebra.FinitePointed (ρ IsInert)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad.RelativeEnvelope
noncomputable section

open MonoidalEnvelope (ActiveArrow activeSource activeTarget exists_iso_activeArrowsSubcomplex
  exists_inertFactorPartitionEquiv)

variable {C O : SSet.{u}} {r : O ⟶ FinitePointed.nerve.{u}}
  {s : C ⟶ FinitePointed.nerve.{u}} {p : C ⟶ O}

-- The underlying active arrow of finite pointed sets, functorially in the envelope object.
private theorem underlyingArrows (hp : IsOperadFibration s r p) :
    ∃ t : obj r p ⟶ nerve ActiveArrow.{u},
      t ≫ nerveMap activeSource = source r p ≫ s ∧
      t ≫ nerveMap activeTarget = proj r p ≫ r := by
  obtain ⟨a, ha⟩ := exists_baseChange r
  obtain ⟨e, h₀, h₁⟩ := exists_iso_activeArrowsSubcomplex.{u}
  refine ⟨arrows r p ≫ a ≫ e.inv, ?_, ?_⟩
  · rw [← h₀, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc a,
      ← ha.w, Category.assoc, HigherToposTheory.ihom_map_comp_evalAtVertex, ← hp.1.1,
      ← Category.assoc (source r p)]
    have h : source r p ≫ p = arrows r p ≫ (activeArrows r).ι ≫
        evalAtVertex (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) O := pullback.condition
    rw [h, Category.assoc, Category.assoc]
  · rw [← h₁, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc a,
      ← ha.w, Category.assoc, HigherToposTheory.ihom_map_comp_evalAtVertex, proj,
      Category.assoc, Category.assoc]

-- Identify the target of an active arrow over the endpoint of a projection.
private theorem squareToOne {M N K R : FinitePointed.{u}} (β : M ⟶ N)
    (γ : M ⟶ K) (b : K ⟶ R) (δ : N ⟶ R) (hb : b.toFun ⁻¹' {none} = {none})
    (h : γ ≫ b = β ≫ δ) (i : ULift.{u} (Fin N.arity))
    (hδ : ComposableArrows.mk₁ δ = ComposableArrows.mk₁ (ρ N i)) :
    ∃ b' : K ⟶ FinitePointed.obj 1, b'.toFun ⁻¹' {none} = {none} ∧ γ ≫ b' = β ≫ ρ N i := by
  have eq : R = FinitePointed.obj 1 :=
    congrArg (fun x : ComposableArrows FinitePointed.{u} 1 ↦ x.right) hδ
  subst R
  exact ⟨b, hb, (mk₁_injective hδ) ▸ h⟩

-- Read the commuting squares in the ordinary category of active arrows.
private theorem partition {W : SSet.{u}} {t : W ⟶ nerve ActiveArrow.{u}}
    {σ τ : W ⟶ FinitePointed.nerve.{u}}
    (hσ : t ≫ nerveMap activeSource = σ) (hτ : t ≫ nerveMap activeTarget = τ)
    {x : W _⦋0⦌} {N : FinitePointed.{u}} (hx : τ.app (op ⦋0⦌) x = ComposableArrows.mk₀ N)
    {y : ULift.{u} (Fin N.arity) → W _⦋0⦌} (e : ∀ i, Edge x (y i))
    (hr : ∀ i, EdgeOver τ (e i) (ρ N i))
    (inert : ∀ i, ∀ {M K : FinitePointed.{u}} {γ : M ⟶ K}, EdgeOver σ (e i) γ → IsInert γ) :
    ∃ (M : FinitePointed.{u}) (K : ULift.{u} (Fin N.arity) → FinitePointed.{u})
      (γ : ∀ i, M ⟶ K i) (α : (Σ i, ULift.{u} (Fin (K i).arity)) ≃ ULift.{u} (Fin M.arity)),
      σ.app (op ⦋0⦌) x = ComposableArrows.mk₀ M ∧ (∀ i, EdgeOver σ (e i) (γ i)) ∧
        ∀ v, (γ v.1).toFun (some (α v)) = some v.2 := by
  obtain ⟨X, hX⟩ := nerveEquiv.symm.surjective (t.app (op ⦋0⦌) x)
  have hX' : t.app (op ⦋0⦌) x = ComposableArrows.mk₀ X := hX.symm
  have hM : σ.app (op ⦋0⦌) x = ComposableArrows.mk₀ X.obj.left := by
    rw [← hσ]
    change (nerveMap activeSource).app _ (t.app _ x) = _
    rw [hX']
    exact ComposableArrows.ext₀ rfl
  have hN : τ.app (op ⦋0⦌) x = ComposableArrows.mk₀ X.obj.right := by
    rw [← hτ]
    change (nerveMap activeTarget).app _ (t.app _ x) = _
    rw [hX']
    exact ComposableArrows.ext₀ rfl
  obtain rfl : X.obj.right = N := congrArg
    (fun G : ComposableArrows FinitePointed.{u} 0 ↦ G.left) (hN.symm.trans hx)
  choose Y hY using fun i ↦ nerveEquiv.symm.surjective (t.app (op ⦋0⦌) (y i))
  choose φ hφ using fun i ↦ exists_edgeOver (p := t) (e i) hX' (hY i).symm
  have left (i) : EdgeOver σ (e i) (φ i).hom.left := by
    rw [← hσ]
    change (nerveMap activeSource).app _ (t.app _ (e i).edge) = _
    rw [show t.app _ (e i).edge = _ from hφ i]
    exact nerveMap_app_mk₁ activeSource (φ i)
  have right (i) : EdgeOver τ (e i) (φ i).hom.right := by
    rw [← hτ]
    change (nerveMap activeTarget).app _ (t.app _ (e i).edge) = _
    rw [show t.app _ (e i).edge = _ from hφ i]
    exact nerveMap_app_mk₁ activeTarget (φ i)
  choose b hb h using fun i ↦ squareToOne X.obj.hom (φ i).hom.left (Y i).obj.hom
    (φ i).hom.right (Y i).property (Arrow.w (φ i).hom) i ((right i).symm.trans (hr i))
  obtain ⟨α, hα⟩ := exists_inertFactorPartitionEquiv X.obj.hom X.property
    (fun i ↦ (Y i).obj.left) (fun i ↦ (φ i).hom.left) b (fun i ↦ inert i (left i)) hb h
  exact ⟨_, _, _, α, hM, left, hα⟩

/-- The relative envelope satisfies the Segal condition for mapping spaces.
The coCartesian projection and inert edge test are those of HA 2.2.4.15. -/
public theorem hasSegalMappingSpaces [C.Quasicategory] [O.Quasicategory]
    [(obj r p).Quasicategory] (hr : IsInfinityOperad r) (hs : IsInfinityOperad s)
    (hp : IsOperadFibration s r p) (hq : IsCocartesianFibration (proj r p))
    (test : ∀ e, IsCocartesianEdge (proj r p) e → IsInertEdge s (e ≫ source r p)) :
    HasSegalMappingSpaces (proj r p ≫ r) := by
  intro M N f z x hz hx y e he
  let v (i : Fin 2) := evalAtVertex (stdSimplex.obj₀Equiv.symm i) O
  let leg (i) := SSet.yonedaEquiv.symm (e i).edge
  have lifts (i) := hr.1.isCocartesianLift_map hq (FinitePointed.isInert_ρ N i) (he i)
  have inert (i) : IsInertEdge s (leg i ≫ source r p) := test _ (lifts i).2
  obtain ⟨t, hσ, hτ⟩ := underlyingArrows hp
  obtain ⟨R, K, γ, α, hR, hγ, hα⟩ :=
    partition hσ hτ hx e (fun i ↦ (he i).1) (fun i _ _ g h ↦
      isInert_of_isInertEdge (inert i)
        ((Category.assoc _ _ _).trans ((symm_edge_comp_eq_nerveEdge_iff (e i) g).mpr h)))
  obtain ⟨c, hc, hl⟩ := (existsUnique_discreteCone x leg fun i ↦
    (e i).δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _)).exists
  refine (isRelativeLimitDiagram_iff_isMappingSpaceProduct hc hl (fun i ↦ (he i).1) hx).mp ?_
    z M f hz
  have hw : source r p ≫ p = arrows r p ≫ (activeArrows r).ι ≫ v 0 := pullback.condition
  have hg (i) : (leg i ≫ source r p) ≫ s = nerveEdge (γ i) :=
    (Category.assoc _ _ _).trans ((symm_edge_comp_eq_nerveEdge_iff (e i) (γ i)).mpr (hγ i))
  -- The same partition works for the two projections of the pullback.
  have first : IsRelativeLimitDiagram p (c ≫ source r p) := by
    refine hp.isRelativeLimitDiagram_of_isInertEdge (g := γ) hs.1 hs.2.1 hr.1 hr.2.1 α hα
      (x := (source r p).app _ x) hR ?_ (fun i ↦ ?_) (fun i ↦ ?_)
    · rw [← Category.assoc, hc, SSet.const_comp]
    · rw [← Category.assoc, hl]
      exact inert i
    · rw [← Category.assoc, hl]
      exact hg i
  let target := (activeArrows r).ι ≫ v 1 ≫ r
  have second : IsRelativeLimitDiagram target (c ≫ arrows r p) := by
    have sw : source r p ≫ s = arrows r p ≫ (activeArrows r).ι ≫ v 0 ≫ r := by
      rw [← hp.1.1, ← Category.assoc, hw, Category.assoc, Category.assoc]
    rw [sw] at hR
    refine isRelativeLimitDiagram_activeArrows (N := N) (γ := γ) hr α hα
      (x := (arrows r p).app _ x) (by rw [← Category.assoc, hc, SSet.const_comp]) hR hx ?_
    intro i
    have hleft : (discreteConeLeg i ≫ (c ≫ arrows r p) ≫ (activeArrows r).ι) ≫ v 0 =
        (leg i ≫ source r p) ≫ p := by
      rw [Category.assoc (leg i), hw, Category.assoc, Category.assoc, Category.assoc,
        ← Category.assoc (discreteConeLeg i), hl]
    have hright : (discreteConeLeg i ≫ (c ≫ arrows r p) ≫ (activeArrows r).ι) ≫ v 1 =
        leg i ≫ proj r p := by
      rw [Category.assoc, Category.assoc, Category.assoc, ← Category.assoc (discreteConeLeg i), hl]
    dsimp only
    rw [hleft, hright]
    refine ⟨hp.1.2 _ (inert i), ?_, ?_, ?_⟩
    · rw [Category.assoc, hp.1.1]
      exact hg i
    · rw [show leg i = SSet.yonedaEquiv.symm (e i).edge from rfl, SSet.yonedaEquiv_symm_comp]
      exact (lifts i).1.2
    · rw [Category.assoc]
      exact (symm_edge_comp_eq_nerveEdge_iff (e i) _).mpr (he i).1
  have : InnerFibration p :=
    HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration hp.2
  have : InnerFibration (arrows r p) := (innerFibration_iff _).2
    (innerFibrations.of_isPullback (IsPullback.of_hasPullback p _) (mem_innerFibrations p))
  have : ((ihom (Δ[1] : SSet.{u})).obj O).Quasicategory :=
    HigherToposTheory.functorSimplicialSet_quasicategory _ _
  have : (activeArrows r : SSet.{u}).Quasicategory :=
    HigherToposTheory.fullSubcategory_quasicategory _
  have : InnerFibration target :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory target).2 inferInstance
  rw [show proj r p ≫ r = arrows r p ≫ target by simp [proj, target, v]]
  exact (isRelativeLimitDiagram_iff_comp (arrows r p) target second).mp
    (isRelativeLimitDiagram_of_isPullback (IsPullback.of_hasPullback p _) first)

end
end HigherAlgebra.Operad.RelativeEnvelope
