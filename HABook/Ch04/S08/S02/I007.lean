module

public import HASpec.Ch04.S08.S02.I007
import HigherAlgebra.Operad.SymmetricCompatibleLocalization
import all HigherAlgebra.Operad.SymmetricMonoidalSubcategory
import HigherAlgebra.Operad.TensorFunctorAssociativity
import HigherAlgebra.Operad.FiberProducts
import HigherAlgebra.Quasicategory.EdgeTransportHomotopy
import HigherToposTheory.Chapter5.AccessibleProducts
import HigherToposTheory.Chapter6.ColimitCompletion.EssentialImage
import HigherToposTheory.Chapter7.ProductLeftExactInverse
-- Use the regular-action localization proof and its transport comparisons.
import all HABook.Ch04.S08.S02.I004
import HigherAlgebra.Operad.MonoidalLocalization
import HigherAlgebra.Operad.Examples
import HigherToposTheory.Chapter7.SheafStalks
import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms

open CategoryTheory HigherAlgebra HigherAlgebra.Operad Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift fst snd comp_lift_assoc)
open HigherAlgebra.Quasicategory
open HigherAlgebra.FinitePointed (allToOne ρ)
open HigherToposTheory (AreHomotopic IsCocartesianFibration IsEquivalenceEdge
  isEquivalenceEdge_iff_of_areHomotopic)
open HigherToposTheory.PresentableFibrations (strictFiber)
open HigherToposTheory.UniversalToposSheafMorphisms (IsEquivalenceEdge.comp_functor)
open scoped Simplicial

universe u

namespace HABook

/-- HA 4.8.2.7, p. 718. Apply right tensoring by z to the inverted edge,
then use associativity on the same diagram of shape Δ[1]. -/
private theorem tensor_inverts_right {C : SSet.{u}} [C.Quasicategory]
    (E : C _⦋0⦌) (T : C ⊗ C ⟶ C)
    (assoc : ∀ (f : (Δ[1] : SSet.{u}) ⟶ C) (z : C _⦋0⦌),
      AreHomotopic (lift (lift (SSet.const E) f ≫ T) (SSet.const z) ≫ T)
        (lift (SSet.const E) (lift f (SSet.const z) ≫ T) ≫ T)) :
    let L := lift (SSet.const E) (𝟙 C) ≫ T
    ∀ (f : (Δ[1] : SSet.{u}) ⟶ C) (z : C _⦋0⦌), IsEquivalenceEdge (f ≫ L) →
      IsEquivalenceEdge ((lift f (SSet.const z) ≫ T) ≫ L) := by
  intro L f z hf
  have h := IsEquivalenceEdge.comp_functor hf (lift (𝟙 C) (SSet.const z) ≫ T)
  rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, Category.comp_id, SSet.comp_const,
    show f ≫ L = lift (SSet.const E) f ≫ T by
      rw [show L = lift (SSet.const E) (𝟙 C) ≫ T from rfl, ← Category.assoc, CartesianMonoidalCategory.comp_lift,
        SSet.comp_const, Category.comp_id]] at h
  change IsEquivalenceEdge (_ ≫ lift (SSet.const E) (𝟙 C) ≫ T)
  rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, SSet.comp_const, Category.comp_id]
  exact (isEquivalenceEdge_iff_of_areHomotopic (assoc f z)).1 h


private noncomputable abbrev one : FinitePointed.nerve.{u} _⦋0⦌ :=
  ComposableArrows.mk₀ (FinitePointed.obj 1)

private def binaryTensor {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
    (T : strictFiber p one ⊗ strictFiber p one ⟶ strictFiber p one) : Prop :=
  IsTensorFunctor p (T' := fun _ : ULift.{u} (Fin 2) ↦ one)
    (fun i ↦ nerve.edgeMk (ρ (FinitePointed.obj 2) i))
    (nerve.edgeMk (allToOne (FinitePointed.obj 2)))
    (lift (Pi.π (fun _ ↦ strictFiber p one) ⟨0⟩) (Pi.π (fun _ ↦ strictFiber p one) ⟨1⟩) ≫ T)

/-- Insert the surviving input in slot one. Slot zero factors through the nullary
fiber, so its transport is constant at the given unit. The fold is the identity. -/
private theorem tensor_left_unit {X : SSet.{u}} [X.Quasicategory]
    {p : X ⟶ FinitePointed.nerve.{u}} (hp : IsCocartesianFibration p)
    (hop : IsInfinityOperad p) {unit : (strictFiber p one) _⦋0⦌}
    {T : strictFiber p one ⊗ strictFiber p one ⟶ strictFiber p one}
    (hT : binaryTensor p T)
    {x : (nerveFiber p (FinitePointed.obj 0)) _⦋0⦌}
    (d : Edge ((pullback.fst p _).app _ x) ((pullback.fst p _).app _ unit))
    (hd : p.app (op ⦋1⦌) d.edge = ComposableArrows.mk₁ (allToOne (FinitePointed.obj 0)))
    (hcd : HigherToposTheory.IsCocartesianEdge p (SSet.yonedaEquiv.symm d.edge)) :
    AreHomotopic (𝟙 _) (lift (SSet.const unit) (𝟙 _) ≫ T) := by
  have := ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).mp hp).1
  have := quasicategory_strictFiber (p := p) one
  have := quasicategory_strictFiber (p := p) (nerveEquiv.symm (FinitePointed.obj 1))
  let insert : FinitePointed.obj.{u} 1 ⟶ FinitePointed.obj 2 :=
    ⟨Option.map fun _ ↦ ⟨1⟩, rfl⟩
  let discard : FinitePointed.obj.{u} 1 ⟶ FinitePointed.obj 0 := ⟨fun _ ↦ none, rfl⟩
  have h₀ : insert ≫ ρ _ ⟨0⟩ = discard ≫ allToOne _ := hom_ext fun _ ↦ rfl
  have h₁ : insert ≫ ρ _ ⟨1⟩ = 𝟙 _ := by
    refine hom_ext fun ⟨i⟩ ↦ ?_
    change Fin 1 at i
    fin_cases i
    rfl
  have hμ : insert ≫ allToOne _ = 𝟙 _ := by
    refine hom_ext fun ⟨i⟩ ↦ ?_
    change Fin 1 at i
    fin_cases i
    rfl
  obtain ⟨I, _, hi⟩ := exists_isEdgeTransport hp (nerve.edgeMk insert)
  obtain ⟨D, _, hD⟩ := exists_isEdgeTransport hp (nerve.edgeMk discard)
  obtain ⟨U, _, hU⟩ := exists_isEdgeTransport hp (nerve.edgeMk (allToOne (FinitePointed.obj 0)))
  obtain ⟨F, B, hF, ⟨_, hB⟩, h⟩ := hT
  obtain ⟨_, hi₀⟩ := hi.exists_comp ((nerve.nonempty_compStruct_iff _ _ _).2 h₀).some
    (hF ⟨0⟩).choose_spec
  obtain ⟨_, hi₁⟩ := hi.exists_comp ((nerve.nonempty_compStruct_iff _ _ _).2 h₁).some
    (hF ⟨1⟩).choose_spec
  obtain ⟨_, hiμ⟩ := hi.exists_comp ((nerve.nonempty_compStruct_iff _ _ _).2 hμ).some hB
  obtain ⟨_, hDU⟩ := hD.exists_comp ((nerve.nonempty_compStruct_iff _ _ _).2 rfl).some hU
  rw [nerve.edgeMk_id] at hi₁ hiμ
  let P := nerveFiber p (FinitePointed.obj 0)
  let Z : ULift.{u} (Fin (FinitePointed.obj.{u} 0).arity) → (P ⟶ nerveFiber p (FinitePointed.obj 1)) :=
    fun i ↦ i.down.elim0
  have : (∏ᶜ fun _ : ULift.{u} (Fin (FinitePointed.obj.{u} 0).arity) ↦
      nerveFiber p (FinitePointed.obj 1)).Quasicategory :=
    HigherToposTheory.quasicategory_pi_of_factors fun _ ↦ inferInstance
  have hz := HasSegalMappingSpaces.isFullyFaithful_lift hop.2.1 (F := Z) (fun i ↦ i.down.elim0)
  have eq : D ≫ Pi.lift Z = SSet.const x ≫ Pi.lift Z := Pi.hom_ext _ _ fun i ↦ i.down.elim0
  have hc : AreHomotopic D (SSet.const x) :=
    HigherToposTheory.ColimitCompletion.areHomotopic_of_comp_isFullyFaithful hz
      (eq ▸ AreHomotopic.refl _)
  have hu := hc.comp_right U
  erw [SSet.const_comp] at hu
  have a := (hi₀.areHomotopic hp hDU).trans (hu.trans (transportUnitImage hU d hd hcd _))
  have b := hi₁.areHomotopic hp (identity_isEdgeTransport _)
  erw [comp_lift_assoc, Limits.Pi.lift_comp_π, Limits.Pi.lift_comp_π] at h
  have t := h.comp_left I
  erw [comp_lift_assoc] at t
  exact (hiμ.areHomotopic hp (identity_isEdgeTransport _)).symm.trans
    (t.symm.trans ((a.lift b).comp_right T))

/-- Higher Algebra 4.8.2.7. Localization by the given idempotent object
is compatible with all tensor products and has a symmetric monoidal reflector. -/
public theorem idempotentLocalizationSymmetricMonoidal :
    HASpec.idempotentLocalizationSymmetricMonoidal.{u} := by
  intro X _ p ⟨hp, hq⟩ C unit E e T hu ht eMap h₁ h₂ L images LC
  have hq' : IsInfinityOperad (p ≫ 𝟙 _) := hq
  have hp' : IsInfinityOperad p := by
    rw [Category.comp_id] at hq'
    exact hq'
  have := ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have qf := HigherAlgebra.Quasicategory.quasicategory_strictFiber (p := p)
  have hT : binaryTensor p T := by
    obtain ⟨F₀, F₁, H, h₀, h₁', hH, h⟩ := ht
    let F : ULift.{u} (Fin 2) → _ := fun i ↦ ![F₀, F₁] i.down
    refine isTensorFunctor_iff.2 ⟨F, H, ?_, hH, ?_⟩
    · rintro ⟨i⟩
      fin_cases i
      · exact h₀
      · exact h₁'
    · have eq : Pi.lift F ≫
          lift (Pi.π (fun _ : ULift.{u} (Fin 2) ↦ C) ⟨0⟩)
            (Pi.π (fun _ : ULift.{u} (Fin 2) ↦ C) ⟨1⟩) ≫ T =
          lift F₀ F₁ ≫ T := by
        rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, Limits.Pi.lift_comp_π,
          Limits.Pi.lift_comp_π]
        rfl
      exact (congrArg (fun a ↦ AreHomotopic a H) eq).mpr h
  obtain ⟨x, d, hd, hcd⟩ := hu
  have hunit := tensor_left_unit hp hp' (unit := unit) hT (x := x) d hd hcd
  have ha := IsTensorFunctor.areHomotopic_assoc hp hp' (G := T) hT
  have triple {K : SSet.{u}} (a b c : K ⟶ C) :
      AreHomotopic (lift (lift a b ≫ T) c ≫ T) (lift a (lift b c ≫ T) ≫ T) := by
    let k : ULift.{u} (Fin 3) → (K ⟶ strictFiber p one) := fun i ↦ ![a, b, c] i.down
    have h := ha.comp_left (Pi.lift k)
    simp only [comp_lift_assoc] at h
    erw [Limits.Pi.lift_comp_π, Limits.Pi.lift_comp_π, Limits.Pi.lift_comp_π] at h
    exact h
  -- Apply the regular-action argument of 4.8.2.4 to this very tensor.
  have hreg : AreHomotopic (tensorThenAct T T) (actTwice T) := by
    have h := triple (K := (C ⊗ C) ⊗ C) (fst _ _ ≫ fst _ _) (fst _ _ ≫ snd _ _) (snd _ _)
    rw [CartesianMonoidalCategory.lift_comp_fst_snd] at h
    exact h
  obtain ⟨η, _, hη⟩ := localizationUnit_of_actionCoherence T T e hunit hreg h₁ h₂
  have hloc : HigherToposTheory.IsLocalizationEndofunctor L := by
    apply ((HigherToposTheory.localizationUnitCriterion L).out 1 3).2
    exact ⟨η, hη⟩
  classical
  let K : ∀ t, strictFiber p t ⟶ strictFiber p t :=
    fun t ↦ if h : t = one then (show strictFiber p t ⟶ strictFiber p t from h.symm ▸ L) else 𝟙 _
  have hK : K one = L := dite_eq_left rfl
  have hc : IsCompatibleFamily (𝟙 _) p K := by
    apply (isCompatibleFamily_id_iff hp hp' (G := T) hT).2
    rw [hK]
    exact tensor_inverts_right E T fun f z ↦ triple (SSet.const E) f (SSet.const z)
  refine ⟨hloc, ?_, ?_⟩
  · intro N G hG g hg
    have h := hc.isEquivalenceEdge_comp isInfinityOperad_id hp hq' (isDirectSum_edgeMk_ρ N)
      (f := nerve.edgeMk (allToOne N)) rfl (G := G) (isTensorFunctor_iff.2 hG) g
    change (∀ i, IsEquivalenceEdge (g i ≫ K one)) →
      IsEquivalenceEdge ((Pi.lift g ≫ G) ≫ K one) at h
    rw [hK, Category.assoc] at h
    exact h hg
  have hlocK : ∀ t : FinitePointed.nerve.{u} _⦋0⦌, t = one →
      HigherToposTheory.IsLocalizationEndofunctor (K t) := by
    intro t ht
    subst t
    rwa [hK]
  have him : images = fun x ↦ ∃ (t : FinitePointed.nerve.{u} _⦋0⦌)
      (c : (strictFiber p t) _⦋0⦌), t = one ∧
        (K t ≫ pullback.fst p (SSet.const t)).app (op ⦋0⦌) c = x := by
    funext x
    apply propext
    constructor
    · rintro ⟨c, hc'⟩
      exact ⟨one, c, rfl, by rw [hK]; exact hc'⟩
    · rintro ⟨t, c, ht, hc'⟩
      subst t
      rw [hK] at hc'
      exact ⟨c, hc'⟩
  have hLC : LC = HigherToposTheory.fullSubcategory X
      (directSums (p ≫ 𝟙 _) (IsLocalObject (𝟙 _) K)) := by
    unfold LC
    rw [him]
    exact congrArg (HigherToposTheory.fullSubcategory X)
      (directSums_values (r := 𝟙 _) (L := K) hp)
  clear_value LC
  subst LC
  obtain ⟨F, α, hF, hαp, hα⟩ := hc.exists_reflection isInfinityOperad_id hp hq' hlocK
  have := HigherToposTheory.fullSubcategory_quasicategory
    (directSums (p ≫ 𝟙 _) (IsLocalObject (𝟙 _) K))
  have hF' := (HigherToposTheory.isQuasicategoryLeftAdjoint_iff_exists_unitTransformation F _).2
    ⟨α, hα⟩
  refine ⟨⟨this, hc.isCocartesianFibration isInfinityOperad_id hp hq' hlocK,
    hc.isInfinityOperad isInfinityOperad_id hp hq' hlocK⟩,
    hc.isOperadMap_ι isInfinityOperad_id hp hq' hlocK, F, α, hF, hαp, hα, hF,
    hc.isOperadMap_reflector isInfinityOperad_id hp hq' hlocK hF' hF, fun _ ↦
    hc.isCocartesianEdge_comp isInfinityOperad_id hp hq' hlocK hF' hF⟩

end HABook
