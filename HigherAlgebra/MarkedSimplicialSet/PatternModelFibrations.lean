module

public import HigherAlgebra.MarkedSimplicialSet.PatternFibrations
import HigherAlgebra.MarkedSimplicialSet.PatternLifting
import HigherAlgebra.ModelCategory.FibrantExtensions

/-!
# Fibrations in model structures for categorical patterns

Let `MS`, `T` and `p` be a categorical pattern on a quasicategory `S`, where `MS` contains the
equivalences and `T` contains the 2-simplices whose first edge is an equivalence. Consider a model
structure on the marked simplicial sets over `S` in which the cofibrations are the monomorphisms and
the fibrant objects are the local objects for the pattern-anodyne maps. We describe the fibrations
with fibrant target.

## Main results

* `patternAnodyne_le_trivialCofibrations`: the pattern-anodyne maps are trivial cofibrations.
* `fibration_tfae_isCategoricalFibration_overTarget`: a map `F : X ⟶ Y` to a fibrant object is a
  fibration if and only if `X` is fibrant and `F` is a categorical fibration, and if and only if `X`
  is local for the induced pattern on `Y`.

## Proof

The projection `B ⊗ coherentIso ⟶ B` is a trivial fibration, where `coherentIso` is the walking
isomorphism. So homotopic maps agree in the localization. Two maps from the target of a
pattern-anodyne map to a fibrant object are homotopic if they agree on the source. By
`weakEquivalence_of_forall_isFibrant` the pattern-anodyne maps are weak equivalences. So a fibration
has the right lifting property for them.

Conversely, let `X` and `Y` be fibrant, `F` a categorical fibration and `i` a trivial cofibration.
The pushout tensor of `i` with the two endpoints of `coherentIso` is a trivial cofibration. So two
maps to `Y` that agree on the source of `i` are homotopic relative to `i`, and `i` lifts against `F`
by `hasLiftingProperty_of_homotopicRel`.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open HomotopicalAlgebra (ModelCategory Cofibration Fibration WeakEquivalence IsFibrant
  weakEquivalences trivialCofibrations)
open HigherAlgebra.Quasicategory HigherAlgebra.SimplicialCategory
open HigherToposTheory (IsEquivalenceEdge MarkedSSet MarkedSSetOver simplicialLeftCone
  weakEquivalence_iff_localization_isIso)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open scoped Simplicial

universe u w

namespace HigherAlgebra.MarkedOver

noncomputable section

variable {S : SSet.{u}} {MS : Set ((Δ[1] : SSet.{u}) ⟶ S)} {T : Set ((Δ[2] : SSet.{u}) ⟶ S)}

/-- The projection `X ⊗ coherentIso ⟶ X` has the right lifting property for the cofibrations. -/
theorem cofibrations_rlp_tensorFst (X : MarkedOver MS) :
    (cofibrations MS).rlp (tensorFst X coherentIso) := by
  intro A B i hi
  have : Mono i.hom.left.hom := hi
  refine ⟨fun {a b} sq ↦ ?_⟩
  have := coherentIso.rlp_terminal_from i.hom.left.hom ‹_›
  have sq' : CommSq (a.hom.left.hom ≫ snd X.obj.left.obj coherentIso) i.hom.left.hom
    (terminal.from coherentIso) (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  refine ⟨⟨⟨ObjectProperty.homMk (Over.homMk (lift b.hom.left
    ((MarkedSSet.sharpHomEquiv _ _).symm sq'.lift)) ?_), ?_, ?_⟩⟩⟩
  · exact (lift_fst_assoc _ _ _).trans (Over.w b.hom)
  · apply hom_ext
    change i.hom.left.hom ≫ lift b.hom.left.hom sq'.lift = a.hom.left.hom
    rw [comp_lift, sq'.fac_left]
    refine CartesianMonoidalCategory.hom_ext _ _ ((lift_fst _ _).trans ?_) (lift_snd _ _)
    exact (congrArg (fun k ↦ k.hom.left.hom) sq.w).symm
  · exact hom_ext (lift_fst _ _)

section Model

variable [ModelCategory (MarkedOver MS)]
  (hc : ∀ ⦃X Y : MarkedOver MS⦄ (i : X ⟶ Y), Cofibration i ↔ cofibrations MS i)

include hc

/-- The projection `X ⊗ coherentIso ⟶ X` is a weak equivalence. -/
theorem weakEquivalence_tensorFst (X : MarkedOver MS) :
    WeakEquivalence (tensorFst X coherentIso) := by
  have h : HomotopicalAlgebra.trivialFibrations _ (tensorFst X coherentIso) := by
    rw [← HomotopicalAlgebra.cofibrations_rlp]
    exact fun _ _ i hi ↦ cofibrations_rlp_tensorFst X i
      ((hc i).1 ((HomotopicalAlgebra.cofibration_iff i).2 hi))
  exact ((HomotopicalAlgebra.mem_trivialFibrations_iff _).1 h).2

/-- Homotopic maps agree in the localization at the weak equivalences. -/
theorem HomotopicRel.localization_map_eq {A B Y : MarkedOver MS} {i : A ⟶ B} {u v : B ⟶ Y}
    (h : HomotopicRel i u v) :
    (weakEquivalences (MarkedOver MS)).Q.map u = (weakEquivalences (MarkedOver MS)).Q.map v := by
  let L := (weakEquivalences (MarkedOver MS)).Q
  obtain ⟨h, rfl, rfl, -⟩ := h
  have : IsIso (L.map (tensorFst B coherentIso)) :=
    (weakEquivalence_iff_localization_isIso _).1 (weakEquivalence_tensorFst hc B)
  rw [Functor.map_comp, Functor.map_comp]
  congr 1
  rw [← cancel_mono (L.map (tensorFst B coherentIso)), ← L.map_comp, ← L.map_comp, tensorAt_fst,
    tensorAt_fst]

/-- The pushout tensor of a trivial cofibration with the endpoints of the walking isomorphism is a
trivial cofibration. -/
theorem trivialCofibrations_pushoutTensor (hMS : ∀ s : S _⦋0⦌, SSet.const s ∈ MS)
    {A B : MarkedOver MS} (i : A ⟶ B) (hi : trivialCofibrations _ i) :
    trivialCofibrations _ (pushoutTensor (tensorCotensor hMS) i coherentIsoEndpoints) := by
  obtain ⟨hi₁, hi₂⟩ := (HomotopicalAlgebra.mem_trivialCofibrations_iff i).1 hi
  let P := Functor.PushoutObjObj.ofHasPushout (tensor MS) i coherentIsoEndpoints
  change trivialCofibrations _ P.ι
  have h₁ : trivialCofibrations _ (((tensor MS).map i).app ((Δ[0] : SSet.{u}) ⨿ Δ[0])) := by
    rw [← HomotopicalAlgebra.fibrations_llp]
    intro _ _ p hp
    have : HasLiftingProperty i p := by
      rw [← HomotopicalAlgebra.fibrations_llp] at hi
      exact hi p hp
    exact hasLiftingProperty_tensor_coprod i p
  have h₂ : trivialCofibrations _ P.inr :=
    MorphismProperty.of_isPushout P.isPushout.flip h₁
  have := ((HomotopicalAlgebra.mem_trivialCofibrations_iff _).1 h₂).2
  have h₃ : WeakEquivalence (((tensor MS).map i).app coherentIso) := by
    have := weakEquivalence_tensorFst hc A
    have := weakEquivalence_tensorFst hc B
    have h : WeakEquivalence (((tensor MS).map i).app coherentIso ≫ tensorFst B _) := by
      rw [tensor_map_app_comp_tensorFst]
      infer_instance
    exact HomotopicalAlgebra.weakEquivalence_of_postcomp _ (tensorFst B _)
  refine (HomotopicalAlgebra.mem_trivialCofibrations_iff _).2
    ⟨(hc _).2 (cofibrations_pushoutObjObj hMS ((hc i).1 hi₁) P), ?_⟩
  rw [← P.inr_ι] at h₃
  exact HomotopicalAlgebra.weakEquivalence_of_precomp P.inr _

variable [S.Quasicategory] {A : Type w} {K : A → SSet.{u}}
  {p : ∀ α, simplicialLeftCone (K α) ⟶ S} (hp : IsCategoricalPattern S MS T K p)
  (hM : ∀ e, IsEquivalenceEdge e → e ∈ MS)
  (hT : ∀ σ, IsEquivalenceEdge (stdSimplex.δ (2 : Fin 3) ≫ σ) → σ ∈ T)
  (hf : ∀ X : MarkedOver MS, IsFibrant X ↔ IsLocal (patternAnodyne MS T p) X)

include hp hM hT hf

/-- The pattern-anodyne maps are trivial cofibrations. -/
theorem patternAnodyne_le_trivialCofibrations :
    patternAnodyne MS T p ≤ trivialCofibrations (MarkedOver MS) := fun A B i hi ↦ by
  refine (HomotopicalAlgebra.mem_trivialCofibrations_iff _).2
    ⟨(hc i).2 (patternAnodyne_le_cofibrations hp.const_mem _ hi),
      weakEquivalence_of_forall_isFibrant i (fun Z hZ a ↦ ?_) fun Z hZ u v huv ↦ ?_⟩
  · have := (hf Z).1 hZ i hi
    have sq : CommSq a i (terminal.from Z) (terminal.from B) := ⟨terminal.hom_ext _ _⟩
    exact ⟨sq.lift, sq.fac_left⟩
  · exact (homotopicRel_of_patternAnodyne hp hM hT ((hf Z).1 hZ) i hi u v
      huv).localization_map_eq hc

/-- A map to a fibrant object is a fibration if and only if it has the right lifting property for
the pattern-anodyne maps. -/
theorem fibration_iff_patternAnodyne_rlp {X Y : MarkedOver MS} [hY : IsFibrant Y] (F : X ⟶ Y) :
    Fibration F ↔ (patternAnodyne MS T p).rlp F := by
  have hY := (hf Y).1 hY
  rw [HomotopicalAlgebra.fibration_iff, ← HomotopicalAlgebra.trivialCofibrations_rlp]
  refine ⟨fun h _ _ i hi ↦ h i (patternAnodyne_le_trivialCofibrations hc hp hM hT hf i hi),
    fun h A B i hi ↦ ?_⟩
  obtain ⟨hX, hF⟩ := (patternAnodyne_rlp_iff hp hM hT hY F).1 h
  obtain ⟨hi₁, hi₂⟩ := (HomotopicalAlgebra.mem_trivialCofibrations_iff i).1 hi
  have lift {Z : MarkedOver MS} (hZ : IsLocal (patternAnodyne MS T p) Z) {U V : MarkedOver MS}
      (j : U ⟶ V) (hj : trivialCofibrations _ j) : HasLiftingProperty j (terminal.from Z) := by
    obtain ⟨_, _⟩ := (HomotopicalAlgebra.mem_trivialCofibrations_iff j).1 hj
    have := (hf Z).2 hZ
    infer_instance
  exact hasLiftingProperty_of_homotopicRel hM hp.2.1 hT
    ((isLocal_patternAnodyne_iff_hasCocartesianMarking hp X).1 hX).1
    ((isLocal_patternAnodyne_iff_hasCocartesianMarking hp Y).1 hY).1 F hF i ((hc i).1 hi₁)
    (lift hX i hi) fun u v huv ↦ homotopicRel_of_hasLiftingProperty hp.const_mem i
      (lift hY _ (trivialCofibrations_pushoutTensor hc hp.const_mem i hi)) u v huv

/-- Let `F : X ⟶ Y` be a map to a fibrant object. The following are equivalent: `F` is a fibration;
`X` is local for the pattern-anodyne maps and `F` is a categorical fibration; and `X`, as an object
over `Y`, is local for the pattern-anodyne maps of the induced pattern on `Y`. -/
theorem fibration_tfae_isCategoricalFibration_overTarget {X Y : MarkedOver MS} [hY : IsFibrant Y]
    [HasTerminal (MarkedOver Y.obj.left.marked)] (F : X ⟶ Y) :
    [Fibration F, IsLocal (patternAnodyne MS T p) X ∧ IsCategoricalFibration F.hom.left.hom,
      IsLocal (patternAnodyne Y.obj.left.marked {σ | σ ≫ Y.obj.hom.hom ∈ T} (liftedCones p Y.obj))
        (overTarget F)].TFAE := by
  have h := fibration_iff_patternAnodyne_rlp hc hp hM hT hf F
  tfae_have 1 ↔ 2 := h.trans (patternAnodyne_rlp_iff hp hM hT ((hf Y).1 hY) F)
  tfae_have 1 ↔ 3 := h.trans (patternAnodyne_rlp_iff_overTarget F)
  tfae_finish

end Model

end

end HigherAlgebra.MarkedOver
