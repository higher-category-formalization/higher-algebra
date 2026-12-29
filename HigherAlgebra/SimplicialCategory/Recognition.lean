module

public import HigherAlgebra.SimplicialCategory.LocalEquivalences
public import HigherToposTheory.Chapter1.CombinatorialModelCategory
public import HigherToposTheory.Chapter1.ProperModelCategories
import HigherAlgebra.SimplicialCategory.LocalEquivalencesAccessible
import HigherToposTheory.Chapter1.PerfectModelRecognition
import HigherToposTheory.Chapter1.LocalEquivalenceMappingFibrations
import HigherToposTheory.Chapter4.QuillenTheoremA

/-!
# A recognition theorem for simplicial model structures

Let `C` be a locally presentable simplicial category that is tensored and cotensored over simplicial
sets. Let `cof` be the weak saturation of a small class of maps, and let `J` be a small class of
maps that satisfies the conditions `LocalizationData T cof J`. Then `C` has a left proper
combinatorial simplicial model structure whose cofibrations are the maps in `cof` and whose weak
equivalences are the local equivalences. The fibrant objects are the local objects. A map between
fibrant objects is a fibration if it lifts against the pushout-products of maps in `cof` with
anodyne extensions.

The proof uses Smith's recognition theorem in the form for an accessible class of weak
equivalences. We also show that a model structure is determined by its cofibrations and weak
equivalences.

The theorem `HigherToposTheory.exists_bousfieldLocalization` has a similar conclusion, but it starts
from a left proper combinatorial simplicial model structure on `C`. Its local equivalences are
defined with the derived mapping spaces of that structure, and its fibrant objects are the local
objects that were already fibrant. Here `C` carries no model structure in advance, and the
conditions in `LocalizationData` refer to lifting properties and enriched mapping spaces only. This
applies to simplicial sets over a base with a prescribed set of marked edges, for which the pinned
library provides no such model structure.
-/

public section

open CategoryTheory Limits Cardinal HomotopicalAlgebra MorphismProperty Opposite SSet
open MonoidalCategory HigherToposTheory Functor MonoidalClosed
open scoped Simplicial SSet.modelCategoryQuillen

universe w u

namespace HigherAlgebra.SimplicialCategory

attribute [local instance] KanModelStructure.originalKanModel

/-- Two model structures with the same cofibrations and the same weak equivalences are equal. -/
theorem modelCategory_eq_of_cofibrations_weakEquivalences {C : Type u} [Category.{w} C]
    {M M' : ModelCategory C}
    (hC : @cofibrations C _ M.categoryWithCofibrations =
      @cofibrations C _ M'.categoryWithCofibrations)
    (hW : @weakEquivalences C _ M.categoryWithWeakEquivalences =
      @weakEquivalences C _ M'.categoryWithWeakEquivalences) : M = M' := by
  have h (M : ModelCategory C) : fibrations C = (cofibrations C ⊓ weakEquivalences C).rlp :=
    (trivialCofibrations_rlp C).symm
  have hF : @fibrations C _ M.categoryWithFibrations = @fibrations C _ M'.categoryWithFibrations :=
    (h M).trans ((congrArg MorphismProperty.rlp (congrArg₂ (· ⊓ ·) hC hW)).trans (h M').symm)
  obtain ⟨⟨F⟩, ⟨D⟩, ⟨W⟩⟩ := M
  obtain ⟨⟨F'⟩, ⟨D'⟩, ⟨W'⟩⟩ := M'
  obtain rfl : W = W' := hW
  obtain rfl : F = F' := hF
  obtain rfl : D = D' := hC
  rfl

noncomputable section

variable {C : Type u} [Category.{w} C] [EnrichedOrdinaryCategory SSet.{w} C]
  {T : SimplicialTensorCotensor (C := C)} {cof J : MorphismProperty C}

variable [HasFiniteColimits C]

namespace LocalizationData

/-- The recognition theorem: the class `cof` and the local equivalences are the cofibrations and the
weak equivalences of a left proper combinatorial model structure. The fibrations are the maps with
the right lifting property for the maps in `cof` that are local equivalences, and the fibrant
objects are the local objects. The model structure is compatible with the given tensor and cotensor
`T`, so it is a simplicial model structure for the given enrichment of `C`. -/
theorem exists_modelCategory [HasTerminal C] (H : LocalizationData T cof J)
    (I : MorphismProperty C) [IsSmall.{w} I] [IsSmall.{w} J]
    (hI : cof = weakSaturation.{w} I) [IsLocallyPresentable.{w} C] :
    ∃ M : ModelCategory C, letI := M
      IsLeftProper C ∧ cofibrations C = cof ∧ weakEquivalences C = localEquivalences J ∧
        fibrations C = (cof ⊓ localEquivalences J).rlp ∧ IsCombinatorialModelCategory.{w} C ∧
        T.IsModelCompatible ∧ ∀ Z : C, IsFibrant Z ↔ IsLocal J Z := by
  have := hasLimitsOfSize_of_isLocallyPresentable.{w} (C := C)
  have : HasFiniteLimits C := hasFiniteLimits_of_hasLimitsOfSize.{w, w} C
  have := H.isWeaklySaturated_inf
  obtain ⟨M, h2, h3, h4, J', hJ', h5⟩ := exists_combinatorialModelCategory_of_accessible
    cof (localEquivalences J) I hI (H.isAccessibleSubcategory_localEquivalences I hI)
    H.rlp_le_localEquivalences
  let := M
  refine ⟨M, (isLeftProper_iff C).2 fun _ _ _ _ _ _ _ _ sq hi hj ↦ ?_, h2, h3, h4,
    ⟨inferInstance, ⟨I, inferInstance, h2.trans hI⟩, ⟨J', hJ', h5⟩⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [weakEquivalence_iff, h3] at hj ⊢
    exact H.localEquivalences_of_isPushout sq (h2 ▸ hi.mem) hj
  · intro A B K L i j hi hj
    refine ⟨?_⟩
    rw [h2]
    exact H.pushoutTensor_mem i j (h2 ▸ hi.mem) hj
  · intro A B K L i j hi hj hw
    have hc : cof i := h2 ▸ hi.mem
    change (cofibrations C ⊓ weakEquivalences C) _
    rw [h2, h3]
    rcases hw with hw | hw
    · exact H.pushoutTensor_mem_of_localEquivalences i hc (h3 ▸ hw.mem) j hj
    · exact H.pushoutTensor_mem_of_anodyne i hc j hw
  · intro Z
    rw [isFibrant_iff, fibration_iff, h4]
    constructor
    · exact fun h A B i hi ↦ h i (H.le i hi)
    · intro hZ A B i hi
      have hA' := (H.localEquivalences_iff_rlp i hi.1).1 hi.2 Z hZ
      have := hA' (initial.to (Δ[0] : SSet.{w})) (inferInstanceAs (Mono _))
      refine ⟨fun {a b} sq ↦ ?_⟩
      have sq' : CommSq (initial.to _) (initial.to (Δ[0] : SSet.{w})) (precomp i Z)
        (mappingVertexEquiv _ _ a) :=
        ⟨initialIsInitial.hom_ext _ _⟩
      refine ⟨⟨⟨(mappingVertexEquiv _ _).symm sq'.lift, (mappingVertexEquiv _ _).injective ?_,
        terminal.hom_ext _ _⟩⟩⟩
      rw [mappingVertexEquiv_pre, Equiv.apply_symm_apply, sq'.fac_right]

/-- A map between local objects that lifts against the pushout-products of maps in `cof` with
anodyne extensions is a fibration of the model structure. -/
theorem rlp_of_isLocal [HasFiniteLimits C] (H : LocalizationData T cof J) {X Y : C}
    (hX : IsLocal J X) (hY : IsLocal J Y) (p : X ⟶ Y)
    (hp : ∀ {A B : C} {K L : SSet.{w}} (i : A ⟶ B) (j : K ⟶ L), cof i → anodyneExtensions j →
      HasLiftingProperty (pushoutTensor T i j) p) : (cof ⊓ localEquivalences J).rlp p := by
  intro A B i hi
  let S := PullbackObjObj.ofHasPullback (eHomFunctor SSet.{w} C) i p
  let q : (B ⟶[SSet.{w}] X) ⟶ S.pt := S.π
  let a : S.pt ⟶ (A ⟶[SSet.{w}] X) := S.fst
  let b : S.pt ⟶ (B ⟶[SSet.{w}] Y) := S.snd
  have hq1 : q ≫ a = precomp i X := S.π_fst
  have hq2 : q ≫ b = eHomWhiskerLeft SSet.{w} B p := S.π_snd
  have hsq : IsPullback a b (eHomWhiskerLeft SSet.{w} A p) (precomp i Y) := S.isPullback
  have hiX := (H.localEquivalences_iff_rlp i hi.1).1 hi.2 X hX
  have hiY := (H.localEquivalences_iff_rlp i hi.1).1 hi.2 Y hY
  have ha : (monomorphisms SSet.{w}).rlp a :=
    (monomorphisms SSet.{w}).rlp.of_isPullback hsq.flip hiY
  have hqf : Fibration q := by
    rw [SSet.modelCategoryQuillen.fibration_iff]
    intro K L j hj
    exact (pushoutTensor_hasLift_iff_mapping T i j p).1 (hp i j hi.1 (by
      rw [anodyneExtensions_eq_llp_rlp]; exact le_llp_rlp _ _ hj))
  have hqw : simplicialGeometricWeakEquivalences q := by
    rw [SSet.rlp_monomorphisms] at ha hiX
    have h1 := simplicialGeometricWeakEquivalences_of_trivialKanFibrations ha
    have h2 := simplicialGeometricWeakEquivalences_of_trivialKanFibrations hiX
    rw [← hq1] at h2
    rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map] at *
    rw [Functor.map_comp] at h2
    exact (isIso_comp_right_iff _ _).1 h2
  have hq := (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration q).2 hqw
  refine ⟨fun {f g} sq ↦ ?_⟩
  let z : (Δ[0] : SSet.{w}) ⟶ S.pt := hsq.lift (mappingVertexEquiv _ _ f) (mappingVertexEquiv _ _ g)
    (by rw [← mappingVertexEquiv_post, ← mappingVertexEquiv_pre, sq.w])
  have := hq (initial.to (Δ[0] : SSet.{w})) (inferInstanceAs (Mono _))
  have sq' : CommSq (initial.to _) (initial.to (Δ[0] : SSet.{w})) q z :=
    ⟨initialIsInitial.hom_ext _ _⟩
  refine ⟨⟨⟨(mappingVertexEquiv _ _).symm sq'.lift, (mappingVertexEquiv _ _).injective ?_,
    (mappingVertexEquiv _ _).injective ?_⟩⟩⟩
  · rw [mappingVertexEquiv_pre, Equiv.apply_symm_apply]
    change _ ≫ precomp i X = _
    rw [← hq1, sq'.fac_right_assoc, hsq.lift_fst]
  · rw [mappingVertexEquiv_post, Equiv.apply_symm_apply, ← hq2, sq'.fac_right_assoc, hsq.lift_snd]

end LocalizationData

end

end HigherAlgebra.SimplicialCategory
