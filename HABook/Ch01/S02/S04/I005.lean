module

public import HASpec.Ch01.S02.S04.I005
import HigherAlgebra.FilteredObjects.ConnectiveColimit
import HigherAlgebra.FilteredObjects.GeometricRealization
import HigherAlgebra.FilteredObjects.RealizationExistence
import HigherAlgebra.GappedObjects.AssociatedSpectralSequence
import HigherAlgebra.Homology.FirstQuadrantSpectralObject
import HigherAlgebra.Limits.ConstantSequences
import HigherAlgebra.Limits.SequentialColimits
import HigherAlgebra.Stable.ConnectiveKanExtensions
import HigherAlgebra.Stable.FilteredObjectConvergence

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherToposTheory
open CategoryTheory.Abelian HigherAlgebra HigherAlgebra.FilteredObjects HigherAlgebra.GappedObjects
open HigherAlgebra.Homology HigherAlgebra.Limits HigherAlgebra.Nerve HigherAlgebra.Pointed
open HigherAlgebra.Quasicategories HigherAlgebra.Stable
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe v w

namespace HABook

/-- Higher Algebra, Proposition 1.2.4.5. The filtered object of `X` has connective layers, because
the layer `m` is the `m`-fold suspension of a cofiber of connective objects. So the spectral object
of its homotopy objects satisfies the vanishing conditions of a first quadrant spectral sequence,
and the statements on the pages are true for all such spectral objects. The colimit of the filtered
object is the geometric realization of `X`. If the t-structure is left complete, then it exists
because every simplicial object with connective terms has a geometric realization. -/
theorem connectiveSpectralSequenceConverges :
    HASpec.connectiveSpectralSequenceConverges.{v, w} := by
  intro C _ P Q (hC : IsStable C) (h : IsTStructure P Q) s hs h₁ h₂ h₃ h₄ h₅ h₆ h₇ hD T below above
    heart Pi₀ _ ι A _ _ π₀ e ⟨τle, τge, hle, hge, hπ⟩ he c π connecting Boundary source target
    transition E Differential next next' Canonical Associated X F D Y hX
    (hF : IsAssociated X F) hD hY stage tail
  replace hs : IsSuspensionSection s :=
    isSuspensionSection_iff.2 ⟨hs.1, fun x ↦ ⟨(hs.2 x).1, (hs.2 x).2.1, (hs.2 x).2.2⟩⟩
  replace hπ : IsDoubleTruncation P Q π₀ := h.isDoubleTruncation_of_shift_zero hC hle hge hπ
  obtain ⟨_, _, _, _, -, H, hG⟩ := hπ.exists_isHomological hC h he hs ι
  let f : ULift.{max w v} ℤ →o WithBot (ULift.{max w v} ℤ) :=
    ⟨WithBot.some, fun _ _ h ↦ WithBot.coe_le_coe.2 h⟩
  let n : ℤ →o ULift.{max w v} ℤ := ⟨ULift.up, fun _ _ h ↦ h⟩
  let G := heartFunctor π₀ e
  replace hY : IsExtension D Y := hY
  have hf : IsGapped (OrderedPairs.map f ≫ Y) := hY.1.map f
  obtain ⟨d, hd⟩ := hf.exists_isBoundary hs
  obtain ⟨d', hd'⟩ := hY.1.exists_isBoundary hs
  let a := hY.1.indexIso hs H hd' G f hd n
  let Z := (hY.1.spectralObject hs H d' hd').homology G
  replace hD : IsExtensionByZero (smallNerveMap row ≫ F) D := ⟨hD.1, fun h ↦ hD.2 _ h⟩
  have hP : HasConnectiveLayers P D :=
    hasConnectiveLayers_of_simplicialObject hC h hX hF.1 hF.2 hD
  have hZ : Z.IsConnectiveFiltration intToWithBot (fun _ ↦ bot_le) :=
    hP.isConnectiveFiltration hC h hY hπ hs H hd'
  have hS {S u} (hS : Associated (nerveMap _ ≫ Y) S u) :
      Z.IsAssociated intToWithBot S fun r h p q ↦ u r h p q ≪≫ a.imagePageIso r h p q :=
    ((hf.isAssociated_iff hs H hd G (hf.exists_homotopy_int_iff hs hd) n
      (S := S) (u := u)).2 hS).of_indexIso a
  have ht (n : ℤ) := isEventuallyConstantFrom_ofSequence _ fun k : ℕ ↦
    hZ.isIso_column_map (n := n) (m := n + 1 + k) (m' := n + 1 + (k + 1 : ℕ)) (by omega) (by omega)
  refine ⟨fun S u hS' ↦ ⟨fun p q hpq ↦ ?_, fun r h p q hpq ↦ ?_⟩, fun m n hmn σ hσ hσ' ↦ ?_, fun n ↦
    ⟨hZ.epi_column_map le_rfl (Int.le_add_one le_rfl),
      fun k hk ↦ hZ.isIso_column_map hk (Int.le_add_one le_rfl),
      (ht n).hasColimit, fun An hA k ↦ (ht n).isIso_ι_of_isColimit' hA k (homOfLE k.zero_le)⟩,
    fun n An hA ↦ ?_, fun S u hS' p q r₀ hp hq h₀ hpr hqr ↦ ?_, fun hc ↦ ?_⟩
  · exact hZ.isZero_page (u := fun r h p q ↦ u r h p q ≪≫ a.imagePageIso r h p q) le_rfl hpq
  · exact hZ.isZero_page (u := fun r h p q ↦ u r h p q ≪≫ a.imagePageIso r h p q) h hpq
  · exact hP.shift_cofiber_sequence hC h hD m n hmn σ hσ hσ'
  · exact ⟨hZ.imageSubobject_eq_bot _ (by omega) (by omega),
      fun p p' h h' hp ↦ SpectralObject.imageSubobject_column_le (X := Z) (s := intToWithBot)
        (hb := fun _ ↦ bot_le) (n := n) (N := n + 1 + (0 : ℕ)) _ hp (h'.trans (by omega)),
      hZ.imageSubobject_eq_top _ ((ht n).isIso_ι_of_isColimit hA) le_rfl (by omega)⟩
  · intro hr hk Page Canon
    have hd (r : ℤ) (h : 1 ≤ r) (hr : r₀ ≤ r) (i : ℤ × ℤ) :
        (S.page r h).d (p, q) i = 0 ∧ (S.page r h).d i (p, q) = 0 :=
      ⟨hZ.d_eq_zero_of_lt (u := fun r h p q ↦ u r h p q ≪≫ a.imagePageIso r h p q) h
          (hpr.trans_le hr) i,
        hZ.d_eq_zero_of_add_one_lt (u := fun r h p q ↦ u r h p q ≪≫ a.imagePageIso r h p q) h
          (hqr.trans_le hr) i⟩
    have hd' (k : ℕ) := hd (r₀ + k) (hr k) (Int.le_add_of_nonneg_right (Int.natCast_nonneg k))
    refine ⟨hd, ?_, fun ε hε ↦ ?_⟩
    · choose ε hε hu using fun k ↦ S.existsUnique_isNextPageMap (hk k) fun i ↦ (hd' k i).1
      exact ⟨ε, hε, fun ε' h ↦ funext fun k ↦ hu k _ (h k)⟩
    have hi (k : ℕ) : IsIso (ε k) := SpectralSequence.IsNextPageMap.isIso (S := S) (hε k)
      (fun i ↦ (hd' k i).1) fun i ↦ (hd' k i).2
    have ht' := isEventuallyConstantFrom_ofSequence ε hi
    refine ⟨hi, ht'.hasColimit, fun Elim hE ↦
      ⟨fun k ↦ ht'.isIso_ι_of_isColimit' hE k (homOfLE k.zero_le), fun An hA ↦ ?_⟩⟩
    intro Fil le
    have key := hZ.existsUnique_cokernel_iso (hS hS') hq h₀ hpr hqr hε (fun k ↦ Elim.ι.app k)
      (fun k ↦ (congrArg (· ≫ _) (Functor.ofSequence_map_homOfLE_succ ε k)).symm.trans
        (Elim.w (homOfLE k.le_succ))) (ht'.isIso_ι_of_isColimit hE)
      (N := p + q + 1 + (0 : ℕ)) (by omega) _ ((ht (p + q)).isIso_ι_of_isColimit hA) le
    refine (existsUnique_congr fun Φ ↦ forall_congr' fun k ↦ ?_).1 key
    have h₁ : factorThruImage (Z.transition intToWithBot (r₀ + k) (hr k) p q) ≫
        (a.imagePageIso (r₀ + k) (hr k) p q).inv =
          factorThruImage (transition (OrderedPairs.map f ≫ Y) (r₀ + k) (hr k) p q) :=
      ((Iso.eq_comp_inv _).2 ((a.factorThruImage_imagePageIso_hom _ _ _ _).trans
        (Category.id_comp _))).symm
    have h₂ {B : A} (x : (S.page (r₀ + k) (hr k)).X (p, q) ⟶ B) :
        factorThruImage (Z.transition intToWithBot (r₀ + k) (hr k) p q) ≫
          (u (r₀ + k) (hr k) p q ≪≫ a.imagePageIso (r₀ + k) (hr k) p q).inv ≫ x =
            factorThruImage (transition (OrderedPairs.map f ≫ Y) (r₀ + k) (hr k) p q) ≫
              (u (r₀ + k) (hr k) p q).inv ≫ x :=
      (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _ ≫ x) h₁))
    exact iff_of_eq (congrArg (_ = _ ≫ ·) (h₂ _))
  · have hV₀ : ∃ V, IsRealization V X := by
      obtain hc | hc := hc
      · obtain ⟨c, hc, hc'⟩ := hc _ countable_smallNerve_nat (smallNerveMap row ≫ F)
        obtain ⟨d, hd', hd⟩ := exists_isPointwiseLeftKan_withTop hc'
        exact hF.exists_isRealization_iff.2 ⟨d, hd'.trans hc, hd⟩
      · exact exists_isRealization_of_isLeftComplete hC h hc hX
    obtain rfl := hY.2
    refine ⟨hV₀, fun V hV ↦ ?_⟩
    have hV' : P (mk (V.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (op WithInitial.star))))) := by
      refine IsTruncationPair.left_of_isPointwiseLeftKan hC (h.isTruncationPair_left hC) hV.2
        (fun ⟨⟨a⟩⟩ ha ↦ ?_) _
      cases a with
      | star => exact absurd (show (0 : ℤ) ≤ -1 from ha) (by omega)
      | of m => exact (hV.1 ▸ hX m.len :)
    refine ⟨hV', hF.exists_isCompatible_of_augmented hV.1, fun d hd leg
      (hl : ∀ k : ℕ, Represents (nerveEdge (AsSmall.up.map
        (homOfLE (le_top : (k : WithTop ℕ) ≤ ⊤))) ≫ d) (leg k)) n An hA ↦ ?_⟩
    obtain ⟨hd₁, hd₂⟩ := (IsCompatible.isRealization_iff hd hF).1 hV
    replace hD : IsExtensionByZero (smallNerveMap natToTop ≫ d)
      (pairsFromBot _ ≫ Y) := hd₁ ▸ hD
    exact existsUnique_heartFunctor_iso.{v, w} hD hl hC h hπ hs H hd₂ hP hV' (fun k ↦
      heartFunctor_map_comp_to_cone_point.{v, w} hD hl
        (show n + 1 + (k : ℤ) ≤ n + 1 + (k + 1 : ℕ) by omega)) hA

end HABook
