module

public import HASpec.Ch01.S02.S02.I014
import HigherAlgebra.GappedObjects.AssociatedSpectralSequence
import HigherAlgebra.Limits.ColimitPreservation
import HigherAlgebra.Stable.FilteredObjectConvergence
import HigherAlgebra.Stable.HeartColimits
import HigherAlgebra.Stable.TruncationColimits
import HigherToposTheory.Chapter5.SiftedPresheafGeneration

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherToposTheory
open CategoryTheory.Abelian HigherAlgebra HigherAlgebra.GappedObjects HigherAlgebra.Homology
open HigherAlgebra.Limits HigherAlgebra.Pointed HigherAlgebra.Stable
open scoped Simplicial

universe v w

namespace HABook

/-- Higher Algebra, Proposition 1.2.2.14. The spectral sequence of `X` is also associated to the
spectral object of the extension `Y` over the integers with a new least element. There the objects
at `(⊥, m)` are the homotopy objects of `X m`. Their colimit is the homotopy object of the colimit
of `X`, because the homotopy object functors preserve sequential colimits. So the general result on
the limit page applies. -/
theorem filteredSpectralSequenceConverges :
    HASpec.filteredSpectralSequenceConverges.{v, w} := by
  intro C _ P Q (hC : IsStable C) (h : IsTStructure P Q) (hK : HasColimitsOfShape sequenceShape C)
    hQ X ⟨N, hN⟩
  replace hQ : StableUnderColimitsOfShape Q sequenceShape := stableUnderColimitsOfShape_iff.2 hQ
  refine ⟨hasColimitsOfShape_sequenceShape_iff_int.1 hK X, ?_⟩
  intro κ hX hκ s hs h₁ h₂ h₃ h₄ h₅ h₆ h₇ hD T below above heart Pi₀ _ ι A _ _ π₀ e
    ⟨τle, τge, hle, hge, hπ⟩ he c π connecting Boundary source target transition E Differential
    next next' Canonical Associated colim Y (hY : IsExtension X Y) leg hl S u hS F
  replace hs : IsSuspensionSection s :=
    isSuspensionSection_iff.2 ⟨hs.1, fun x ↦ ⟨(hs.2 x).1, (hs.2 x).2.1, (hs.2 x).2.2⟩⟩
  replace hπ : IsDoubleTruncation P Q π₀ := h.isDoubleTruncation_of_shift_zero hC hle hge hπ
  obtain ⟨_, _, _, _, -, H, hG⟩ := hπ.exists_isHomological hC h he hs ι
  let f : ULift.{max w v} ℤ →o WithBot (ULift.{max w v} ℤ) :=
    ⟨WithBot.some, fun _ _ h ↦ WithBot.coe_le_coe.2 h⟩
  let n : ℤ →o ULift.{max w v} ℤ := ⟨ULift.up, fun _ _ h ↦ h⟩
  let G := heartFunctor π₀ e
  have hf : IsGapped (OrderedPairs.map f ≫ Y) := hY.1.map f
  obtain ⟨d, hd⟩ := hf.exists_isBoundary hs
  obtain ⟨d', hd'⟩ := hY.1.exists_isBoundary hs
  replace hS := (hf.isAssociated_iff hs H hd G (hf.exists_homotopy_int_iff hs hd) n
    (S := S) (u := u)).2 hS
  let a := hY.1.indexIso hs H hd' G f hd n
  let Z := (hY.1.spectralObject hs H d' hd').homology G
  have hS' : Z.IsAssociated intToWithBot S fun r h p q ↦ u r h p q ≪≫ a.imagePageIso r h p q :=
    hS.of_indexIso a
  have hz := hY.isZero_column (π₀ := π₀) (e := e) hs H hd' hN
  have hc (n : ℤ) := hY.exists_isColimit_column hs H hd' hC h hK hQ hπ he n hX hκ hl
  refine ⟨fun p q ↦ ⟨p - N, fun r hr hrN ↦ SpectralObject.page_d_eq_zero hz
    (u := fun r h p q ↦ u r h p q ≪≫ a.imagePageIso r h p q) hr (sub_le_comm.1 hrN)⟩, fun n ↦ ?_,
    fun p q r₀ h₀ hd₀ ↦ ?_⟩
  · obtain ⟨w, ⟨hc⟩⟩ := hc n
    refine ⟨monotone_imageSubobject (Cocone.mk _ { app m := _, naturality := w }),
      ⟨N, fun m hm ↦ ?_⟩, nonempty_isColimit_imageSubobject hc⟩
    have h₀ : (π n).map (leg m) = 0 := (hz (-n) m hm).eq_zero_of_src _
    change imageSubobject ((π n).map (leg m)) = ⊥
    rw [h₀, imageSubobject_zero]
  · intro hr hk Page Canon
    obtain ⟨w, ⟨hc⟩⟩ := hc (p + q)
    obtain ⟨j, h₁, h₂⟩ := (SSet.categoricalEquivalences_iff_exists_inverse e).1 he
    have hj : SSet.categoricalEquivalences j :=
      (SSet.categoricalEquivalences_iff_exists_inverse j).2 ⟨e, h₂, h₁⟩
    have := (hasColimitsOfShape_sequenceShape_nerve_iff A).1
      (.of_categoricalEquivalences hj (h.hasColimitsOfShape_heart hC hK))
    have := h.hasExactColimitsOfShape_nat hC hK hQ hj
    have hd (k : ℕ) := hd₀ (r₀ + k) (hr k) (Int.le_add_of_nonneg_right (Int.natCast_nonneg k))
    refine ⟨?_, fun ε hε ↦ ⟨fun k ↦ SpectralSequence.IsNextPageMap.epi (S := S) (hε k),
      inferInstance, fun Elim hE le ↦ ?_⟩⟩
    · choose ε hε hu using fun k ↦ S.existsUnique_isNextPageMap (hk k) (hd k)
      exact ⟨ε, hε, fun ε' h ↦ funext fun k ↦ hu k _ (h k)⟩
    · have key := SpectralObject.existsUnique_iso_cokernel_imageSubobject hz hS' hc h₀ hd₀ hε hE le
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
      exact iff_of_eq (congrArg (_ ≫ · = _) (h₂ _))

end HABook
