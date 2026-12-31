module

public import HigherToposTheory.Chapter5.YonedaColimitGeneration
public import HigherToposTheory.Chapter5.KappaCompactLeftFibrations
public import HigherToposTheory.Chapter6.SlicePresentability
import HigherToposTheory.Chapter6.CompactObjectsEssentiallySmall

open CategoryTheory Opposite SSet HigherToposTheory
open scoped Simplicial

universe u v

namespace HigherAlgebra.Presentable

/-- If a set of compact objects generates an accessible quasicategory under small colimits,
then a small family of objects from that set also generates under small colimits. -/
public theorem exists_small_generating_family_of_compact (C : SSet.{v}) [C.Quasicategory]
    (hC : IsAccessibleQuasicategory.{u} C) (S : Set (C _⦋0⦌))
    (hc : ∀ x ∈ S, IsCompactObject.{v, u} x)
    (hg : GeneratesUnderSmallColimits.{u} S) :
    ∃ (I : Type u) (s : I → C _⦋0⦌), (∀ i, s i ∈ S) ∧
      GeneratesUnderSmallColimits.{u} (Set.range s) := by
  obtain ⟨hLoc, κ, hκ⟩ := hC
  have hCompact := isEssentiallySmallQuasicategory_kappaCompactObjects_of_le hLoc hκ
    (show Cardinal.aleph0.{u} ≤ κ from hκ.1.isRegular.aleph0_le)
  -- Restrict before choosing representatives so that each choice belongs to S.
  let P : ObjectProperty C.HomotopyCategory := fun x ↦ HomotopyCategory.objEquiv x ∈ S
  have hS : IsEssentiallySmallQuasicategory.{u} (fullSubcategory C P).toSSet := by
    refine IsEssentiallySmallQuasicategory.fullSubcategory_mono
      (Q := fun x ↦ IsKappaCompactObject.{v, u, u} Cardinal.aleph0.{u}
        (HomotopyCategory.objEquiv x)) ?_ hCompact
    intro x hx
    exact (isCompactObject_iff_isKappaCompactObject _).1 (hc _ hx)
  let : (fullSubcategory C P).toSSet.Quasicategory := fullSubcategory_quasicategory P
  obtain ⟨D, hDs, hDq, f, hf⟩ := hS
  have hEss := ((SimplicialMap.isGeometricEquivalence_iff f).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hf)).2
  have : Small.{u} (D _⦋0⦌) := hDs (op ⦋0⦌)
  let e := equivShrink.{u} (D _⦋0⦌)
  let ι := (fullSubcategory C P).ι
  let s : Shrink.{u} (D _⦋0⦌) → C _⦋0⦌ :=
    fun i ↦ ι.app (op ⦋0⦌) (f.app (op ⦋0⦌) (e.symm i))
  refine ⟨Shrink.{u} (D _⦋0⦌), s, ?_, ?_⟩
  · intro i
    exact (mem_fullSubcategory_obj_zero P _).1 (f.app (op ⦋0⦌) (e.symm i)).property
  · intro Q hQ hStable
    refine hg Q ?_ hStable
    intro x hx
    let y : (fullSubcategory C P).toSSet _⦋0⦌ :=
      ⟨x, (mem_fullSubcategory_obj_zero P x).2 hx⟩
    obtain ⟨z, ⟨i⟩⟩ := hEss.mem_essImage (HomotopyCategory.mk y)
    obtain ⟨d, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective z
    -- A subcategory stable under small colimits contains every vertex isomorphic
    -- to one of its objects, by the singleton colimit.
    have j : HomotopyCategory.mk (ι.app (op ⦋0⦌) (f.app (op ⦋0⦌) d)) ≅
        HomotopyCategory.mk x :=
      (mapHomotopyCategory ι).mapIso i
    have hi : HomotopyCategory.mk (s (e d)) ≅ HomotopyCategory.mk x := by
      simpa only [s, Equiv.symm_apply_apply] using j
    exact hStable.mem_of_iso hi (hQ (s (e d)) ⟨e d, rfl⟩)

end HigherAlgebra.Presentable
