module

public import HASpec.Ch02.S02.S01.I006
import HABook.Ch02.S01.S02.I016
import HigherAlgebra.Localization.ProductTests
import HigherAlgebra.Operad.InfinityOperad
import HigherAlgebra.Quasicategory.EdgeTransport
import HigherAlgebra.Quasicategory.MappingSpaceOver
import HigherToposTheory.Chapter7.SheafStalks

public section

open CategoryTheory HigherAlgebra HigherAlgebra.Localization Limits Opposite SSet HigherToposTheory
open HigherToposTheory.PresentableFibrations (strictFiber)
open scoped Simplicial

universe u

namespace HABook

/-- Higher Algebra, Definition 2.2.1.6. Compatibility of localizations can be
tested on any choice of tensors, one input at a time, or on localization units. -/
theorem compatibleLocalizations : HASpec.compatibleLocalizations.{u} := by
  intro O X _ _ r p hr hp L hL
  have : InnerFibration p := ((isCocartesianFibration_iff_exists_isCocartesianEdge p).mp hp.1).1
  have fibers := HigherAlgebra.Quasicategory.quasicategory_strictFiber (p := p)
  have tensors := monoidalOperations O r hr X p hp
  refine ⟨fun T hT => isEquivalenceEdge_iff_invertedBy_essentialImage (hL T hT),
    ⟨?_, ?_⟩, ?_, ?_⟩
  · intro h N A T U g f hg hf G hG a ha
    obtain ⟨G', hG', h'⟩ := h N A T U g f hg hf
    have e := tensors.2 N A T T U g g f f (Edge.id T) hg hg hf hf
      (fun i => ⟨Edge.CompStruct.idComp (g i)⟩) ⟨Edge.CompStruct.idComp f⟩ G' G hG' hG
    exact (isEquivalenceEdge_iff_of_areHomotopic
      ((e.comp_left (Pi.lift a)).comp_right (L U))).mp (h' a ha)
  · intro h N A T U g f hg hf
    obtain ⟨G, hG⟩ := (tensors.1 N A T g hg).2 U f hf
    exact ⟨G, hG, h N A T U g f hg hf G hG⟩
  · refine forall_congr' fun N => forall_congr' fun A => forall_congr' fun T =>
      forall_congr' fun U => forall_congr' fun g => forall_congr' fun f =>
      forall_congr' fun _ => forall_congr' fun _ => exists_congr fun G =>
      and_congr_right fun _ => ?_
    have : ∀ i, (strictFiber p (A i)).Quasicategory := fun i => fibers (A i)
    simpa only [Category.assoc] using
      (invertsFamilies_iff_oneVariable (C := fun i => strictFiber p (A i))
        (fun i => L (A i)) (G ≫ L U))
  · refine forall_congr' fun N => forall_congr' fun A => forall_congr' fun T =>
      forall_congr' fun U => forall_congr' fun g => forall_congr' fun f =>
      forall_congr' fun hg => forall_congr' fun _ => exists_congr fun G =>
      and_congr_right fun _ => ?_
    have : ∀ i, (strictFiber p (A i)).Quasicategory := fun i => fibers (A i)
    have loc (i) : IsLocalizationEndofunctor (L (A i)) :=
      hL (A i) (HigherAlgebra.Quasicategory.EdgeOver.target
        (p := r) (e := g i) (f := FinitePointed.ρ N i) (hg.2 i).1)
    simpa only [Category.assoc] using
      (invertsFamilies_iff_units (C := fun i => strictFiber p (A i))
        (fun i => L (A i)) loc (G ≫ L U))

end HABook
