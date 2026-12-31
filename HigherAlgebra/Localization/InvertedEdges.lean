module

public import HigherAlgebra.Localization.Quasisaturated
public import HigherToposTheory.Chapter5.ArrowsInvertedByObjects
import HigherAlgebra.Limits.PushoutLocality
import HigherToposTheory.Chapter5.LocalObjectsAndEquivalences
import HigherToposTheory.Chapter6.LocalizationAccessibilityCriterion
import HigherToposTheory.Chapter6.LocalizationIntersection
import HigherToposTheory.Chapter6.RepresentedConeLocality
import LeanFormalizations.Quasicategories.ArrowHomotopyFull

/-!
# Edges inverted by a localization functor

Let `P` be a property of the objects of a quasicategory with pushouts. The edges that are inverted
by the maps to all objects with the property `P` form a quasisaturated collection.

Let `L : C ⟶ C` be a localization functor. The edges that `L` sends to equivalences are the edges
inverted by the maps to the essential image of `L`, so they form a quasisaturated collection. We
also show that an object `x` is in the essential image of `L` exactly when the localization map
`x ⟶ L x` is an equivalence.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open SSet (Edge mapHomotopyCategory)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Localization

variable {C : SSet.{u}}

/-- The two out of three property of a quasisaturated collection, for two composable edges and
their composite in the homotopy category. -/
theorem IsQuasisaturated.mem_of_comp_eq [C.Quasicategory] {S : Set ((Δ[1] : SSet.{u}) ⟶ C)}
    (hS : IsQuasisaturated S) {x y z : C _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (e : homMk f ≫ homMk g = homMk h) :
    (SSet.yonedaEquiv.symm f.edge ∈ S → SSet.yonedaEquiv.symm g.edge ∈ S →
      SSet.yonedaEquiv.symm h.edge ∈ S) ∧
    (SSet.yonedaEquiv.symm f.edge ∈ S → SSet.yonedaEquiv.symm h.edge ∈ S →
      SSet.yonedaEquiv.symm g.edge ∈ S) ∧
    (SSet.yonedaEquiv.symm g.edge ∈ S → SSet.yonedaEquiv.symm h.edge ∈ S →
      SSet.yonedaEquiv.symm f.edge ∈ S) := by
  obtain ⟨c⟩ :=
    LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq e
  have h := hS.twoOfThree (SSet.yonedaEquiv.symm c.simplex)
  rwa [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.stdSimplex.δ_comp_yonedaEquiv_symm,
    SSet.stdSimplex.δ_comp_yonedaEquiv_symm, c.d₀, c.d₁, c.d₂] at h

variable [C.Quasicategory]

open HigherToposTheory.LocalEquivalences in
/-- In a quasicategory with pushouts, the edges inverted by the maps to all objects with the
property `P` form a quasisaturated collection. -/
theorem isQuasisaturated_arrowsInvertedBy (hC : AdmitsPushouts C)
    (P : ObjectProperty C.HomotopyCategory) : IsQuasisaturated (arrowsInvertedBy P) where
  mem_of_isEquivalenceEdge f hf z _ := representedEdge_of_equivalence z hf
  twoOfThree := by
    have h : arrowsInvertedBy P = {f | IsSEquivalence (arrowsInvertedBy P) f} := by
      ext f
      simp only [Set.mem_ofPred_eq, isSEquivalence_iff_nativePrecomposition, arrowsInvertedBy,
        isIso_nativePrecomposition_iff_representedEdge]
      exact ⟨fun hf z hz ↦ hz f hf, fun hf z hz ↦ hf z fun g hg ↦ hg z hz⟩
    rw [h]
    exact isSEquivalence_twoOfThree _
  right_mem_of_isPushoutSquare σ hσ h z hz :=
    (isIso_nativePrecomposition_iff_representedEdge z _).1 (hσ.isIso_nativePrecomposition hC z
      ((isIso_nativePrecomposition_iff_representedEdge z _).2 (h z hz)))

/-- The edges that a functor `L` sends to equivalences. -/
@[expose] def invertedEdges (L : C ⟶ C) : Set ((Δ[1] : SSet.{u}) ⟶ C) :=
  {f | IsEquivalenceEdge (f ≫ L)}

variable {L : C ⟶ C}

/-- The edges that a localization functor `L` sends to equivalences are the edges inverted by the
maps to the essential image of `L`. -/
theorem invertedEdges_eq_arrowsInvertedBy (hL : IsLocalizationEndofunctor L) :
    invertedEdges L = arrowsInvertedBy (essentialImageProperty L) := by
  have hP : localObjectProperty (invertedArrows L) = essentialImageProperty L := by
    ext z
    induction z using SSet.HomotopyCategory.rec with
    | mk z => exact (isSLocalObject_iff_isLocal _ z).trans (hL.isLocal_invertedArrows_iff z)
  rw [← hP, ← sEquivalences_eq_arrowsInvertedBy]
  refine Set.ext fun f ↦ Iff.trans ?_
    ((isSEquivalence_iff_isLocalEquivalence _ f).trans
      (hL.isLocalEquivalence_invertedArrows_iff f)).symm
  exact isIso_homMk_iff_nonempty_invStruct _

/-- In a quasicategory with pushouts, the edges that a localization functor sends to equivalences
form a quasisaturated collection. -/
theorem isQuasisaturated_invertedEdges (hC : AdmitsPushouts C) (hL : IsLocalizationEndofunctor L) :
    IsQuasisaturated (invertedEdges L) :=
  invertedEdges_eq_arrowsInvertedBy hL ▸ isQuasisaturated_arrowsInvertedBy hC _

variable {η : LocalizationUnit L}

/-- Three ways to say that `x` is a local object: `L x` is equivalent to `x`, `x` is in the
essential image of `L`, or the localization map `x ⟶ L x` is an equivalence. -/
theorem tfae_essentialImageProperty (hη : η.HasInvertibleWhiskerings) (x : C _⦋0⦌) :
    List.TFAE [Nonempty ((mapHomotopyCategory L).obj (mk x) ≅ mk x),
      essentialImageProperty L (mk x), IsIso (homMk (η.app x))] := by
  tfae_have 1 → 2 := fun h ↦ ⟨_, h⟩
  tfae_have 2 → 3 := fun h ↦ (η.isLocalizationMorphism_app hη x).isIso_homMk_of_mem h
  tfae_have 3 → 1 := fun _ ↦ ⟨(asIso (homMk (η.app x))).symm⟩
  tfae_finish

end HigherAlgebra.Localization
