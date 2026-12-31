module

public import HigherAlgebra.Stable.TStructure
public import HigherToposTheory.Chapter5.YonedaColimitGeneration
public import HigherToposTheory.Chapter6.SlicePresentability
import HigherAlgebra.Stable.ConnectiveColimits
import HigherAlgebra.Stable.Generation.CompactExtensions
import HigherAlgebra.Stable.HeartFunctors
import HigherToposTheory.Chapter5.AccessibleCompactRestriction
import HigherToposTheory.Chapter5.SiftedPresheafGeneration
import HigherToposTheory.Chapter6.EssentialImageClosure
import HigherToposTheory.Chapter6.FiniteLimitStableSubcategories
import HigherToposTheory.Chapter6.StronglySaturatedReflections

/-!
# Presentability under shifts and colimits of connective objects

The shift equivalence restricts to an equivalence of full subcategories.
This transports presentability in either direction. The nonnegative half
of any t-structure is closed under small colimits in the ambient category,
whether or not the t-structure is accessible.
-/

open CategoryTheory HigherToposTheory
open HigherAlgebra.Stable

universe u v

namespace HigherAlgebra.Stable.Generation

/-- Presentability of a full subcategory of a stable quasicategory is invariant
under integral shifts of an isomorphism-closed class. -/
public theorem shiftPresentable {C : SSet.{u + 1}} [C.Quasicategory] (st : IsStable C)
    {P : ObjectProperty C.HomotopyCategory} (hp : P.IsClosedUnderIsomorphisms) (n : ℤ) :
    IsPresentableQuasicategory.{u, u + 1} (fullSubcategory C P : SSet.{u + 1}) ↔
      IsPresentableQuasicategory.{u, u + 1} (fullSubcategory C (shift P n) : SSet.{u + 1}) := by
  obtain ⟨F, hF, transport⟩ := shiftEquivalence st n
  have hn := isClosedUnderIsomorphisms_shift st hp n
  have e := AccessibleLocalization.categoricalEquivalences_fullSubcategory_of_iff
    P (shift P n) F hF (transport P hp) (fun ⟨i⟩ ↦ ⟨hn.of_iso i, hn.of_iso i.symm⟩)
  exact isPresentableQuasicategory_iff_of_categoricalEquivalences e

/-- Any small colimit of nonnegative objects is nonnegative. -/
public theorem isStableUnderSmallColimits_nonnegative {C : SSet.{v}} [C.Quasicategory]
    (st : IsStable C) {P Q : ObjectProperty C.HomotopyCategory} (h : IsTStructure P Q) :
    IsStableUnderSmallColimits.{u, v} P := by
  apply isStableUnderSmallColimits_iff.mpr
  intro K _ q hq base
  rw [app_simplicialRightConeVertex]
  exact stableUnderColimitsOfShape_iff.mp
    ((h.isTruncationPair_left st).stableUnderColimitsOfShape_left st) q hq base

end HigherAlgebra.Stable.Generation
