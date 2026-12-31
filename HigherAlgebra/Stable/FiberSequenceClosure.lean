module

public import HigherAlgebra.Stable.ClosedUnderFiberSequences
public import HigherAlgebra.Stable.TruncationPair
public import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherAlgebra.Localization.ReflectiveSubcategory
import HigherToposTheory.Chapter6.FiniteLimitsFromPullbacks

/-!
# Classes of objects closed under fiber sequences

Let `C` be a stable quasicategory. We give two sources of classes of objects that are closed under
fiber sequences.

Suppose that the full subcategory on a class is reflective and coreflective. The class is closed
under fibers because it is reflective, and under cofibers because it is coreflective. Hence it is
closed under fiber sequences: `isClosedUnderFiberSequences_of_isQuasicategoryLeftAdjoint`.

Suppose that the first class of a truncation pair is closed under fiber sequences. Then the second
class is also closed under fiber sequences: `IsTruncationPair.isClosedUnderFiberSequences_right`.
The second class of a truncation pair is always closed under fibers and extensions. For the cofiber
`c` of an edge of the second class, a map `t ⟶ c` from the first class is zero because the
desuspension of `t` also belongs to the first class.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.PointwiseKanExtension (oppositeObjectProperty_mk)
open HigherAlgebra.Pointed
open LeanFormalizations.Quasicategories (IsZero)
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C : SSet.{u}} [C.Quasicategory] {P P₀ P₁ : ObjectProperty C.HomotopyCategory}

/-- In a stable quasicategory a class of objects is closed under fiber sequences if the inclusion of
its full subcategory has a left adjoint and a right adjoint. -/
theorem isClosedUnderFiberSequences_of_isQuasicategoryLeftAdjoint [P.IsClosedUnderIsomorphisms]
    (hC : IsStable C) {L R : C ⟶ (fullSubcategory C P : SSet.{u})}
    (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory C P).ι)
    (hR : IsQuasicategoryLeftAdjoint (fullSubcategory C P).ι R) :
    IsClosedUnderFiberSequences P := by
  have : C.op.Quasicategory := HigherToposTheory.quasicategory_op
  have h := Localization.isStableUnderFiniteLimits_of_isQuasicategoryLeftAdjoint hL
  have h' := Localization.isStableUnderFiniteLimits_oppositeObjectProperty hR
  have hz {z : C _⦋0⦌} (hz : IsZero C z) : P (mk z) := h.prop_of_isFinal hz.2
  obtain ⟨z, hz'⟩ := hC.1
  refine ⟨⟨z, hz', hz hz'⟩, fun σ hσ h₁ ↦ ⟨fun h₀ ↦ ?_, fun h₂ ↦ ?_⟩⟩
  · have hσ' := (hC.isFiberSequence_iff_isCofiberSequence σ).1 hσ
    have hσ'' := (Limits.isPullbackSquare_oppositeSquare_iff σ).2 hσ'.2
    exact (oppositeObjectProperty_mk P _).1 (h'.prop_of_isPullbackSquare hσ''
      ((oppositeObjectProperty_mk P _).2 h₁) ((oppositeObjectProperty_mk P _).2 (hz hσ.1))
      ((oppositeObjectProperty_mk P _).2 h₀))
  · exact h.prop_of_isPullbackSquare hσ.2 h₁ (hz hσ.1) h₂

/-- If the first class of a truncation pair is closed under fiber sequences, then so is the second
class. -/
theorem IsTruncationPair.isClosedUnderFiberSequences_right
    (hC : IsStable C) (h : IsTruncationPair P₀ P₁) (h₀ : IsClosedUnderFiberSequences P₀) :
    IsClosedUnderFiberSequences P₁ := by
  obtain ⟨z, hz⟩ := hC.1
  refine ⟨⟨z, hz, h.right_of_isFinal hC hz.2⟩, fun σ hσ h₁ ↦ ?_⟩
  obtain ⟨f, g, hfg⟩ := hσ.exists_hasFiberSequence
  refine ⟨fun ha ↦ (h.right_iff hC).2 fun t ht ↦ ?_, h.right_of_hasFiberSequence_left hC hfg h₁⟩
  obtain ⟨c, k, hgk, hc⟩ := hfg.exists_rotate hC
  obtain ⟨t', ht'⟩ := hC.exists_isSuspension_left t
  have ht₀ : P₀ (mk t') := by
    obtain ⟨τ, hτ, hτ', rfl, rfl⟩ := ht'
    exact (h₀.2 τ ((hC.isFiberSequence_iff_isCofiberSequence τ).2 hτ) (h₀.prop_of_isZero hτ')).2 ht
  exact hgk.subsingleton_hom (h.subsingleton_hom ht h₁)
    ((ht'.subsingleton_hom_iff hC hc).2 (h.subsingleton_hom ht₀ ha))

end HigherAlgebra.Stable
