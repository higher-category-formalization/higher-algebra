module

public import HigherAlgebra.Stable.ExactFunctor
public import HigherToposTheory.Chapter5.Localizations
import HigherAlgebra.Stable.BicartesianSequences
import HigherAlgebra.Stable.FiniteLimits
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.LeftExactLimits
import HigherToposTheory.Chapter6.RightFibrationLocalizations

/-!
# Left-exact localizations of stable quasicategories

[Higher Algebra, Lemma 1.4.4.7](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=158)
treats a reflective full subcategory. For the application to Proposition 1.4.4.9 we
allow any fully faithful right adjoint, as in HTT Definition 5.2.7.2.

A left-exact reflector carries the bicartesian squares of the stable source to
bicartesian squares in the target. Lift an edge along the right adjoint, take a
fiber or cofiber in the source, and apply the reflector. The counit identifies
the resulting edge with the original one up to homotopy. This gives both kinds
of sequences without choosing a full subcategory presenting the localization.
-/

open CategoryTheory MonoidalCategory SSet Opposite HigherToposTheory
open HigherAlgebra.Pointed
open LeanFormalizations.Quasicategories (IsZero)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {L : C ⟶ D}

/-- A left adjoint between stable quasicategories is left exact, by HA 1.1.4.1. -/
public theorem isLeftExact_of_leftAdjoint (hC : IsStable C) (hD : IsStable D)
    {G : D ⟶ C} (adj : IsQuasicategoryLeftAdjoint L G) : IsLeftExact L := by
  apply (preservesFiniteLimits_iff_isLeftExact hC).1
  apply (preservesFiniteLimits_iff_isExact hC hD).2
  apply (preservesFiniteColimits_iff_isExact hC hD).1
  exact fun _ _ q hq => adj.isColimitDiagram_comp q hq

/-- HA 1.4.4.7. A localization of a stable quasicategory is left exact
if and only if its target is stable. -/
public theorem isLeftExact_iff_isStable_of_isLocalizationFunctor (hC : IsStable C)
    (loc : IsLocalizationFunctor L) : IsLeftExact L ↔ IsStable D := by
  obtain ⟨G, adj, ff⟩ := loc
  refine ⟨fun lex => ?_, fun hD => isLeftExact_of_leftAdjoint hC hD adj⟩
  have col : PreservesFiniteColimits L := fun _ _ q hq => adj.isColimitDiagram_comp q hq
  have zero {z : C _⦋0⦌} (hz : IsZero C z) : IsZero D (L.app (op ⦋0⦌) z) :=
    ⟨IsKappaRightExact.isInitial_image ((preservesFiniteColimits_iff_isRightExact hC).1 col) hz.1,
      IsKappaLeftExact.isFinal_image lex hz.2⟩
  have both {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hs : IsFiberSequence σ) :
      IsFiberSequence (σ ≫ L) ∧ IsCofiberSequence (σ ≫ L) := by
    have hc := (hC.isFiberSequence_iff_isCofiberSequence σ).1 hs
    refine ⟨⟨zero hs.1, ?_⟩, ⟨zero hc.1, ?_⟩⟩
    · have p := (preservesFiniteLimits_iff_isLeftExact hC).2 lex
        (Λ[2, 2] : SSet.{u}) (horn22LeftConeIsoSquare.hom ≫ σ) hs.2
      erw [Category.assoc] at p
      exact p
    · have p := adj.isColimitDiagram_comp (horn20RightConeIsoSquare.hom ≫ σ) hc.2
      rw [Category.assoc] at p
      exact p
  have back (f : Δ[1] ⟶ D) : AreHomotopic ((f ≫ G) ≫ L) f := by
    have h := (adj.areHomotopic_counit ff).comp_left f
    rwa [Category.comp_id, ← Category.assoc] at h
  apply isStable_of_exists_areHomotopic
  · obtain ⟨z, hz⟩ := hC.1
    exact ⟨_, zero hz⟩
  · intro f
    obtain ⟨σ, hs, e⟩ := hC.hasFiber (f ≫ G)
    have h := back f
    rw [← e] at h
    exact ⟨_, (both hs).1, (both hs).2, h⟩
  · intro f
    obtain ⟨σ, hs, e⟩ := hC.hasCofiber (f ≫ G)
    have h := back f
    rw [← e] at h
    have b := both ((hC.isFiberSequence_iff_isCofiberSequence σ).2 hs)
    exact ⟨_, b.1, b.2, h⟩

end HigherAlgebra.Stable
