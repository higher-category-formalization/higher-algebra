module

public import HigherToposTheory.Chapter5.LocallyCocartesianCriterion
public import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
public import LeanFormalizations.Quasicategories.CategoricalInverses
import HigherAlgebra.Operad.ApproximationMonoidReplacement
-- Use the private lemmas for cotensoring a fibration and for the two endpoint evaluations.
import all HigherAlgebra.Quasicategory.MapsOverPostcomposition
import all HigherToposTheory.Chapter5.CoherentHomotopyFibers
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration

/-!
# Local coCartesianity in the arrow category

An equivalence of arrows may move both endpoints over the base. Evaluate
the coherent family at either endpoint after comparing its total space to
a pullback. This applies in particular when transporting projection cones
in [HA 2.4.2.11](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=295).
-/

open CategoryTheory Limits MorphismProperty SSet HigherToposTheory
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {Y S : SSet.{u}} [Y.Quasicategory] [S.Quasicategory] {q : Y ⟶ S}

/-- Evaluating a coherent family of edges at a vertex of the walking isomorphism
preserves and reflects local coCartesianity. -/
private theorem isLocallyCocartesianEdge_iff_evaluation (hq : categoricalFibrations q)
    (a : (Δ[1] : SSet.{u}) ⟶ (ihom coherentIso.{u}).obj Y) (v : coherentIso.{u} _⦋0⦌) :
    IsLocallyCocartesianEdge ((ihom coherentIso.{u}).map q) a ↔
      IsLocallyCocartesianEdge q (a ≫ coherentIsoEvaluation Y v) := by
  have hp : categoricalFibrations ((ihom coherentIso.{u}).map q) :=
    categoricalFibrations_of_quasicategoryIsofibrations (quasicategoryIsofibrations_ihom_map hq)
  -- Compare the family with the pullback of q along evaluation at v.
  let F := pullback.lift (coherentIsoEvaluation Y v) ((ihom coherentIso.{u}).map q)
    (evaluation_naturality q v).symm
  have hfst : F ≫ pullback.fst q (coherentIsoEvaluation S v) = coherentIsoEvaluation Y v :=
    pullback.lift_fst _ _ _
  -- Both evaluation and its pullback are trivial fibrations.
  have hF : categoricalEquivalences F := by
    refine categoricalEquivalences.of_postcomp F (pullback.fst q (coherentIsoEvaluation S v))
      (categoricalEquivalence_of_rlp_monomorphisms
        ((monomorphisms SSet.{u}).rlp.pullback_fst _ _ (rlp_evaluation S v))) ?_
    rw [hfst]
    exact categoricalEquivalence_of_rlp_monomorphisms (rlp_evaluation Y v)
  have h := isLocallyCocartesianEdge_iff_of_equivalence_over (pullback.lift_snd _ _ _) hp
    (categoricalFibrations.pullback_snd _ _ hq) hF a
  rwa [isLocallyCocartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback _ _),
    Category.assoc, hfst] at h

/-- Local coCartesianity is invariant under equivalences in the arrow quasicategory. -/
public theorem isLocallyCocartesianEdge_iff_of_functionSpaceIsoClass_eq
    (hq : categoricalFibrations q) {e d : (Δ[1] : SSet.{u}) ⟶ Y}
    (h : functionSpaceIsoClass e = functionSpaceIsoClass d) :
    IsLocallyCocartesianEdge q e ↔ IsLocallyCocartesianEdge q d := by
  obtain ⟨a, rfl, rfl⟩ := (functionSpaceIsoClass_eq_iff_exists_coherentHomotopy e d).1 h
  exact (isLocallyCocartesianEdge_iff_evaluation hq a _).symm.trans
    (isLocallyCocartesianEdge_iff_evaluation hq a _)

end HigherAlgebra.Quasicategory
