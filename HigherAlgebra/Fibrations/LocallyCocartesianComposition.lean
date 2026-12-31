module

public import HigherToposTheory.Chapter5.LocallyCocartesianCriterion
public import HigherAlgebra.Operads.CocartesianLifts
public import HigherToposTheory.Chapter2.LocallyCartesianConsequences
public import HigherAlgebra.Fibrations.LocallyCocartesianEdges

/-!
# Locally coCartesian edges for a composite

Base change to the image edge reduces the local assertion to composition of
coCartesian edges. This applies to the source projection of an outgoing comma
category followed by the arity map in HA 2.4.2.11.
-/

open CategoryTheory Limits SSet HigherToposTheory
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

/-- A coCartesian edge whose image is locally coCartesian is locally coCartesian
for the composite. -/
public theorem isLocallyCocartesianEdge_comp {A B S : SSet.{u}} (f : A ⟶ B) (g : B ⟶ S)
    (e : (Δ[1] : SSet.{u}) ⟶ A) (hf : IsCocartesianEdge f e)
    (hg : IsLocallyCocartesianEdge g (e ≫ f)) : IsLocallyCocartesianEdge (f ≫ g) e := by
  unfold IsLocallyCocartesianEdge
  rw [← baseChangeMap_snd (rfl : f ≫ g = f ≫ g)]
  refine Operads.isCocartesianEdge_comp _ _ _ ?_ ?_
  · apply isCocartesianEdge_of_isPullback (isPullback_baseChangeMap _ _)
    rwa [pullback.lift_fst]
  · apply isCocartesianEdge_of_isLocallyCocartesianEdge_of_comp_eq_id
    · rw [Category.assoc, baseChangeMap_snd, pullback.lift_snd]
    · rwa [isLocallyCocartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback _ _),
        Category.assoc, baseChangeMap_fst, pullback.lift_fst_assoc]

end HigherAlgebra.Quasicategory
