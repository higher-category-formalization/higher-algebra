module

public import HigherToposTheory.Chapter5.CompactlyGeneratedCategories
public import HigherToposTheory.Chapter5.PresentableFibrationClassifiers
import all HigherToposTheory.Chapter5.PresentableFibrationClassifiers
import all HigherToposTheory.Chapter5.PresentableCategoriesDuality

/-!
# Adjoint functors on the edges of a classifier

For the object conditions in HA 4.7.4.17–18, we test when a classified fibration carries
both Cartesian and coCartesian structures. HTT Corollary 5.2.2.5 and its dual test the
transition functors on the fibers. The comparison with the functors of the classifier
transfers these tests to all edges of the lifted base. In the coCartesian case we use
the corrected convention of HTT 3.3.2.2, so that the classifier takes values equivalent
to the fibers themselves.
-/

open CategoryTheory Limits SSet HigherToposTheory HigherToposTheory.PresentableFibrations
open LeanFormalizations.Quasicategories (uliftStdIso)
open scoped Simplicial

universe u

namespace HigherAlgebra.AdjointableDiagrams

variable {X S : SSet.{u}} {p : X ⟶ S}

private theorem exists_opposite_liftEdge
    (e : (Δ[1] : SSet.{u + 1}) ⟶ ((SSet.uliftFunctor.{u + 1, u}).obj S).op) :
    ∃ g : (Δ[1] : SSet.{u}) ⟶ S, oppositeEdge ((uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫
      (SSet.uliftFunctor.{u + 1, u}).map g) = e := by
  obtain ⟨g, hg⟩ := exists_liftEdge (oppositeEdge e ≫ opFunctorCompOpFunctorIso.hom.app _)
  refine ⟨g, ?_⟩
  rw [hg, oppositeEdge, Functor.map_comp, ← Category.assoc]
  change oppositeEdge (oppositeEdge e) ≫ opFunctorCompOpFunctorIso.hom.app _ = e
  rw [oppositeEdge_oppositeEdge, Category.assoc, Iso.inv_hom_id_app]
  exact Category.comp_id _

/-- A Cartesian fibration is also coCartesian exactly when each edge of its contravariant
classifier has a left adjoint. -/
public theorem isCocartesianFibration_iff_classifierEdges
    {χ : ((SSet.uliftFunctor.{u + 1, u}).obj S).op ⟶ catInfinity.{u}}
    (hχ : ClassifiesCartesianFibration p (cartesianClassifier χ)) :
    IsCocartesianFibration p ↔
      ∀ e : (Δ[1] : SSet.{u + 1}) ⟶ ((SSet.uliftFunctor.{u + 1, u}).obj S).op,
        catInfinity.EdgeSatisfies
          (fun C D G ↦ ∃ F : D.1 ⟶ C.1, IsQuasicategoryLeftAdjoint F G) (e ≫ χ) := by
  have hp : InnerFibration p := hχ.1.innerFibration
  have (t : (Δ[0] : SSet.{u}) ⟶ S) : (pullback p t).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd p t)
  have key (e : (Δ[1] : SSet.{u}) ⟶ S) {g}
      (hg : (IntervalCorrespondence.ofEdge p e).IsAssociatedRight g) :
      catInfinity.EdgeSatisfies
        (fun C D G ↦ ∃ F : D.1 ⟶ C.1, IsQuasicategoryLeftAdjoint F G)
        (oppositeClassifierEdge χ e) ↔ ∃ f, IsQuasicategoryLeftAdjoint f g := by
    obtain ⟨C, D, G, hG⟩ : ∃ (C D : SmallQuasicategory.{u}) (G : C.1 ⟶ D.1),
        oppositeClassifierEdge χ e = catInfinityEdgeOf G :=
      ⟨_, _, exists_eq_catInfinityEdgeOf _ rfl rfl⟩
    have := C.2
    have := D.2
    rw [hG, catInfinityEdgeOf, catInfinity.edgeSatisfies_iff, Equiv.apply_symm_apply]
    exact (hχ.areEquivalentFunctors e hg hG).exists_leftAdjoint_iff.symm
  rw [hχ.1.isCocartesianFibration_iff_forall_associatedRight_hasLeftAdjoint]
  constructor
  · intro h e'
    obtain ⟨e, rfl⟩ := exists_opposite_liftEdge e'
    obtain ⟨g, hg⟩ := (IntervalCorrespondence.ofEdge p e).exists_isAssociatedRight
      (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p e) hχ.1)
    exact (key e hg).2 (h e g hg)
  · exact fun h e _ hg ↦ (key e hg).1 (h _)

/-- A coCartesian fibration is also Cartesian exactly when each edge of its covariant
classifier has a right adjoint. -/
public theorem isCartesianFibration_iff_classifierEdges
    {χ : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ catInfinity.{u}}
    (hχ : ClassifiesCocartesianFibration p χ) :
    IsCartesianFibration p ↔
      ∀ e : (Δ[1] : SSet.{u + 1}) ⟶ (SSet.uliftFunctor.{u + 1, u}).obj S,
        catInfinity.EdgeSatisfies
          (fun C D F ↦ ∃ G : D.1 ⟶ C.1, IsQuasicategoryLeftAdjoint F G) (e ≫ χ) := by
  have hp : InnerFibration p := (isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hχ.1 |>.1
  have (t : (Δ[0] : SSet.{u}) ⟶ S) : (pullback p t).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd p t)
  have key (e : (Δ[1] : SSet.{u}) ⟶ S) {f}
      (hf : (IntervalCorrespondence.ofEdge p e).IsAssociatedLeft f) :
      catInfinity.EdgeSatisfies
        (fun C D F ↦ ∃ G : D.1 ⟶ C.1, IsQuasicategoryLeftAdjoint F G)
        (classifierEdge χ e) ↔ ∃ g, IsQuasicategoryLeftAdjoint f g := by
    obtain ⟨C, D, F, hF⟩ : ∃ (C D : SmallQuasicategory.{u}) (F : C.1 ⟶ D.1),
        classifierEdge χ e = catInfinityEdgeOf F :=
      ⟨_, _, exists_eq_catInfinityEdgeOf _ rfl rfl⟩
    have := C.2
    have := D.2
    rw [hF, catInfinityEdgeOf, catInfinity.edgeSatisfies_iff, Equiv.apply_symm_apply]
    exact (hχ.areEquivalentFunctors e hf hF).exists_rightAdjoint_iff.symm
  rw [isCartesianFibration_iff_forall_associatedLeft_hasRightAdjoint hχ.1]
  constructor
  · intro h e'
    obtain ⟨e, rfl⟩ := exists_liftEdge e'
    obtain ⟨f, hf⟩ := (IntervalCorrespondence.ofEdge p e).exists_isAssociatedLeft
      (isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback p e) hχ.1)
    exact (key e hf).2 (h e f hf)
  · exact fun h e _ hf ↦ (key e hf).1 (h _)

end HigherAlgebra.AdjointableDiagrams
