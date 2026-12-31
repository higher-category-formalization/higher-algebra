module

public import HigherAlgebra.Quasicategory.Cylinders
public import HigherToposTheory.Chapter2.ArrowBifibrations
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
import HigherAlgebra.Quasicategories.RepresentedMorphisms
import HigherToposTheory.Chapter5.LeftKanExtensionComparison

/-!
# Families of arrows with a prescribed target

Let `g : D ⟶ A` be a functor of quasicategories. The pullback of `Fun(Δ¹, A) ⟶ A`, the evaluation
at the target, along `g` has as objects the pairs of an object `d` of `D` and an arrow `a ⟶ g(d)`
of `A`. HigherToposTheory calls it `arrowTargetPullback g`.

A map from `K` to this pullback is a map `b : K ⟶ D` together with a cylinder `K ⊗ Δ[1] ⟶ A` that
ends at `b ≫ g`. The map is `liftCylinder`. An edge of the pullback is an equivalence if and only if
the edge of its sources and its edge in `D` are equivalences. So a homotopy between two maps to the
pullback can be given by a compatible pair of cylinders.
-/

@[expose] public noncomputable section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite
  HigherToposTheory
open HigherToposTheory.HypercoverFiniteRefinement (rcurry rcurry_runcurry runcurry)
open HigherToposTheory.IntervalCorrespondence (intervalEdge)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {A D K K' : SSet.{u}}

variable [A.Quasicategory] [D.Quasicategory] (g : D ⟶ A)

/-- The pullback of the target evaluation along a functor of quasicategories is a quasicategory. -/
theorem quasicategory_arrowTargetPullback : (arrowTargetPullback g).Quasicategory := by
  have := (isCartesianFibration_arrowTargetPullbackSource g).1
  exact SSet.quasicategory_of_innerFibration (arrowTargetPullbackSource g)

private theorem isEquivalenceEdge_iff_isIso {X : SSet.{u}} [X.Quasicategory]
    (e : (Δ[1] : SSet.{u}) ⟶ X) :
    IsEquivalenceEdge e ↔ IsIso (homMk (SSet.Edge.mk' (SSet.yonedaEquiv e))) :=
  Quasicategories.Represents.isEquivalenceEdge_iff ⟨_, Equiv.symm_apply_apply _ _, rfl⟩

/-- An edge of the pullback is an equivalence exactly when the edge of its sources and the edge of
its objects of `D` are equivalences. -/
theorem isEquivalenceEdge_arrowTargetPullback_iff (e : (Δ[1] : SSet.{u}) ⟶ arrowTargetPullback g) :
    IsEquivalenceEdge e ↔ IsEquivalenceEdge (e ≫ arrowTargetPullbackSource g) ∧
      IsEquivalenceEdge (e ≫ pullback.snd _ _) := by
  have := quasicategory_arrowTargetPullback g
  have := (isCartesianFibration_arrowTargetPullbackSource g).1
  rw [isEquivalenceEdge_iff_isIso (e ≫ pullback.snd _ _),
    ← isCartesianEdge_arrowTargetPullbackSource_iff, isEquivalenceEdge_iff_isIso e,
    isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map (arrowTargetPullbackSource g), and_comm]
  refine and_congr (Iff.symm ?_) (iff_of_eq (congrArg (IsCartesianEdge _) ?_))
  · refine Quasicategories.Represents.isEquivalenceEdge_iff ⟨_, (Equiv.symm_apply_eq _).2 ?_, rfl⟩
    rw [SSet.Edge.map_edge, SSet.Edge.mk'_edge, SSet.yonedaEquiv_comp]
  · exact Equiv.symm_apply_apply _ _

section

omit [A.Quasicategory] [D.Quasicategory]
variable {g}

/-- The map to the pullback that is given by a cylinder in `A` and a map to `D`. -/
def liftCylinder (a : K ⊗ (Δ[1] : SSet.{u}) ⟶ A) (b : K ⟶ D) (w : SSet.ι₁ ≫ a = b ≫ g) :
    K ⟶ arrowTargetPullback g :=
  pullback.lift (rcurry a) b (by
    rw [rcurry_eq_horizontalArrowDiagram, horizontalArrowDiagram_endpoint_one, w])

variable {a : K ⊗ (Δ[1] : SSet.{u}) ⟶ A} {b : K ⟶ D} (w : SSet.ι₁ ≫ a = b ≫ g)

/-- The arrows of the map that is given by a cylinder. -/
@[reassoc]
theorem liftCylinder_fst : liftCylinder a b w ≫ pullback.fst _ _ = rcurry a :=
  pullback.lift_fst _ _ _

/-- The part in `D` of the map that is given by a cylinder. -/
@[reassoc]
theorem liftCylinder_snd : liftCylinder a b w ≫ pullback.snd _ _ = b :=
  pullback.lift_snd _ _ _

/-- The sources of the arrows of the map that is given by a cylinder. -/
@[reassoc]
theorem liftCylinder_source : liftCylinder a b w ≫ arrowTargetPullbackSource g = SSet.ι₀ ≫ a := by
  rw [arrowTargetPullbackSource, liftCylinder_fst_assoc, rcurry_eq_horizontalArrowDiagram,
    horizontalArrowDiagram_endpoint_zero]

/-- Two maps to the pullback are equal if they have the same cylinder and the same part in `D`. -/
theorem hom_ext_arrowTargetPullback {m m' : K ⟶ arrowTargetPullback g}
    (h : runcurry (m ≫ pullback.fst _ _) = runcurry (m' ≫ pullback.fst _ _))
    (h' : m ≫ pullback.snd _ _ = m' ≫ pullback.snd _ _) : m = m' := by
  refine pullback.hom_ext ?_ h'
  rw [← rcurry_runcurry (m ≫ _), h, rcurry_runcurry]

/-- The cylinder of a map to the pullback ends at the image of its part in `D`. -/
theorem ι₁_runcurry_fst (m : K ⟶ arrowTargetPullback g) :
    SSet.ι₁ ≫ runcurry (m ≫ pullback.fst _ _) = (m ≫ pullback.snd _ _) ≫ g := by
  rw [ι₁_runcurry, Category.assoc, pullback.condition, Category.assoc]

/-- Every map to the pullback is given by its cylinder and its part in `D`. -/
theorem liftCylinder_runcurry (m : K ⟶ arrowTargetPullback g) :
    liftCylinder (runcurry (m ≫ pullback.fst _ _)) (m ≫ pullback.snd _ _)
      (ι₁_runcurry_fst m) = m :=
  pullback.hom_ext ((liftCylinder_fst _).trans (rcurry_runcurry _))
    (liftCylinder_snd _)

/-- Precomposition of the map that is given by a cylinder. -/
theorem comp_liftCylinder (f : K' ⟶ K) :
    f ≫ liftCylinder a b w = liftCylinder (f ▷ (Δ[1] : SSet.{u}) ≫ a) (f ≫ b) (by
      rw [Category.assoc, ← w]; rfl) := by
  apply pullback.hom_ext
  · rw [Category.assoc, liftCylinder_fst, liftCylinder_fst, rcurry_eq_horizontalArrowDiagram,
      rcurry_eq_horizontalArrowDiagram, horizontalArrowDiagram_comp]
  · rw [Category.assoc, liftCylinder_snd, liftCylinder_snd]

end

/-- A compatible pair of cylinders, in `A` and in `D`, is a homotopy between two maps to the
pullback, if its components at the sources and in `D` are equivalences. -/
theorem areHomotopic_liftCylinder {S : (K ⊗ (Δ[1] : SSet.{u})) ⊗ Δ[1] ⟶ A}
    {T : K ⊗ (Δ[1] : SSet.{u}) ⟶ D} (w : SSet.ι₁ ≫ S = T ≫ g)
    (hS : ∀ k, IsEquivalenceEdge (intervalEdge k ≫ SSet.ι₀ ≫ S))
    (hT : ∀ k, IsEquivalenceEdge (intervalEdge k ≫ T)) :
    AreHomotopic (SSet.ι₀ ≫ liftCylinder S T w) (SSet.ι₁ ≫ liftCylinder S T w) := by
  have := quasicategory_arrowTargetPullback g
  refine LeftKanExtensionComparison.areHomotopic_of_forall_isIsoAt fun k ↦ ?_
  change IsEquivalenceEdge (intervalEdge k ≫ _)
  rw [isEquivalenceEdge_arrowTargetPullback_iff, Category.assoc, liftCylinder_source,
    Category.assoc, liftCylinder_snd]
  exact ⟨hS k, hT k⟩

end HigherAlgebra.Quasicategory
