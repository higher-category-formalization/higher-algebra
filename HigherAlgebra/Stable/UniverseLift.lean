module

public import HigherAlgebra.Stable.ExactFunctor
import HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams
import HigherToposTheory.Chapter6.OriginalHemisphereUniverseLiftExactness

/-!
# Stable quasicategories in the next universe

A quasicategory is stable exactly when its lift to the next universe is stable, and a functor is
exact exactly when its lift is exact.

Every edge and every square of the lift comes from exactly one edge or square of the original
quasicategory. This correspondence respects zero objects and pullback squares by known results on
limits. It respects pushout squares because these are pullback squares in the opposite.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareRightEdge)
open HigherToposTheory.RelativeHomotopyBoundary (uliftSquareIso uliftHorn22Iso)
open LeanFormalizations.Quasicategories (IsZero IsPointed quasicategory_ulift_iff uliftStdIso
  fullyFaithfulSSetULift)
open HigherAlgebra.Pointed HigherAlgebra.Limits
open scoped Simplicial Prod

universe u

namespace HigherAlgebra.Stable

variable {C D : SSet.{u}}

private abbrev UL : SSet.{u} ⥤ SSet.{u + 1} := SSet.uliftFunctor.{u + 1, u}

/-- The square in the lift of `C` that corresponds to a square in `C`. -/
private def liftSquare (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ UL.obj C :=
  uliftSquareIso.{u, u + 1}.hom ≫ UL.map σ

/-- The edge in the lift of `C` that corresponds to an edge in `C`. -/
private def liftEdge (f : (Δ[1] : SSet.{u}) ⟶ C) : (Δ[1] : SSet.{u + 1}) ⟶ UL.obj C :=
  (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ UL.map f

private theorem liftSquare_surjective : Function.Surjective (liftSquare (C := C)) := fun τ =>
  ⟨fullyFaithfulSSetULift.{u, u + 1}.preimage (uliftSquareIso.{u, u + 1}.inv ≫ τ), by
    rw [liftSquare, Functor.FullyFaithful.map_preimage, Iso.hom_inv_id_assoc]⟩

private theorem liftEdge_surjective : Function.Surjective (liftEdge (C := C)) := fun τ =>
  ⟨fullyFaithfulSSetULift.{u, u + 1}.preimage ((uliftStdIso.{u, u + 1} ⦋1⦌).hom ≫ τ), by
    rw [liftEdge, Functor.FullyFaithful.map_preimage, Iso.inv_hom_id_assoc]⟩

private theorem liftEdge_injective : Function.Injective (liftEdge (C := C)) := fun _ _ h =>
  fullyFaithfulSSetULift.{u, u + 1}.map_injective ((cancel_epi _).1 h)

private theorem liftSquare_comp (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (F : C ⟶ D) :
    liftSquare σ ≫ UL.map F = liftSquare (σ ≫ F) := by
  rw [liftSquare, liftSquare, Functor.map_comp, Category.assoc]

private theorem squareRightEdge_liftSquare (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    squareRightEdge (liftSquare σ) = liftEdge (squareRightEdge σ) := by
  apply SSet.yonedaEquiv.injective
  rfl

private theorem topEdge_liftSquare (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    SSet.ι₀ ≫ liftSquare σ = liftEdge (SSet.ι₀ ≫ σ) := by
  apply SSet.yonedaEquiv.injective
  rfl

private theorem isZero_lift (x : C _⦋0⦌) : IsZero (UL.obj C) (ULift.up x) ↔ IsZero C x :=
  and_congr isInitial_ulift_iff isFinal_ulift_iff

private theorem isPullbackSquare_lift [C.Quasicategory] (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    IsPullbackSquare (liftSquare σ) ↔ IsPullbackSquare σ := by
  have h := RelativeHomotopyBoundary.isLimitDiagram_liftLeftCone_comp_iso_iff.{u, u + 1}
    uliftHorn22Iso (horn22LeftConeIsoSquare.hom ≫ σ)
  have e : horn22LeftConeIsoSquare.hom ≫ liftSquare σ =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ uliftHorn22Iso.{u, u + 1}.inv) ≫
        RelativeHomotopyBoundary.liftLeftCone.{u, u + 1} (horn22LeftConeIsoSquare.hom ≫ σ) :=
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ UL.map σ)
      RelativeHomotopyBoundary.horn22LeftConeIsoSquare_ulift.{u, u + 1})).trans
        ((Category.assoc _ _ _).trans (congrArg (simplicialJoinBifunctor.map _ ≫ ·)
          (RelativeHomotopyBoundary.liftLeftCone_postcomp _ _).symm))
  exact (iff_of_eq (congrArg IsLimitDiagram e)).trans h

private noncomputable def opLiftIso (C : SSet.{u}) : (UL.obj C).op ≅ UL.obj C.op :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl)

private theorem isPushoutSquare_lift [C.Quasicategory] (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    IsPushoutSquare (liftSquare σ) ↔ IsPushoutSquare σ := by
  have : (UL.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  have : (UL.obj C).op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have : (UL.obj C.op).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  have h : oppositeSquare (liftSquare σ) ≫ (opLiftIso C).hom =
      liftSquare (oppositeSquare σ) := by
    rfl
  rw [← isPullbackSquare_oppositeSquare_iff, ← isPullbackSquare_oppositeSquare_iff,
    ← isPullbackSquare_lift (oppositeSquare σ), ← h,
    isPullbackSquare_comp_iff_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso (opLiftIso C).hom)]

private theorem isFiberSequence_lift [C.Quasicategory] (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    IsFiberSequence (liftSquare σ) ↔ IsFiberSequence σ :=
  and_congr (isZero_lift _) (isPullbackSquare_lift σ)

private theorem isCofiberSequence_lift [C.Quasicategory] (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    IsCofiberSequence (liftSquare σ) ↔ IsCofiberSequence σ :=
  and_congr (isZero_lift _) (isPushoutSquare_lift σ)

/-- A quasicategory is stable exactly when its lift to the next universe is stable. -/
theorem isStable_ulift_iff [C.Quasicategory] :
    IsStable (SSet.uliftFunctor.{u + 1, u}.obj C) ↔ IsStable C := by
  refine and_congr ?_ (and_congr ?_ ?_)
  · exact ULift.up_surjective.exists.trans (exists_congr isZero_lift)
  · refine liftEdge_surjective.forall.trans (forall_congr' fun f => and_congr ?_ ?_)
    · refine liftSquare_surjective.exists.trans (exists_congr fun σ => ?_)
      rw [isFiberSequence_lift, squareRightEdge_liftSquare, liftEdge_injective.eq_iff]
    · refine liftSquare_surjective.exists.trans (exists_congr fun σ => ?_)
      rw [isCofiberSequence_lift, topEdge_liftSquare, liftEdge_injective.eq_iff]
  · refine liftSquare_surjective.forall.trans (forall_congr' fun σ => imp_congr (isZero_lift _) ?_)
    rw [isFiberSequence_lift, isCofiberSequence_lift]

/-- A functor of quasicategories is exact exactly when its lift to the next universe is exact. -/
theorem isExact_ulift_iff [C.Quasicategory] [D.Quasicategory] {F : C ⟶ D} :
    IsExact (SSet.uliftFunctor.{u + 1, u}.map F) ↔ IsExact F := by
  refine and_congr (ULift.up_surjective.forall.trans (forall_congr' fun x =>
    imp_congr (isZero_lift x) (isZero_lift _)))
    (liftSquare_surjective.forall.trans (forall_congr' fun σ => ?_))
  rw [liftSquare_comp, isFiberSequence_lift, isFiberSequence_lift]

end HigherAlgebra.Stable
