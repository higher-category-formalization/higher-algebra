module

public import HigherAlgebra.Stable.TStructure
public import HigherToposTheory.Chapter6.OriginalHemisphereUniverseLiftCore
import HigherAlgebra.Stable.UniverseLift
import HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams
import HigherToposTheory.Chapter6.OriginalHemisphereUniverseLiftExactness
import HigherToposTheory.Chapter6.TopologicalLocalizations.RepresentableSubobjects

/-!
# Fiber sequences and t-structures in the next universe

A square in a quasicategory is a fiber sequence exactly when its lift to the next universe is one.
So the lift of a stable quasicategory has the same suspensions, and a t-structure on a stable
quasicategory gives a t-structure on its lift.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.RelativeHomotopyBoundary (uliftSquareIso uliftHorn22Iso)
open LeanFormalizations.Quasicategories
  (quasicategory_ulift_iff exists_edge_of_homotopyCategory_hom)
open HigherAlgebra.Pointed HigherAlgebra.Limits
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial Prod

universe u

namespace HigherAlgebra.Stable

variable {C : SSet.{u}} [C.Quasicategory]

/-- A square is a fiber sequence exactly when its lift to the next universe is a fiber sequence. -/
theorem isFiberSequence_ulift_iff (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    IsFiberSequence (uliftSquareIso.{u, u + 1}.hom ≫ SSet.uliftFunctor.{u + 1, u}.map σ) ↔
      IsFiberSequence σ := by
  refine and_congr (and_congr isInitial_ulift_iff isFinal_ulift_iff) ?_
  refine (iff_of_eq (congrArg IsLimitDiagram ?_)).trans
    (RelativeHomotopyBoundary.isLimitDiagram_liftLeftCone_comp_iso_iff.{u, u + 1}
      uliftHorn22Iso (horn22LeftConeIsoSquare.hom ≫ σ))
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ SSet.uliftFunctor.{u + 1, u}.map σ)
    RelativeHomotopyBoundary.horn22LeftConeIsoSquare_ulift.{u, u + 1})).trans
      ((Category.assoc _ _ _).trans (congrArg (simplicialJoinBifunctor.map _ ≫ ·)
        (RelativeHomotopyBoundary.liftLeftCone_postcomp _ _).symm))

/-- The lift of a suspension in a stable quasicategory is a suspension. -/
theorem IsSuspension.ulift (hC : IsStable C) {x y : C _⦋0⦌} (h : IsSuspension x y) :
    IsSuspension (C := SSet.uliftFunctor.{u + 1, u}.obj C) (ULift.up x) (ULift.up y) := by
  have : (SSet.uliftFunctor.{u + 1, u}.obj C).Quasicategory :=
    (quasicategory_ulift_iff C).2 inferInstance
  obtain ⟨σ, hσ, hz, rfl, rfl⟩ := h
  exact ⟨_, ((isStable_ulift_iff.2 hC).isFiberSequence_iff_isCofiberSequence _).1
    ((isFiberSequence_ulift_iff σ).2 ((hC.isFiberSequence_iff_isCofiberSequence σ).2 hσ)),
      ⟨isInitial_ulift_iff.2 hz.1, isFinal_ulift_iff.2 hz.2⟩, rfl, rfl⟩

/-- If there is at most one map between two objects of `C`, up to homotopy, then the same holds in
the lift of `C`. -/
theorem subsingleton_hom_ulift {x y : C _⦋0⦌} (h : Subsingleton (mk x ⟶ mk y)) :
    Subsingleton ((mk (ULift.up x) : (SSet.uliftFunctor.{u + 1, u}.obj C).HomotopyCategory) ⟶
      mk (ULift.up y)) := by
  have : (SSet.uliftFunctor.{u + 1, u}.obj C).Quasicategory :=
    (quasicategory_ulift_iff C).2 inferInstance
  refine ⟨fun φ ψ ↦ ?_⟩
  obtain ⟨φ, rfl⟩ := exists_edge_of_homotopyCategory_hom φ
  obtain ⟨ψ, rfl⟩ := exists_edge_of_homotopyCategory_hom ψ
  exact congrArg (uliftHomotopyFunctor C).map (h.elim
    ((uliftHomotopyFunctorInv C).map (homMk φ)) ((uliftHomotopyFunctorInv C).map (homMk ψ)))

variable {P Q : ObjectProperty C.HomotopyCategory}

omit [C.Quasicategory] in
/-- The class of objects of the lift of `C` that corresponds to a class `P` of objects of `C`. -/
@[expose] def uliftClass (P : ObjectProperty C.HomotopyCategory) :
    ObjectProperty (SSet.uliftFunctor.{u + 1, u}.obj C).HomotopyCategory :=
  fun X ↦ P (mk (SSet.HomotopyCategory.objEquiv X).down)

omit [C.Quasicategory] in
/-- If `P` is closed under isomorphisms, then so is the corresponding class in the lift of `C`. -/
theorem isClosedUnderIsomorphisms_uliftClass (hP : P.IsClosedUnderIsomorphisms) :
    (uliftClass P).IsClosedUnderIsomorphisms where
  of_iso {_ _} i hX := P.prop_of_iso ((uliftHomotopyFunctorInv C).mapIso i) hX

/-- The class of objects of the lift that corresponds to a shift of `P` is the shift of the class
that corresponds to `P`. -/
theorem shift_uliftClass_iff (hC : IsStable C) (hP : P.IsClosedUnderIsomorphisms) (n : ℤ)
    (x : C _⦋0⦌) : shift (uliftClass P) n (mk (ULift.up x)) ↔ shift P n (mk x) := by
  have : (SSet.uliftFunctor.{u + 1, u}.obj C).Quasicategory :=
    (quasicategory_ulift_iff C).2 inferInstance
  obtain ⟨s, hs, rfl⟩ := hC.exists_isSuspensionFamily x n
  have hs' : IsSuspensionFamily (C := SSet.uliftFunctor.{u + 1, u}.obj C)
      fun k ↦ ULift.up (s k) := fun k ↦ (hs k).ulift hC
  have h₁ := hs.shift_iff hC hP 0 n
  have h₂ := hs'.shift_iff (isStable_ulift_iff.2 hC) (isClosedUnderIsomorphisms_uliftClass hP) 0 n
  rw [zero_add] at h₁ h₂
  exact h₂.trans h₁.symm

/-- A t-structure on a stable quasicategory gives a t-structure on its lift to the next universe. -/
theorem IsTStructure.ulift (hC : IsStable C) (h : IsTStructure P Q) :
    IsTStructure (uliftClass P) (uliftClass Q) := by
  have : (SSet.uliftFunctor.{u + 1, u}.obj C).Quasicategory :=
    (quasicategory_ulift_iff C).2 inferInstance
  obtain ⟨hP, hQ, hPQ, ⟨hP₁, hQ₁⟩, hx⟩ := h
  refine ⟨isClosedUnderIsomorphisms_uliftClass hP, isClosedUnderIsomorphisms_uliftClass hQ,
    fun X Y hX hY ↦ ?_, ⟨fun X hX ↦ hP₁ _ ((shift_uliftClass_iff hC hP 1 _).1 hX),
      fun X hX ↦ hQ₁ _ ((shift_uliftClass_iff hC hQ (-1) _).1 hX)⟩, fun x ↦ ?_⟩
  · exact subsingleton_hom_ulift (hPQ _ _ hX ((shift_uliftClass_iff hC hQ (-1) _).1 hY))
  · obtain ⟨σ, hσ, hx, ha, hb⟩ := hx x.down
    exact ⟨_, (isFiberSequence_ulift_iff σ).2 hσ, congrArg ULift.up hx, ha,
      (shift_uliftClass_iff hC hQ (-1) _).2 hb⟩

end HigherAlgebra.Stable
