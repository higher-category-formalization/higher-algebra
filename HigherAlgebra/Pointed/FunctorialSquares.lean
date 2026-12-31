module

public import HigherAlgebra.Limits.SquareFamilies
public import HigherAlgebra.Pointed.FiberSequences
import HigherAlgebra.Pointed.CofiberChoices
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.Quasicategories.OppositeSections

/-!
# Functorial fiber and cofiber squares

Let `C` be a pointed quasicategory in which every arrow has a cofiber. A choice of cofiber squares
can be made functorial: there is a functor from arrows to squares that is a strict section of the
top edge and whose values are cofiber sequences. The dual statement gives a functor whose values are
fiber sequences and that is a strict section of the right edge.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open HigherAlgebra.Limits
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (IsPointed)
open SSet (functionSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HigherAlgebra.Pointed

variable {C : SSet.{u}} [C.Quasicategory]

/-- If every arrow of a pointed quasicategory has a cofiber, then there is a functor that sends an
arrow to a cofiber sequence with this arrow as its top edge. -/
theorem exists_functorial_cofiberSequence (hC : IsPointed C)
    (h : ∀ f : (Δ[1] : SSet.{u}) ⟶ C, HasCofiber f) :
    ∃ Φ : (ihom (Δ[1] : SSet.{u})).obj C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C,
      Φ ≫ (pre SSet.ι₀).app C = 𝟙 _ ∧
        ∀ x, IsCofiberSequence ((functionSpaceVertexEquiv _ C).symm (Φ.app (op ⦋0⦌) x)) := by
  have ht := trivialKanFibrations_topEdge hC h
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at ht
  have := ht (⊥ : ((ihom (Δ[1] : SSet.{u})).obj C).Subcomplex).ι inferInstance
  have sq : CommSq (SSet.Subcomplex.isInitialBot.to _) (SSet.Subcomplex.ι ⊥) (topEdge C) (𝟙 _) :=
    ⟨SSet.Subcomplex.isInitialBot.hom_ext _ _⟩
  have hs : sq.lift ≫ topEdge C = 𝟙 _ := sq.fac_right
  generalize sq.lift = s at hs
  exact ⟨s ≫ (cofiberSequences C).ι, (Category.assoc _ _ _).trans hs,
    fun x => (mem_fullSubcategory_obj_zero _ _).1 (s.app (op ⦋0⦌) x).2⟩

/-- If every arrow of a pointed quasicategory has a fiber, then there is a functor that sends an
arrow to a fiber sequence with this arrow as its right edge. -/
theorem exists_functorial_fiberSequence (hC : IsPointed C)
    (h : ∀ f : (Δ[1] : SSet.{u}) ⟶ C, HasFiber f) :
    ∃ Φ : (ihom (Δ[1] : SSet.{u})).obj C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C,
      Φ ≫ rightEdge C = 𝟙 _ ∧
        ∀ x, IsFiberSequence ((functionSpaceVertexEquiv _ C).symm (Φ.app (op ⦋0⦌) x)) := by
  have : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  obtain ⟨z, hz⟩ := hC
  obtain ⟨Φ, hΦ, hΦ'⟩ := exists_functorial_cofiberSequence (C := C.op)
    ⟨_, (isZero_op_iff z).2 hz⟩ fun g => by
      obtain ⟨f, rfl⟩ := oppositeEdge_surjective g
      obtain ⟨σ, hσ, rfl⟩ := h f
      exact ⟨oppositeSquare σ, (isCofiberSequence_oppositeSquare_iff σ).2 hσ,
        squareTopEdge_oppositeSquare σ⟩
  obtain ⟨Ψ, hΨ, hΨ'⟩ := Quasicategories.exists_section_of_opposite
    (bX := β_ (Δ[1] : SSet.{u}) Δ[1] ≪≫ squareOpIso.symm)
    (bY := (SSet.stdSimplex.opIso ⦋1⦌).symm)
    (i := CartesianMonoidalCategory.lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _))
    (j := SSet.ι₀) (SSet.yonedaEquiv.injective rfl) hΦ
  refine ⟨Ψ, hΨ, fun x => ?_⟩
  obtain ⟨y, hy⟩ := hΨ' x
  refine (isCofiberSequence_oppositeSquare_iff _).1 ?_
  have : oppositeSquare ((functionSpaceVertexEquiv _ C).symm (Ψ.app (op ⦋0⦌) x)) =
      (functionSpaceVertexEquiv _ C.op).symm (Φ.app (op ⦋0⦌) y) :=
    (Category.assoc _ _ _).symm.trans hy
  rw [this]
  exact hΦ' y

end HigherAlgebra.Pointed
