module

public import HigherAlgebra.Pointed.CofiberSequences
public import HigherAlgebra.Pointed.FiberSequences
public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import HigherAlgebra.Limits.PullbackCancellation
import HigherAlgebra.Limits.SquareInvariance
import HigherAlgebra.Pointed.FiberPullbacks
import HigherAlgebra.Pointed.ZeroObjects
import HigherToposTheory.Chapter6.PullbackSquareProducts
import HigherToposTheory.Chapter6.TopologicalLocalizations.DiscreteSheafTest
import LeanFormalizations.Quasicategories.FibrationDuality

/-!
# Coproducts with a suspension

Let `C` be a quasicategory in which every arrow has a cofiber. If every object of the homotopy
category is isomorphic to a suspension, then the homotopy category has binary coproducts. The
coproduct of `Y` with a suspension of `X` is the cofiber of the zero map `X ⟶ Y`. The proof is given
for fibers and loop objects: the pullback square of the zero map splits off the square of the loop
object, and the other part is a pullback square over a zero object.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherToposTheory
open HigherAlgebra.Limits
open LeanFormalizations.Quasicategories (IsZero exists_edge_of_homotopyCategory_hom)
open scoped Simplicial

universe u

namespace HigherAlgebra.Pointed

variable {C : SSet.{u}} [C.Quasicategory]

/-- Let `ρ` be a pullback square with zero objects at 10 and 01. If every arrow has a fiber, then
the vertex 00 of `ρ` has a product with every object, in the homotopy category. -/
theorem hasLimit_pair_of_loopSquare (hC : ∀ f : (Δ[1] : SSet.{u}) ⟶ C, HasFiber f)
    {ρ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hρ : IsPullbackSquare ρ)
    (h₁₀ : IsZero C (ρ.app (op ⦋0⦌) (squareShapeVertex 1 0)))
    (h₀₁ : IsZero C (ρ.app (op ⦋0⦌) (squareShapeVertex 0 1))) (Y : C _⦋0⦌) :
    HasLimit (pair (SSet.HomotopyCategory.mk (ρ.app (op ⦋0⦌) (squareShapeVertex 0 0)))
      (SSet.HomotopyCategory.mk Y)) := by
  obtain ⟨az, ac, ze, ce, hs⟩ := exists_isSquareWithSides ρ
  obtain ⟨e, he₁, he₀⟩ := h₀₁.2.exists_hom Y
  let bc : SSet.Edge Y (ρ.app (op ⦋0⦌) (squareShapeVertex 0 1)) := .mk e he₁ he₀
  obtain ⟨be, hbe⟩ := exists_edge_of_homotopyCategory_hom
    (SSet.HomotopyCategory.homMk bc ≫ SSet.HomotopyCategory.homMk ce)
  obtain ⟨x, xa, xb, σ, hσ, hσ'⟩ := exists_isPullbackSquare_of_paste hρ hs hbe.symm
    ((hC _).exists_isPullbackSquare h₁₀ ze)
  obtain ⟨h⟩ := hσ.nonempty_isLimit_binaryFan hσ' h₀₁.2
  exact ⟨_, h⟩

/-- If every arrow has a fiber and every object of the homotopy category is isomorphic to a loop
object, then the homotopy category has binary products. -/
theorem hasBinaryProducts_of_loops (hC : ∀ f : (Δ[1] : SSet.{u}) ⟶ C, HasFiber f)
    (h : ∀ Y : C _⦋0⦌, ∃ ρ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsPullbackSquare ρ ∧
      IsZero C (ρ.app (op ⦋0⦌) (squareShapeVertex 1 0)) ∧
      IsZero C (ρ.app (op ⦋0⦌) (squareShapeVertex 0 1)) ∧
      Nonempty (SSet.HomotopyCategory.mk (ρ.app (op ⦋0⦌) (squareShapeVertex 0 0)) ≅
        SSet.HomotopyCategory.mk Y)) : HasBinaryProducts C.HomotopyCategory := by
  have key (X Y : C.HomotopyCategory) : HasLimit (pair X Y) := by
    induction X using SSet.HomotopyCategory.rec with | _ X
    induction Y using SSet.HomotopyCategory.rec with | _ Y
    obtain ⟨ρ, hρ, h₁₀, h₀₁, ⟨i⟩⟩ := h X
    have := hasLimit_pair_of_loopSquare hC hρ h₁₀ h₀₁ Y
    let e : pair (SSet.HomotopyCategory.mk (ρ.app (op ⦋0⦌) (squareShapeVertex 0 0)))
        (SSet.HomotopyCategory.mk Y) ≅ pair (SSet.HomotopyCategory.mk X)
          (SSet.HomotopyCategory.mk Y) := mapPairIso i (Iso.refl _)
    exact hasLimit_of_iso e
  exact hasBinaryProducts_of_hasLimit_pair _

/-- If every arrow has a cofiber and every object of the homotopy category is isomorphic to a
suspension, then the homotopy category has binary coproducts. -/
theorem hasBinaryCoproducts_of_suspensions (hC : ∀ f : (Δ[1] : SSet.{u}) ⟶ C, HasCofiber f)
    (h : ∀ Y : C _⦋0⦌, ∃ ρ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsPushoutSquare ρ ∧
      IsZero C (ρ.app (op ⦋0⦌) (squareShapeVertex 1 0)) ∧
      IsZero C (ρ.app (op ⦋0⦌) (squareShapeVertex 0 1)) ∧
      Nonempty (SSet.HomotopyCategory.mk (ρ.app (op ⦋0⦌) (squareShapeVertex 1 1)) ≅
        SSet.HomotopyCategory.mk Y)) : HasBinaryCoproducts C.HomotopyCategory := by
  let : C.op.Quasicategory := quasicategory_op
  have : HasBinaryProducts C.op.HomotopyCategory := by
    refine hasBinaryProducts_of_loops (fun f => ?_) fun Y => ?_
    · obtain ⟨f, rfl⟩ := oppositeEdge_surjective f
      obtain ⟨σ, hσ, rfl⟩ := hC f
      exact ⟨oppositeSquare σ, (isFiberSequence_oppositeSquare_iff σ).2 hσ,
        squareRightEdge_oppositeSquare σ⟩
    · obtain ⟨Y, rfl⟩ := SSet.opObjEquiv.symm.surjective Y
      obtain ⟨ρ, hρ, h₁₀, h₀₁, ⟨i⟩⟩ := h Y
      exact ⟨oppositeSquare ρ, (isPullbackSquare_oppositeSquare_iff ρ).2 hρ,
        (isZero_op_iff _).2 h₁₀, (isZero_op_iff _).2 h₀₁,
          ⟨((opToOpHomotopy C).mapIso i.op).symm⟩⟩
  have : HasBinaryProducts C.HomotopyCategoryᵒᵖ :=
    Adjunction.hasLimitsOfShape_of_equivalence (opHomotopyEquiv C).inverse
  have : HasLimitsOfShape (Discrete WalkingPair)ᵒᵖ C.HomotopyCategoryᵒᵖ :=
    hasLimitsOfShape_of_equivalence (Discrete.opposite WalkingPair).symm
  exact hasColimitsOfShape_of_hasLimitsOfShape_op

end HigherAlgebra.Pointed
