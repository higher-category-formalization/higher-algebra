module

public import HigherAlgebra.Pointed.CofiberSequences
public import HigherToposTheory.Chapter4.FiniteColimits
public import HigherToposTheory.Chapter5.ColimitClosure
import HigherAlgebra.Pointed.SuspensionColimits
import HigherAlgebra.Pointed.FiberPullbacks
import HigherToposTheory.Chapter4.PushoutPasting
import HigherToposTheory.Chapter5.StronglySaturatedClasses
import HigherToposTheory.Chapter5.SiftedPresheafGeneration
import HigherToposTheory.Chapter6.InfinityConnectiveFiniteLimits
import HigherToposTheory.Chapter6.LocalMorphismClasses.ShapeHelpers
import all HigherToposTheory.Chapter7.FilteredDiagonalBaseChangeComplete

/-!
# Finite colimit induction by cofiber sequences

In a pointed quasicategory the vertical maps of a pushout have a common
cofiber. Applied to a cofiber sequence this identifies one of the new
cofibers as a suspension. Thus an induction rule recovering the first
term from the other two, together with suspension closure, suffices to
propagate an object property across arbitrary finite colimits.
-/

open CategoryTheory MonoidalCategory Opposite SSet HigherToposTheory
open SSet.HomotopyCategory (mk)
open HigherToposTheory.StronglySaturatedClasses (squareRightEdge isPushoutSquare_braiding_iff)
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open scoped Simplicial

universe u

namespace HigherAlgebra.Pointed

variable {C : SSet.{u}}

private abbrev corner (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (i j : Fin 2) :=
  σ.app (op ⦋0⦌) (squareShapeVertex i j)

private def CofiberTriple (x y z : C _⦋0⦌) : Prop :=
  ∃ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsCofiberSequence σ ∧
    corner σ 0 0 = x ∧ corner σ 1 0 = y ∧ corner σ 1 1 = z

variable [C.Quasicategory] (hC : IsPointed C) (col : AdmitsFiniteColimits C)

-- Attach the transpose of a cofiber square on the right. Its zero vertex
-- is also the zero vertex of the transposed outer rectangle.
include hC col in
private theorem commonCofiber (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (hσ : IsPushoutSquare σ) :
    ∃ t, CofiberTriple (corner σ 1 0) (corner σ 1 1) t ∧
      CofiberTriple (corner σ 0 0) (corner σ 0 1) t := by
  have hp := ((admitsFiniteColimits_iff_hasInitialObject_and_admitsPushouts C).mp col).2
  obtain ⟨τ, hτ, he⟩ := hasCofiber_of_admitsPushouts hC hp (squareRightEdge σ)
  obtain ⟨R, rfl, hr⟩ := FilteredDiagonalBaseChangeComplete.exists_rectangle_of_squares
    σ ((β_ _ _).hom ≫ τ) (by change squareRightEdge σ = _; rw [← he]; rfl)
  have ho := (isPushoutSquare_right_iff_outer_of_left R hσ).mp
    (hr.symm ▸ (isPushoutSquare_braiding_iff τ).mpr hτ.2)
  have e : (β_ _ _).hom ≫ rightSquareInclusion ≫ R = τ := by
    rw [hr, SymmetricCategory.symmetry_assoc]
  rw [← e] at hτ
  exact ⟨_, ⟨_, hτ, rfl, rfl, rfl⟩,
    ⟨(β_ _ _).hom ≫ outerSquareInclusion ≫ R,
      ⟨hτ.1, (isPushoutSquare_braiding_iff _).mpr ho⟩, rfl, rfl, rfl⟩⟩

variable (P : ObjectProperty C.HomotopyCategory)
  (hsusp : ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsCofiberSequence σ →
    IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)) →
    P (mk (σ.app (op ⦋0⦌) (squareShapeVertex 0 0))) →
    P (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 1))))
  (hfirst : ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsCofiberSequence σ →
    P (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 0))) →
    P (mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 1))) →
    P (mk (σ.app (op ⦋0⦌) (squareShapeVertex 0 0))))

include hC col hsusp

-- For x → y → z the common cofiber of y → z and x → 0 is a suspension of x.
private theorem nextCofiber {x y z : C _⦋0⦌}
    (h : CofiberTriple x y z) (hx : P (mk x)) : ∃ t, CofiberTriple y z t ∧ P (mk t) := by
  obtain ⟨σ, hσ, rfl, rfl, rfl⟩ := h
  obtain ⟨t, h', ρ, hρ, he, hz, ht⟩ := commonCofiber hC col σ hσ.2
  refine ⟨t, h', ?_⟩
  rw [← ht]
  apply hsusp ρ hρ
  · change IsZero C (corner ρ 1 0)
    rw [hz]
    exact hσ.1
  · change P (mk (corner ρ 0 0))
    rwa [he]

include hfirst

private theorem cofiberMiddle {x y z : C _⦋0⦌}
    (h : CofiberTriple x y z) (hx : P (mk x)) (hz : P (mk z)) : P (mk y) := by
  obtain ⟨_, ⟨σ, hσ, rfl, rfl, rfl⟩, ht⟩ := nextCofiber hC col P hsusp h hx
  exact hfirst σ hσ hz ht

private theorem cofiberLast {x y z : C _⦋0⦌}
    (h : CofiberTriple x y z) (hx : P (mk x)) (hy : P (mk y)) : P (mk z) := by
  obtain ⟨_, h', ht⟩ := nextCofiber hC col P hsusp h hx
  exact cofiberMiddle hC col P hsusp hfirst h' hy ht

private theorem pushoutInduction (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (hσ : IsPushoutSquare σ)
    (hx : P (mk (corner σ 0 0))) (hy : P (mk (corner σ 1 0)))
    (hz : P (mk (corner σ 0 1))) : P (mk (corner σ 1 1)) := by
  obtain ⟨_, hr, hl⟩ := commonCofiber hC col σ hσ
  exact cofiberMiddle hC col P hsusp hfirst hr hy (cofiberLast hC col P hsusp hfirst hl hx hz)

private theorem spanInduction : StableUnderColimitsOfShape P (Λ[2, 0] : SSet.{u}) := by
  refine stableUnderColimitsOfShape_iff.mpr ?_
  intro q hq hk
  obtain ⟨σ, rfl⟩ : ∃ σ, horn20RightConeIsoSquare.hom ≫ σ = q :=
    ⟨horn20RightConeIsoSquare.inv ≫ q, Iso.hom_inv_id_assoc _ _⟩
  change P (mk (σ.app (op ⦋0⦌) (horn20RightConeIsoSquare.hom.app (op ⦋0⦌)
    (simplicialRightConeVertex (Λ[2, 0] : SSet.{u})))))
  rw [LocalMorphismClasses.horn20RightConeIsoSquare_vertex]
  have leg (f : (Δ[1] : SSet.{u}) ⟶ Λ[2, 0]) (i : Fin 2) :
      P (mk (((f ≫ simplicialJoinInl _ _ ≫ horn20RightConeIsoSquare.hom) ≫ σ).app
        (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i))) :=
    hk (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i))
  have top := leg horn₂₀.ι₀₁
  have left := leg horn₂₀.ι₀₂
  rw [LocalMorphismClasses.horn20_base_edges.1] at top
  rw [LocalMorphismClasses.horn20_base_edges.2] at left
  exact pushoutInduction hC col P hsusp hfirst σ hq (top 0) (top 1) (left 1)

variable [P.IsClosedUnderIsomorphisms] (hzero : ∀ x, IsZero C x → P (mk x))
include hzero

/-- A property closed under suspension and recovery of the first term of
a cofiber sequence is stable under finite colimits if it contains zero. -/
public theorem stableUnderColimitsOfShape_of_cofiber_induction
    (K : SSet.{u}) [K.Finite] : StableUnderColimitsOfShape P K :=
  stableUnderColimitsOfShape_of_finite col P (fun e => P.prop_of_iso e)
    (fun x hx => hzero x (isZero_of_isInitial hC hx))
    (spanInduction hC col P hsusp hfirst) K

/-- Check the property on any family of finite-colimit generators. -/
public theorem forall_of_colimitGenerated_of_cofiber_induction
    {A : SSet.{u}} {j : A ⟶ C} (gen : IsColimitGenerated (fun K => K.Finite) j)
    (hj : ∀ a, P (mk (j.app (op ⦋0⦌) a))) : ∀ x, P x :=
  gen P hj fun K _hK =>
    stableUnderColimitsOfShape_of_cofiber_induction hC col P hsusp hfirst hzero K

end HigherAlgebra.Pointed
