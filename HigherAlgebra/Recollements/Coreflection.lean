module

public import HigherAlgebra.Pointed.FiberSequences
public import HigherAlgebra.Quasicategory.ColocalizingEdge
public import HigherAlgebra.Recollements.Reflections
public import HigherToposTheory.Chapter1.WeakContractibility
public import LeanFormalizations.Quasicategories.RightMappingSpaces
import HigherAlgebra.Excision.LoopComparison
import HigherAlgebra.Limits.PullbackCancellation
import HigherAlgebra.Localization.ReflectiveSubcategory
import HigherAlgebra.Pointed.ZeroMorphism
import HigherAlgebra.Quasicategories.LocalizationMorphisms
import HigherAlgebra.Quasicategories.RepresentedMorphisms
import HigherAlgebra.Quasicategory.AdjunctionContractibility
import HigherAlgebra.Quasicategory.ColocalizingSquare
import HigherAlgebra.Quasicategory.FullSubcategory
import HigherAlgebra.Stable.FullSubcategory
import HigherToposTheory.Chapter6.EquivalencePullbackSquares
import HigherToposTheory.Chapter7.ContinuousMapGeometricMorphism
import HigherToposTheory.Chapter7.GeometricMorphismHomotopyDimension
import HigherToposTheory.Chapter7.ProductFiniteLimits

/-!
# The right adjoint of the first inclusion of a pointed recollement

Let the quasicategory `C` be a recollement of the full subcategories on `P₀` and `P₁`, and let
`v : x ⟶ L₁ x` be the unit of the left adjoint `L₁`. If `C` is pointed, then the inclusion of the
full subcategory on `P₀` has a right adjoint `R`, and there are fiber sequences
`R x ⟶ x ⟶ L₁ x`: `IsRecollementWith.exists_rightAdjoint`.

The proof has two parts.

* The mapping spaces from objects of `P₀` to objects of `P₁` are weakly contractible:
  `IsRecollementWith.isWeaklyContractible_rightMappingSpace`. By adjunction, such a space is a
  mapping space out of an object `L₁ x` that is final, hence initial.
* The fiber of `v` at `x` belongs to `P₀`: `IsRecollementWith.prop_left_of_isFiberSequence`. The
  functor `L₁` carries the fiber sequence to a pullback square and inverts `v`, so it carries the
  fiber to a final object.

It follows that composition with the map from the fiber to `x` is an equivalence on mapping spaces
from objects of `P₀`. This is the property of the counit of a right adjoint.
-/

public section

open CategoryTheory MonoidalCategory Opposite
open HigherToposTheory hiding rightMappingSpace
open HigherToposTheory.SliceClassification (homEdge)
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open HigherAlgebra.Pointed (IsFiberSequence)
open HigherAlgebra.Quasicategory (IsColocalizing)
open LeanFormalizations.Quasicategories (IsFinal IsPointed rightMappingSpace)
open scoped Simplicial

universe u

namespace HigherAlgebra.Recollements.IsRecollementWith

variable {C : SSet.{u}} [C.Quasicategory] {P₀ P₁ : ObjectProperty C.HomotopyCategory}
  {L₀ : C ⟶ (fullSubcategory C P₀ : SSet.{u})} {L₁ : C ⟶ (fullSubcategory C P₁ : SSet.{u})}

/-- In a pointed recollement the mapping spaces from the objects of `P₀` to the objects of `P₁` are
weakly contractible. -/
theorem isWeaklyContractible_rightMappingSpace (h : IsRecollementWith L₀ L₁) (hC : IsPointed C)
    {x y : C _⦋0⦌} (hx : P₀ (SSet.HomotopyCategory.mk x)) (hy : P₁ (SSet.HomotopyCategory.mk y)) :
    IsWeaklyContractible (rightMappingSpace x y) := by
  obtain ⟨z, hz⟩ := hC
  have hx' := Pointed.isZero_of_isFinal hz (h.isFinal_of_prop x hx)
  exact (Quasicategory.isWeaklyContractible_rightMappingSpace_iff_of_isQuasicategoryLeftAdjoint
    h.isLeftAdjoint_right x ⟨y, (mem_fullSubcategory_obj_zero P₁ y).2 hy⟩).1
      ((isWeaklyContractible_iff_shared _).2
        (Pointed.isWeaklyContractible_rightMappingSpace_of_isInitial
          (Stable.isZero_of_isZero_fullSubcategory_ι (x := L₁.app _ x) hx').1 _))

/-- The fiber of the unit of `L₁` at an object belongs to `P₀`. -/
theorem prop_left_of_isFiberSequence (h : IsRecollementWith L₀ L₁)
    {v : AdjunctionUnitTransformation L₁ (fullSubcategory C P₁).ι} (hv : v.IsUnit) {x : C _⦋0⦌}
    {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hσ : IsFiberSequence σ)
    (e : squareRightEdge σ = SSet.yonedaEquiv.symm (homEdge v x).edge) :
    P₀ (SSet.HomotopyCategory.mk (σ.app (op ⦋0⦌) (squareShapeVertex 0 0))) := by
  have := h.isClosedUnderIsomorphisms_right
  rw [h.prop_left_iff]
  obtain ⟨_, l, _, _, hs⟩ := Limits.exists_isSquareWithSides σ
  have h₂ := (isPullbackSquare_iff_isEquivalenceEdge_leftCylinderEndpoint_zero _
    ((congrArg (fun k ↦ IsEquivalenceEdge (k ≫ L₁)) e).mpr
      (Localization.isEquivalenceEdge_homEdge_comp_of_isUnit hv x))).1
    (h.isPullbackSquare_comp_right hσ.2)
  have h₃ : IsIso (SSet.HomotopyCategory.homMk (l.map L₁)) :=
    (Quasicategories.Represents.isEquivalenceEdge_iff ⟨l.map L₁, rfl, rfl⟩).1
      (((Quasicategories.yonedaEquiv_symm_edge_map l L₁).trans
        (congrArg (· ≫ L₁) hs.top)) ▸ h₂)
  have h₄ := isFinal_map_of_preservesFiniteLimitDiagrams h.preservesFiniteLimits_right hσ.1.2
  exact h.isLeftAdjoint_right.isFinal_map
    (isFinal_of_iso (asIso (SSet.HomotopyCategory.homMk (l.map L₁))).symm h₄)

/-- The inclusion of the full subcategory on `P₀` in a pointed recollement has a right adjoint `R`.
Its counit `ε` consists of colocalizing edges, and for every object `x` there is a fiber sequence
`R x ⟶ x ⟶ L₁ x` whose maps are the components of `ε` and of the unit `v` of `L₁`. -/
theorem exists_rightAdjoint (h : IsRecollementWith L₀ L₁) (hC : IsPointed C)
    {v : AdjunctionUnitTransformation L₁ (fullSubcategory C P₁).ι} (hv : v.IsUnit) :
    ∃ (R : C ⟶ (fullSubcategory C P₀ : SSet.{u}))
      (ε : SSet.Homotopy (R ≫ (fullSubcategory C P₀).ι) (𝟙 C)),
      IsQuasicategoryLeftAdjoint (fullSubcategory C P₀).ι R ∧
      ∀ x, IsColocalizing P₀ (homEdge ε x) ∧ ∃ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C,
        IsFiberSequence σ ∧ squareTopEdge σ = SSet.yonedaEquiv.symm (homEdge ε x).edge ∧
          squareRightEdge σ = SSet.yonedaEquiv.symm (homEdge v x).edge := by
  have := h.isClosedUnderIsomorphisms_left
  choose σ hσ e using fun x ↦ Pointed.hasFiber_of_admitsPullbacks hC h.admitsPullbacks
    (SSet.yonedaEquiv.symm (homEdge v x).edge)
  have e₀ (x) : (σ x).app (op ⦋0⦌) (squareShapeVertex 1 0) = x :=
    (ConcreteCategory.congr_hom (congr_app (e x) (op ⦋0⦌)) (SSet.stdSimplex.obj₀Equiv.symm 0)).trans
      (Quasicategories.edge_app_zero _)
  have e₁ (x) : (σ x).app (op ⦋0⦌) (squareShapeVertex 1 1) =
      (L₁ ≫ (fullSubcategory C P₁).ι).app (op ⦋0⦌) x :=
    (ConcreteCategory.congr_hom (congr_app (e x) (op ⦋0⦌)) (SSet.stdSimplex.obj₀Equiv.symm 1)).trans
      (Quasicategories.edge_app_one _)
  obtain ⟨R, ε, hR, hε⟩ := Quasicategory.exists_rightAdjoint_of_isPullbackSquare (P := P₀)
    h.admitsPullbacks σ (fun x ↦ (hσ x).2) e₀
    (fun x ↦ h.prop_left_of_isFiberSequence hv (hσ x) (e x))
    (fun x z _ ↦ (isWeaklyContractible_iff_shared _).2
      (Pointed.isWeaklyContractible_rightMappingSpace_of_isFinal z (hσ x).1.2))
    fun x z hz ↦ h.isWeaklyContractible_rightMappingSpace hC hz
      (e₁ x ▸ Quasicategory.prop_fullSubcategory (L₁.app _ x))
  refine ⟨R, ε, hR, fun x ↦ ⟨(hε x).1, ?_⟩⟩
  obtain ⟨τ, hτ, ht, hr, hb⟩ := (hε x).2
  refine ⟨τ, ⟨?_, hτ⟩, ht, hr.trans (e x)⟩
  have : τ.app (op ⦋0⦌) (squareShapeVertex 0 1) = (σ x).app (op ⦋0⦌) (squareShapeVertex 0 1) :=
    ConcreteCategory.congr_hom (congr_app hb (op ⦋0⦌)) (SSet.stdSimplex.obj₀Equiv.symm 0)
  exact this ▸ (hσ x).1

end HigherAlgebra.Recollements.IsRecollementWith
