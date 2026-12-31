module

public import HigherAlgebra.Recollements.Reflections
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
import HigherAlgebra.Limits.JointReflection
import HigherAlgebra.Localization.ReflectiveSubcategory
import HigherAlgebra.Quasicategories.LocalizationMorphisms
import HigherAlgebra.Quasicategories.RepresentedMorphisms
import HigherAlgebra.Quasicategory.FullSubcategory
import HigherToposTheory.Chapter6.EquivalencePullbackSquares

/-!
# Fracture squares of a recollement

Let the quasicategory `C` be a recollement of the full subcategories on `P₀` and `P₁`, with left
adjoints `L₀` and `L₁` of the inclusions, and let `u` and `v` be the units of the two adjunctions.
For every object `x` the square

```
x ------> L₁ x
|           |
v           v
L₀ x ---> L₀ (L₁ x)
```

is a pullback square: `IsRecollementWith.isPullbackSquare_fractureSquare`. Its top edge is the
component of `v` at `x`, and its vertical edges are the components of `u`.

The proof uses a criterion for general squares: `IsRecollementWith.isPullbackSquare_of_comp`. A
square is a pullback square if `L₀` inverts its vertical edges and `L₁` inverts its horizontal
edges. The functors `L₀` and `L₁` carry the square to pullback squares because two opposite edges of
the image are equivalences. They preserve pullbacks and detect equivalences together, so they
detect pullback squares together.
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.IntervalCorrespondence (intervalEdge)
open HigherToposTheory.SliceClassification (homEdge)
open HigherToposTheory.StronglySaturatedClasses
  (squareTopEdge squareRightEdge squareLeftEdge squareBottomEdge)
open scoped Simplicial

universe u

namespace HigherAlgebra.Recollements

variable {C : SSet.{u}} [C.Quasicategory] {P₀ P₁ : ObjectProperty C.HomotopyCategory}
  {L₀ : C ⟶ (fullSubcategory C P₀ : SSet.{u})} {L₁ : C ⟶ (fullSubcategory C P₁ : SSet.{u})}

/-- A square in a recollement is a pullback square if `L₀` carries its left and right edges to
equivalences and `L₁` carries its top and bottom edges to equivalences. -/
theorem IsRecollementWith.isPullbackSquare_of_comp (h : IsRecollementWith L₀ L₁)
    {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hl : IsEquivalenceEdge (squareLeftEdge σ ≫ L₀))
    (hr : IsEquivalenceEdge (squareRightEdge σ ≫ L₀))
    (ht : IsEquivalenceEdge (squareTopEdge σ ≫ L₁))
    (hb : IsEquivalenceEdge (squareBottomEdge σ ≫ L₁)) : IsPullbackSquare σ := by
  have h₀ : IsPullbackSquare (σ ≫ L₀) :=
    isPullbackSquare_of_isEquivalenceEdge_leftCylinderEndpoint _ hl hr
  have h₁ : IsPullbackSquare (σ ≫ L₁) := isPullbackSquare_of_isEquivalenceEdge_ι _ ht hb
  let F (b : Bool) : C ⟶ C :=
    cond b (L₁ ≫ (fullSubcategory C P₁).ι) (L₀ ≫ (fullSubcategory C P₀).ι)
  have : (Λ[2, 2] : SSet.{u}).Finite := SSet.finite_of_mono (SSet.horn.{u} 2 2).ι
  obtain ⟨l, hl, hl'⟩ := h.admitsPullbacks
    (simplicialLeftConeDiagram.app Λ[2, 2] ≫ horn22LeftConeIsoSquare.hom ≫ σ)
  refine Limits.isLimitDiagram_of_jointlyReflectsEquivalences F (fun f hf ↦ ?_) hl.symm hl' ?_ ?_
  · refine h.isEquivalenceEdge_of_comp f ?_ ?_
    · exact (isEquivalenceEdge_comp_iff_of_isFullyFaithful
        (isFullyFaithful_fullSubcategory_ι _) _).1 (hf false)
    · exact (isEquivalenceEdge_comp_iff_of_isFullyFaithful
        (isFullyFaithful_fullSubcategory_ι _) _).1 (hf true)
  · rintro (_ | _)
    · exact (preservesFiniteLimitDiagrams_comp_ι_iff_of_reflective
        h.isLeftAdjoint_left).2 h.preservesFiniteLimits_left Λ[2, 2] _ hl'
    · exact (preservesFiniteLimitDiagrams_comp_ι_iff_of_reflective
        h.isLeftAdjoint_right).2 h.preservesFiniteLimits_right Λ[2, 2] _ hl'
  · rintro (_ | _)
    · have := h.isLeftAdjoint_left.isLimitDiagram_comp _ h₀
      simpa only [F, Bool.cond_false, Category.assoc] using this
    · have := h.isLeftAdjoint_right.isLimitDiagram_comp _ h₁
      simpa only [F, Bool.cond_true, Category.assoc] using this

section

variable (u : AdjunctionUnitTransformation L₀ (fullSubcategory C P₀).ι)
  (v : AdjunctionUnitTransformation L₁ (fullSubcategory C P₁).ι) (x : C _⦋0⦌)

/-- The *fracture square* of an object `x`. It is the naturality square of the unit `u` of `L₀` at
the component of the unit `v` of `L₁` at `x`. -/
def fractureSquare : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C :=
  ((intervalEdge x ≫ v.h) ▷ (Δ[1] : SSet.{u})) ≫ u.h

omit [C.Quasicategory] in
/-- The top edge of the fracture square is the unit of `L₁`. -/
theorem squareTopEdge_fractureSquare :
    squareTopEdge (fractureSquare u v x) = SSet.yonedaEquiv.symm (homEdge v x).edge :=
  (congrArg ((intervalEdge x ≫ v.h) ≫ ·) u.h₀).trans (SliceClassification.homEdge_yoneda v x).symm

omit [C.Quasicategory] in
/-- The left edge of the fracture square is the unit of `L₀` at `x`. -/
theorem squareLeftEdge_fractureSquare :
    squareLeftEdge (fractureSquare u v x) = SSet.yonedaEquiv.symm (homEdge u x).edge := by
  have h : (intervalEdge x ≫ v.h).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) = x := by
    rw [← SliceClassification.homEdge_yoneda, Quasicategories.edge_app_zero]
    rfl
  rw [SliceClassification.homEdge_yoneda, squareLeftEdge, fractureSquare, ← Category.assoc,
    lift_whiskerRight, SSet.const_comp, h]

omit [C.Quasicategory] in
/-- The right edge of the fracture square is the unit of `L₀` at `L₁ x`. -/
theorem squareRightEdge_fractureSquare :
    squareRightEdge (fractureSquare u v x) = SSet.yonedaEquiv.symm
      (homEdge u ((L₁ ≫ (fullSubcategory C P₁).ι).app (op ⦋0⦌) x)).edge := by
  have h : (intervalEdge x ≫ v.h).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) =
      (L₁ ≫ (fullSubcategory C P₁).ι).app (op ⦋0⦌) x := by
    rw [← SliceClassification.homEdge_yoneda, Quasicategories.edge_app_one]
  rw [SliceClassification.homEdge_yoneda, squareRightEdge, fractureSquare, ← Category.assoc,
    lift_whiskerRight, SSet.const_comp, h]

omit [C.Quasicategory] in
/-- The bottom edge of the fracture square is the image under `L₀` of the unit of `L₁`. -/
theorem squareBottomEdge_fractureSquare :
    squareBottomEdge (fractureSquare u v x) =
      SSet.yonedaEquiv.symm (homEdge v x).edge ≫ L₀ ≫ (fullSubcategory C P₀).ι := by
  rw [SliceClassification.homEdge_yoneda]
  exact congrArg ((intervalEdge x ≫ v.h) ≫ ·) u.h₁

end

/-- The fracture square of an object of a recollement is a pullback square. -/
theorem IsRecollementWith.isPullbackSquare_fractureSquare (h : IsRecollementWith L₀ L₁)
    {u : AdjunctionUnitTransformation L₀ (fullSubcategory C P₀).ι} (hu : u.IsUnit)
    {v : AdjunctionUnitTransformation L₁ (fullSubcategory C P₁).ι} (hv : v.IsUnit) (x : C _⦋0⦌) :
    IsPullbackSquare (fractureSquare u v x) := by
  have := h.isClosedUnderIsomorphisms_left
  have := h.isClosedUnderIsomorphisms_right
  refine h.isPullbackSquare_of_comp ?_ ?_ ?_ ?_
  · rw [squareLeftEdge_fractureSquare]
    exact Localization.isEquivalenceEdge_homEdge_comp_of_isUnit hu x
  · rw [squareRightEdge_fractureSquare]
    exact Localization.isEquivalenceEdge_homEdge_comp_of_isUnit hu _
  · rw [squareTopEdge_fractureSquare]
    exact Localization.isEquivalenceEdge_homEdge_comp_of_isUnit hv x
  · rw [squareBottomEdge_fractureSquare,
      ← Quasicategories.yonedaEquiv_symm_edge_map]
    exact Localization.isEquivalenceEdge_comp_of_isFinal L₁ _
      (h.isFinal_of_prop _ (Quasicategory.prop_fullSubcategory (L₀.app _ x)))
      (h.isFinal_of_prop _ (Quasicategory.prop_fullSubcategory (L₀.app _ _)))

end HigherAlgebra.Recollements
