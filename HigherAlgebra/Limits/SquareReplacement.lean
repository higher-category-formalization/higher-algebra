module

public import HigherAlgebra.Limits.SquareComparison
import HigherToposTheory.Chapter6.SaturatedPushoutSquares
import all HigherToposTheory.Chapter6.SquareShapeCharts
import all HigherAlgebra.Limits.SquareComparison

/-!
# Replacing a square over a fixed cospan or span

For the comparisons in HA 1.4.2.12–14, a cone on the cospan of a square
determines a new square with the same cospan. Its upper-left corner is the
projection of the cone. Dually, a cocone replaces the lower-right corner.
The identities on the base and the vertices are strict, so they transport
zero-object hypotheses without choosing any equivalences.
-/

public section

open CategoryTheory MonoidalCategory Opposite SSet HigherToposTheory
open scoped Simplicial

universe u

namespace HigherAlgebra.Limits

variable {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)

private theorem coneCorner :
    simplicialJoinInl (Δ[0] : SSet.{u}) Λ[2, 2] ≫ horn22LeftConeIsoSquare.hom =
      SSet.const (squareShapeVertex 0 0) := by
  apply (cancel_mono squareIsoNerve.hom).1
  rw [Category.assoc, simplicialJoinInl_horn22LeftConeIsoSquare, SSet.const_comp]
  apply SSet.yonedaEquiv.injective
  apply ComposableArrows.ext₀
  rfl

private theorem coconeCorner :
    simplicialJoinInr (Λ[2, 0] : SSet.{u}) Δ[0] ≫ horn20RightConeIsoSquare.hom =
      SSet.const (squareShapeVertex 1 1) :=
  SaturatedPushoutSquares.inr_horn20RightConeIsoSquare

private theorem coneProjectionOfEq {p : (Λ[2, 2] : SSet.{u}) ⟶ C}
    (l : (simplicialOvercategory p) _⦋0⦌)
    (h : horn22LeftConeIsoSquare.hom ≫ σ = (simplicialOvercategoryVertexEquiv p l).val) :
    (simplicialOvercategoryProjection p).app (op ⦋0⦌) l =
      σ.app (op ⦋0⦌) (squareShapeVertex 0 0) := by
  have e := congrArg SSet.yonedaEquiv
    (simplicialOvercategoryProjection_homEquiv p (SSet.yonedaEquiv.symm l))
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
    ← simplicialOvercategoryVertexEquiv_apply_val, ← h, ← Category.assoc, coneCorner,
    SSet.const_comp, SSet.yonedaEquiv_const] at e
  exact e

/-- The cone of the given square projects to its upper-left vertex. -/
theorem squareCone_projection :
    let q := horn22LeftConeIsoSquare.hom ≫ σ
    let p := simplicialJoinInr Δ[0] _ ≫ q
    let c := (simplicialOvercategoryVertexEquiv p).symm ⟨q, rfl⟩
    (simplicialOvercategoryProjection p).app (op ⦋0⦌) c =
      σ.app (op ⦋0⦌) (squareShapeVertex 0 0) := by
  intro q p c
  exact coneProjectionOfEq σ c (congrArg Subtype.val
    ((simplicialOvercategoryVertexEquiv p).apply_symm_apply ⟨q, rfl⟩)).symm

private theorem coconeProjectionOfEq {p : (Λ[2, 0] : SSet.{u}) ⟶ C}
    (l : (simplicialUndercategory p) _⦋0⦌)
    (h : horn20RightConeIsoSquare.hom ≫ σ = (simplicialUndercategoryVertexEquiv p l).val) :
    (simplicialUndercategoryProjection p).app (op ⦋0⦌) l =
      σ.app (op ⦋0⦌) (squareShapeVertex 1 1) := by
  have e := congrArg SSet.yonedaEquiv
    (simplicialUndercategoryProjection_homEquiv p (SSet.yonedaEquiv.symm l))
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
    ← simplicialUndercategoryVertexEquiv_apply_val, ← h, ← Category.assoc, coconeCorner,
    SSet.const_comp, SSet.yonedaEquiv_const] at e
  exact e

/-- The cocone of the given square projects to its lower-right vertex. -/
theorem squareCocone_projection :
    let q := horn20RightConeIsoSquare.hom ≫ σ
    let p := simplicialJoinInl _ Δ[0] ≫ q
    let c := (simplicialUndercategoryVertexEquiv p).symm ⟨q, rfl⟩
    (simplicialUndercategoryProjection p).app (op ⦋0⦌) c =
      σ.app (op ⦋0⦌) (squareShapeVertex 1 1) := by
  intro q p c
  exact coconeProjectionOfEq σ c (congrArg Subtype.val
    ((simplicialUndercategoryVertexEquiv p).apply_symm_apply ⟨q, rfl⟩)).symm

/-- Replace the upper-left corner by any cone over the same cospan. The cospan
itself and all three of its vertices are unchanged. The new square is a pullback
exactly when the cone is limiting. -/
theorem squareOfCone_spec :
    let p := simplicialJoinInr Δ[0] _ ≫ horn22LeftConeIsoSquare.hom ≫ σ
    ∀ l : (simplicialOvercategory p) _⦋0⦌,
      let τ := horn22LeftConeIsoSquare.inv ≫ (simplicialOvercategoryVertexEquiv p l).val
      (IsInfinityLimit p l ↔ IsPullbackSquare τ) ∧
      simplicialJoinInr Δ[0] _ ≫ horn22LeftConeIsoSquare.hom ≫ τ = p ∧
      τ.app (op ⦋0⦌) (squareShapeVertex 0 0) =
        (simplicialOvercategoryProjection p).app (op ⦋0⦌) l ∧
      τ.app (op ⦋0⦌) (squareShapeVertex 1 0) = σ.app (op ⦋0⦌) (squareShapeVertex 1 0) ∧
      τ.app (op ⦋0⦌) (squareShapeVertex 0 1) = σ.app (op ⦋0⦌) (squareShapeVertex 0 1) ∧
      τ.app (op ⦋0⦌) (squareShapeVertex 1 1) = σ.app (op ⦋0⦌) (squareShapeVertex 1 1) := by
  intro p l τ
  have h : horn22LeftConeIsoSquare.hom ≫ τ = (simplicialOvercategoryVertexEquiv p l).val :=
    Iso.hom_inv_id_assoc _ _
  have base : simplicialJoinInr Δ[0] _ ≫ horn22LeftConeIsoSquare.hom ≫ τ = p := by
    rw [h]
    exact (simplicialOvercategoryVertexEquiv p l).property
  have cospan :
      (LeanFormalizations.Quasicategories.squareConeEquiv C
        (horn22LeftConeIsoSquare.hom ≫ τ)).1 =
      (LeanFormalizations.Quasicategories.squareConeEquiv C
        (horn22LeftConeIsoSquare.hom ≫ σ)).1 := base
  have he := (squareRightEdge τ).symm.trans
    ((congrArg (horn₂₂.ι₀₂ ≫ ·) cospan).trans (squareRightEdge σ))
  refine ⟨?_, base, ?_, ?_, ?_, ?_⟩
  · rw [IsPullbackSquare, h, isInfinityLimit_iff_isLimitDiagram]
  · exact (coneProjectionOfEq τ l h).symm
  · exact ConcreteCategory.congr_hom (congr_app he (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0)
  · have e := ConcreteCategory.congr_hom (congr_app cospan (op ⦋0⦌))
      (horn₂₂.ι₁₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
    exact (squareComparison τ).2.2.1.symm.trans (e.trans (squareComparison σ).2.2.1)
  · exact ConcreteCategory.congr_hom (congr_app he (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 1)

/-- Replace the lower-right corner by any cocone over the same span. The span
itself and all three of its vertices are unchanged. The new square is a pushout
exactly when the cocone is colimiting. -/
theorem squareOfCocone_spec :
    let p := simplicialJoinInl _ Δ[0] ≫ horn20RightConeIsoSquare.hom ≫ σ
    ∀ l : (simplicialUndercategory p) _⦋0⦌,
      let τ := horn20RightConeIsoSquare.inv ≫ (simplicialUndercategoryVertexEquiv p l).val
      (IsInfinityColimit p l ↔ IsPushoutSquare τ) ∧
      simplicialJoinInl _ Δ[0] ≫ horn20RightConeIsoSquare.hom ≫ τ = p ∧
      τ.app (op ⦋0⦌) (squareShapeVertex 1 1) =
        (simplicialUndercategoryProjection p).app (op ⦋0⦌) l ∧
      τ.app (op ⦋0⦌) (squareShapeVertex 1 0) = σ.app (op ⦋0⦌) (squareShapeVertex 1 0) ∧
      τ.app (op ⦋0⦌) (squareShapeVertex 0 1) = σ.app (op ⦋0⦌) (squareShapeVertex 0 1) ∧
      τ.app (op ⦋0⦌) (squareShapeVertex 0 0) = σ.app (op ⦋0⦌) (squareShapeVertex 0 0) := by
  intro p l τ
  have h : horn20RightConeIsoSquare.hom ≫ τ = (simplicialUndercategoryVertexEquiv p l).val :=
    Iso.hom_inv_id_assoc _ _
  have base : simplicialJoinInl _ Δ[0] ≫ horn20RightConeIsoSquare.hom ≫ τ = p := by
    rw [h]
    exact (simplicialUndercategoryVertexEquiv p l).property
  have span := (spanChart τ).trans (base.trans (spanChart σ).symm)
  have he := (squareTopEdge τ).symm.trans
    ((congrArg (horn₂₀.ι₀₁ ≫ ·) span).trans (squareTopEdge σ))
  refine ⟨?_, base, ?_, ?_, ?_, ?_⟩
  · rw [IsPushoutSquare, h, isInfinityColimit_iff_isColimitDiagram]
  · exact (coconeProjectionOfEq τ l h).symm
  · exact ConcreteCategory.congr_hom (congr_app he (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 1)
  · have e := ConcreteCategory.congr_hom (congr_app span (op ⦋0⦌))
      (horn₂₀.ι₀₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))
    exact (squareComparison τ).2.2.2.symm.trans (e.trans (squareComparison σ).2.2.2)
  · exact ConcreteCategory.congr_hom (congr_app he (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0)

end HigherAlgebra.Limits
