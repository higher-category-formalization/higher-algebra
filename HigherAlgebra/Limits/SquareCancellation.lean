module

public import HigherToposTheory.Chapter7.PullbackSquareFibres
import HigherAlgebra.Limits.PullbackCancellation

/-!
# Pullback squares with a prescribed side

This file states the cancellation of pullback squares in terms of the sides of the squares. Every
object of the new square is an object of the two given squares.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite HigherToposTheory
open SSet (Edge)
open SSet.HomotopyCategory (homMk homMk_comp_homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Limits

variable {C : SSet.{u}} [C.Quasicategory]

/-- Let `R` be a pullback square with the sides `y ⟶ z ⟶ e` and `y ⟶ c ⟶ e`, and let `O` be a
square with the sides `x ⟶ z ⟶ e` and `x ⟶ b ⟶ e`. If `b ⟶ e` is the composite of `b ⟶ c` and
`c ⟶ e`, then there are a lift `x ⟶ y` of `x ⟶ z` and a square with the sides `x ⟶ y ⟶ c` and
`x ⟶ b ⟶ c`. The new square is a pullback square exactly when `O` is one. -/
theorem exists_isSquareWithSides_of_paste
    {O R : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} {x b c y z e : C _⦋0⦌}
    {xz : Edge x z} {xb : Edge x b} {ze : Edge z e} {be : Edge b e}
    {yz : Edge y z} {yc : Edge y c} {ce : Edge c e} {bc : Edge b c}
    (hO : IsSquareWithSides O xz xb ze be) (hR : IsSquareWithSides R yz yc ze ce)
    (hR' : IsPullbackSquare R) (h : homMk bc ≫ homMk ce = homMk be) :
    ∃ (xy : Edge x y) (L : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C), IsSquareWithSides L xy xb yc bc ∧
      homMk xy ≫ homMk yz = homMk xz ∧ (IsPullbackSquare L ↔ IsPullbackSquare O) := by
  obtain ⟨P, h₁, h₂, h₃, h₄, h₅⟩ := exists_prism_of_isPullbackSquare hO hR hR' h
  let j : (Δ[2] : SSet.{u}) ⟶ Δ[2] ⊗ Δ[1] :=
    lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))
  have hj {i : Fin 3} {f : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (Δ[2] : SSet.{u}) ⊗ Δ[1]}
      (hf : f = SSet.stdSimplex.δ i ⊗ₘ 𝟙 _) :
      SSet.stdSimplex.δ i ≫ j ≫ P =
        lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ f ≫ P := by
    subst hf
    rw [← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ P) ?_
    apply CartesianMonoidalCategory.hom_ext <;> simp [j]
  obtain ⟨T, hT⟩ := SSet.yonedaEquiv.symm.surjective (j ≫ P)
  have h₀ : C.δ 0 T = yz.edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.stdSimplex.δ_comp_yonedaEquiv_symm, hT, hj (f := rightSquareInclusion) rfl, h₁,
      hR.left]
  have h₁' : C.δ 1 T = xz.edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.stdSimplex.δ_comp_yonedaEquiv_symm, hT, hj (f := outerSquareInclusion) rfl, h₂,
      hO.left]
  let xy : Edge x y := .mk (C.δ 2 T)
    ((SSet.δ_comp_δ_apply (n := 0) (i := 1) (j := 1) (by decide) T).trans
      ((congrArg (C.δ 1) h₁').trans xz.src_eq))
    ((SSet.δ_comp_δ_apply (n := 0) (i := 0) (j := 1) (by decide) T).trans
      ((congrArg (C.δ 1) h₀).trans yz.src_eq))
  refine ⟨xy, leftSquareInclusion ≫ P, ⟨?_, ?_, h₄.symm, h₅.symm⟩,
    homMk_comp_homMk (Edge.CompStruct.mk T rfl h₀ h₁'), h₃⟩
  · exact (SSet.stdSimplex.δ_comp_yonedaEquiv_symm _ _).symm.trans
      ((congrArg _ hT).trans (hj (f := leftSquareInclusion) rfl))
  · rw [hO.top, ← h₂, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ P) ?_
    apply CartesianMonoidalCategory.hom_ext
    · simp only [leftSquareInclusion, outerSquareInclusion, lift_map, lift_fst, SSet.const_comp]
      exact congrArg SSet.const (SSet.stdSimplex.obj₀Equiv.injective rfl)
    · simp [leftSquareInclusion, outerSquareInclusion]

end HigherAlgebra.Limits
