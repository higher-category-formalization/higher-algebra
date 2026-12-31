module

public import HigherToposTheory.Chapter7.PullbackSquareFibres
public import LeanFormalizations.Quasicategories.SimplicialSquareGluing
import HigherAlgebra.Limits.SquareSimplices

/-!
# The diagonal of a square with given sides

A square `Δ[1] ⊗ Δ[1] ⟶ C` consists of two triangles whose common long edge is the diagonal. For a
square with given sides we describe the diagonal as a composite of the sides
(`exists_diagonal_of_isSquareWithSides`).
-/

public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory Opposite SSet
open HigherToposTheory (IsSquareWithSides)
open LeanFormalizations.Quasicategories.SimplicialSquareGluing
open scoped Simplicial

universe u

namespace HigherAlgebra.Limits

variable {C : SSet.{u}}

/-- The sides of the triangle through the vertex `(1, 0)`. -/
private theorem δ_triangle10 (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    stdSimplex.δ 2 ≫ triangle10 ≫ σ =
        lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ σ ∧
      stdSimplex.δ 0 ≫ triangle10 ≫ σ =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ σ := by
  constructor <;> rw [← Category.assoc] <;> refine congrArg (· ≫ σ) ?_ <;>
    apply CartesianMonoidalCategory.hom_ext <;>
    simp only [triangle10, Category.assoc, lift_fst, lift_snd] <;> decide

/-- The sides of the triangle through the vertex `(0, 1)`. -/
private theorem δ_triangle01 (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    stdSimplex.δ 2 ≫ triangle01 ≫ σ =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ σ ∧
      stdSimplex.δ 0 ≫ triangle01 ≫ σ =
        lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ σ := by
  constructor <;> rw [← Category.assoc] <;> refine congrArg (· ≫ σ) ?_ <;>
    apply CartesianMonoidalCategory.hom_ext <;>
    simp only [triangle01, Category.assoc, lift_fst, lift_snd] <;> decide

/-- The diagonal of a square with given sides is a composite of the sides in both ways. -/
theorem exists_diagonal_of_isSquareWithSides {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    {x y y' w : C _⦋0⦌} {a : Edge x y} {b : Edge x y'} {d : Edge y w} {e : Edge y' w}
    (h : IsSquareWithSides σ a b d e) :
    ∃ c : Edge x w, Nonempty (Edge.CompStruct a d c) ∧ Nonempty (Edge.CompStruct b e c) ∧
      SSet.yonedaEquiv.symm c.edge = diagonal ≫ σ := by
  obtain ⟨a', d', c, b', e', s, t, hs, ht⟩ := exists_compStruct_of_square σ
  have ha : a.edge = a'.edge := SSet.yonedaEquiv.symm.injective
    (h.left.trans ((δ_triangle10 σ).1.symm.trans (by rw [hs, s.δ_two_yonedaEquiv_symm])))
  have hd : d.edge = d'.edge := SSet.yonedaEquiv.symm.injective
    (h.bottom.trans ((δ_triangle10 σ).2.symm.trans (by rw [hs, s.δ_zero_yonedaEquiv_symm])))
  have hb : b.edge = b'.edge := SSet.yonedaEquiv.symm.injective
    (h.top.trans ((δ_triangle01 σ).1.symm.trans (by rw [ht, t.δ_two_yonedaEquiv_symm])))
  have he : e.edge = e'.edge := SSet.yonedaEquiv.symm.injective
    (h.right.trans ((δ_triangle01 σ).2.symm.trans (by rw [ht, t.δ_zero_yonedaEquiv_symm])))
  obtain rfl := a.src_eq.symm.trans ((congrArg _ ha).trans a'.src_eq)
  obtain rfl := a.tgt_eq.symm.trans ((congrArg _ ha).trans a'.tgt_eq)
  obtain rfl := b.tgt_eq.symm.trans ((congrArg _ hb).trans b'.tgt_eq)
  obtain rfl := d.tgt_eq.symm.trans ((congrArg _ hd).trans d'.tgt_eq)
  obtain rfl := Edge.ext ha
  obtain rfl := Edge.ext hb
  obtain rfl := Edge.ext hd
  obtain rfl := Edge.ext he
  refine ⟨c, ⟨s⟩, ⟨t⟩, ?_⟩
  rw [← s.δ_one_yonedaEquiv_symm, ← hs, ← Category.assoc, δ₁_triangle10]

end HigherAlgebra.Limits
