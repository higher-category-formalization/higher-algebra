module

public import HASpec.Ch04.S04.S02.I007
import HigherToposTheory.Chapter3.CovariantMappingSimplexApproximation

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration)
open scoped CategoryTheory.Join CategoryTheory.Prod Simplicial

universe u

namespace HABook

set_option backward.isDefEq.respectTransparency false in
private theorem exists_pointwiseCocartesianCylinder {K C O : SSet.{u}} {q : C ⟶ O}
    (hq : IsCocartesianFibration q) (a : K ⟶ C) (b : K ⊗ (Δ[1] : SSet.{u}) ⟶ O)
    (h : ι₀ ≫ b = a ≫ q) :
    ∃ H : K ⊗ (Δ[1] : SSet.{u}) ⟶ C, ι₀ ≫ H = a ∧ H ≫ q = b ∧
      ∀ x : K _⦋0⦌, IsCocartesianEdge q (lift (SSet.const x) (𝟙 Δ[1]) ≫ H) := by
  let σ : (Δ[1] : SSet.{u}) ⊗ K ≅ K ⊗ (Δ[1] : SSet.{u}) :=
    (β_ Δ[1] K)
  have h₀ : lift (stdSimplex.isTerminalObj₀.from K ≫ stdSimplex.δ (1 : Fin 2)) (𝟙 K) ≫
      σ.hom = ι₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [σ]
    · simp [σ, stdSimplex.δ_one_eq_const, SSet.comp_const, ι₀_snd]
  have w : a ≫ q = lift (stdSimplex.isTerminalObj₀.from K ≫ stdSimplex.δ (1 : Fin 2))
      (𝟙 K) ≫ σ.hom ≫ b := by rw [← Category.assoc, h₀, h]
  obtain ⟨H, hH₀, hHq, hH⟩ :=
    HigherToposTheory.MarkedSSet.exists_cocartesian_lift_leftCylinder hq a (σ.hom ≫ b) w
  refine ⟨σ.inv ≫ H, ?_, ?_, fun x ↦ ?_⟩
  · rw [← h₀, Category.assoc, Iso.hom_inv_id_assoc, hH₀]
  · rw [Category.assoc, hHq, Iso.inv_hom_id_assoc]
  · convert hH x using 1
    rw [← Category.assoc]
    congr 1

end HABook
