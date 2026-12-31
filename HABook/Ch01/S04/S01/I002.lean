module

public import HASpec.Ch01.S04.S01.I002
import HigherAlgebra.BrownRepresentability.RepresentableFunctors
import HigherToposTheory.Chapter6.PullbackObjects

public section

open CategoryTheory MonoidalCategory Opposite SSet HigherToposTheory
open HigherAlgebra.BrownRepresentability
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u v

namespace HABook

/-- The gluing condition for pushout squares with named sides is the same as the condition for the
images of the four edges of `Δ[1] ⊗ Δ[1]`. -/
private theorem forall_isSquareWithSides_iff {C : SSet.{max v u}} [C.Quasicategory]
    (F : C.HomotopyCategoryᵒᵖ ⥤ Type u)
    (e₁ : Edge (squareShapeVertex.{max v u} 0 0) (squareShapeVertex 1 0))
    (e₂ : Edge (squareShapeVertex.{max v u} 0 0) (squareShapeVertex 0 1))
    (e₃ : Edge (squareShapeVertex.{max v u} 1 0) (squareShapeVertex 1 1))
    (e₄ : Edge (squareShapeVertex.{max v u} 0 1) (squareShapeVertex 1 1))
    (h₁ : e₁.edge = SSet.yonedaEquiv
      (CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0))))
    (h₂ : e₂.edge = SSet.yonedaEquiv
      (CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _)))
    (h₃ : e₃.edge = SSet.yonedaEquiv
      (CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _)))
    (h₄ : e₄.edge = SSet.yonedaEquiv
      (CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)))) :
    (∀ {s : (Δ[1] : SSet.{max v u}) ⊗ Δ[1] ⟶ C} {x a b c : C _⦋0⦌} {xa : Edge x a}
      {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}, IsPushoutSquare s →
      IsSquareWithSides s xa xb ac bc →
      ∀ (α : F.obj (op (mk a))) (β : F.obj (op (mk b))),
        F.map (homMk xa).op α = F.map (homMk xb).op β →
        ∃ γ : F.obj (op (mk c)), F.map (homMk ac).op γ = α ∧ F.map (homMk bc).op γ = β) ↔
    ∀ s : (Δ[1] : SSet.{max v u}) ⊗ Δ[1] ⟶ C, IsPushoutSquare s →
      ∀ (α : F.obj (op (mk (s.app (op ⦋0⦌) (squareShapeVertex 1 0)))))
        (β : F.obj (op (mk (s.app (op ⦋0⦌) (squareShapeVertex 0 1))))),
        F.map (homMk (e₁.map s)).op α = F.map (homMk (e₂.map s)).op β →
        ∃ γ : F.obj (op (mk (s.app (op ⦋0⦌) (squareShapeVertex 1 1)))),
          F.map (homMk (e₃.map s)).op γ = α ∧ F.map (homMk (e₄.map s)).op γ = β := by
  have side (s : (Δ[1] : SSet.{max v u}) ⊗ Δ[1] ⟶ C) {e : ((Δ[1] : SSet.{max v u}) ⊗ Δ[1]) _⦋1⦌}
      {f : (Δ[1] : SSet.{max v u}) ⟶ Δ[1] ⊗ Δ[1]} (h : e = SSet.yonedaEquiv f) :
      SSet.yonedaEquiv.symm (s.app (op ⦋1⦌) e) = f ≫ s := by
    rw [h, ← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply]
  have sides (s : (Δ[1] : SSet.{max v u}) ⊗ Δ[1] ⟶ C) :
      IsSquareWithSides s (e₁.map s) (e₂.map s) (e₃.map s) (e₄.map s) :=
    ⟨side s h₁, side s h₂, side s h₃, side s h₄⟩
  refine ⟨fun h s hs ↦ h hs (sides s), fun h s x a b c xa xb ac bc hs hs' ↦ ?_⟩
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hs'.corners
  have eq {x y : C _⦋0⦌} {e e' : Edge x y} {f : (Δ[1] : SSet.{max v u}) ⟶ C}
      (h : SSet.yonedaEquiv.symm e.edge = f) (h' : SSet.yonedaEquiv.symm e'.edge = f) : e = e' :=
    Edge.ext (SSet.yonedaEquiv.symm.injective (h.trans h'.symm))
  rw [eq hs'.left (sides s).left, eq hs'.top (sides s).top, eq hs'.bottom (sides s).bottom,
    eq hs'.right (sides s).right]
  exact h s hs

/-- Higher Algebra, Theorem 1.4.1.2. The comultiplication of each cogroup object gives groups of
morphisms with multiplicative composition. The legs of the coproduct diagrams and the sides of the
squares in the statement are those of the library theorem. -/
theorem brownRepresentability : HASpec.brownRepresentability.{u, v} := by
  intro C _ hC _ A S hS hS' hS'' F
  refine (exists_bijective_iff hC S (fun a ↦ ?_) hS' hS'' F).trans (and_congr ?_ ?_)
  · obtain ⟨P, inl, inr, μ, hP, hμ⟩ := hS a
    choose G hG using hμ
    refine ⟨G, fun Z Z' f g h ↦ ?_⟩
    obtain ⟨k, hk⟩ := (hP Z).2 (f, g)
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hk
    rw [← hG Z _ _ k rfl rfl, Category.assoc]
    exact hG Z' _ _ (k ≫ h) (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm
  · refine forall₂_congr fun I q ↦ forall_congr' fun hq ↦ iff_of_eq ?_
    refine congrArg Function.Bijective (funext fun x ↦ funext fun i ↦ ?_)
    refine congrArg (fun e ↦ F.map (homMk e).op x) (Edge.ext ?_)
    exact (colimitConeLeg_edge q _).trans (SSet.yonedaEquiv_comp _ _)
  · refine forall_isSquareWithSides_iff F _ _ _ _ ?_ ?_ ?_ ?_
    all_goals
      apply Prod.ext <;> apply stdSimplex.objEquiv.injective <;> ext k <;> fin_cases k <;> rfl

end HABook
