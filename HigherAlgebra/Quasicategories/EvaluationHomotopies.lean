module

public import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
public import HigherToposTheory.Chapter6.AdjunctionCounits

/-!
# Homotopies between evaluations and the identity

Let `T : C ⟶ Fun(Z, C)` be a map of simplicial sets, and let `η` be a homotopy from the
corresponding map `Z × C ⟶ C` to the projection. At every vertex `z` of `Z` and for every
`G : K ⟶ C` it gives a homotopy from the evaluation of `G ≫ T` at `z` to `G`. We describe the edges
of this homotopy.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open CartesianMonoidalCategory (lift snd)
open HigherToposTheory.SliceClassification
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategories

variable {C K Z : SSet.{u}}

private theorem const_app_zero {A B : SSet.{u}} (b : B _⦋0⦌) (a : A _⦋0⦌) :
    (SSet.const b : A ⟶ B).app (op ⦋0⦌) a = b :=
  (congrArg (fun f : ⦋0⦌ ⟶ ⦋0⦌ ↦ B.map f.op b) (Subsingleton.elim _ (𝟙 ⦋0⦌))).trans
    (by rw [op_id, B.map_id]; rfl)

/-- A transformation from `T` to the constant functors gives a transformation from the evaluation of
`T` at each vertex to the identity. -/
theorem exists_homotopy_evalAtVertex_of_uncurry {T : C ⟶ (ihom Z).obj C}
    (η : SSet.Homotopy (uncurry T) (snd Z C)) (z : Z _⦋0⦌) (G : K ⟶ C) :
    ∃ H : SSet.Homotopy ((G ≫ T) ≫ evalAtVertex z C) G, ∀ x : K _⦋0⦌,
      SSet.yonedaEquiv.symm (homEdge H x).edge =
        lift (SSet.const (z, G.app (op ⦋0⦌) x)) (𝟙 Δ[1]) ≫ η.h := by
  have key : ∀ F₀ F₁ : K ⟶ C, lift (SSet.const z) G ≫ uncurry T = F₀ →
      lift (SSet.const z) G ≫ snd Z C = F₁ → ∃ H : SSet.Homotopy F₀ F₁, ∀ x : K _⦋0⦌,
      SSet.yonedaEquiv.symm (homEdge H x).edge =
        lift (SSet.const (z, G.app (op ⦋0⦌) x)) (𝟙 Δ[1]) ≫ η.h := by
    rintro _ _ rfl rfl
    refine ⟨homotopyPrecomp (lift (SSet.const z) G) η, fun x ↦ ?_⟩
    rw [homEdge_homotopyPrecomp, homEdge_yoneda]
    have hz : (lift (SSet.const z) G : K ⟶ Z ⊗ C).app (op ⦋0⦌) x = (z, G.app (op ⦋0⦌) x) :=
      Prod.ext (const_app_zero z x) rfl
    rw [hz]
  refine key _ _ ?_ (CartesianMonoidalCategory.lift_snd _ _)
  rw [comp_evalAtVertex, uncurry_natural_left, ← Category.assoc,
    CartesianMonoidalCategory.lift_whiskerLeft, Category.id_comp]

end HigherAlgebra.Quasicategories
