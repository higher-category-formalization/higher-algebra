module

public import HigherAlgebra.Quasicategory.RelativeLimit
public import HigherAlgebra.Quasicategory.RelativelyFinal
import HigherAlgebra.Quasicategory.RelativeLimitExtension
import HigherToposTheory.Chapter1.SimplicialJoinAssociativity
-- Use the joined lifting criterion for trivial Kan fibrations of overcategories.
import all HigherAlgebra.MarkedSimplicialSet.MarkedCones
-- Use the formula for the cone point of the boundary of a simplex.
import all HigherAlgebra.Quasicategory.RelativelyFinal

/-!
# Limits relative to a map and joins with the boundary of a simplex

Let `p : X ⟶ S` be a map of simplicial sets. We show that a cone `c : K◁ ⟶ X` is a limit diagram
relative to `p` if and only if every lifting problem of `∂Δ[n + 1] ⋆ K ⟶ Δ[n + 1] ⋆ K` against `p`
has a solution, as soon as it restricts to `c` at the last vertex of `∂Δ[n + 1]`.

## Main result

* `isRelativeLimitDiagram_iff_boundary_join`: this description of relative limits.
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram
  exists_rightMappingBoundaryPushout)
open LeanFormalizations.Quasicategories (boundaryLastVertex)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.Quasicategory

variable {X S K : SSet.{u}}

/-- A cone `c : K◁ ⟶ X` is a limit diagram relative to `p` if and only if every lifting problem of
`∂Δ[n + 1] ⋆ K ⟶ Δ[n + 1] ⋆ K` against `p` has a solution when its restriction to the join of the
last vertex with `K` is `c`. -/
theorem isRelativeLimitDiagram_iff_boundary_join (p : X ⟶ S) (c : simplicialLeftCone K ⟶ X) :
    IsRelativeLimitDiagram p c ↔ ∀ (n : ℕ) (a : simplicialJoin (∂Δ[n + 1] : SSet.{u}) K ⟶ X)
      (b : simplicialJoin Δ[n + 1] K ⟶ S),
      a ≫ p = (simplicialJoinFixedRight K).map ∂Δ[n + 1].ι ≫ b →
      (simplicialJoinFixedRight K).map
        (SSet.const (boundaryLastVertex n) : (Δ[0] : SSet.{u}) ⟶ ∂Δ[n + 1]) ≫ a = c →
      ∃ l : simplicialJoin Δ[n + 1] K ⟶ X,
        (simplicialJoinFixedRight K).map ∂Δ[n + 1].ι ≫ l = a ∧ l ≫ p = b := by
  constructor
  · rintro h n a b hab rfl
    refine exists_extension_join_of_relativeLimit_at_lastVertex ∂Δ[n + 1].ι p b a hab ?_
      (boundaryLastVertex n) ?_ h
    · intro x
      refine ⟨⟨x, ?_⟩, rfl⟩
      rw [boundary_obj_eq_univ 0 (n + 1) (by omega)]
      trivial
    · intro m σ hσ
      obtain ⟨x, rfl⟩ := SSet.yonedaEquiv.symm.surjective σ
      rw [Equiv.apply_symm_apply] at hσ
      have hs : Function.Surjective x := by
        by_contra hs
        exact hσ ⟨⟨x, hs⟩, rfl⟩
      obtain ⟨j, hj⟩ := hs (Fin.last (n + 1))
      apply stdSimplex.ext
      intro i
      refine le_antisymm ?_ (Fin.le_last _)
      exact hj.symm.le.trans (stdSimplex.monotone_apply x (Fin.le_last j))
  · intro H
    refine (isRelativeLimitDiagram_iff _ _).2
      ((MarkedOver.trivialKanFibrations_relativeComparison_iff_hasLift _ _ _).2 fun n P hP ↦ ?_)
    obtain ⟨α, β, pb, hα, hβ, -⟩ := exists_rightMappingBoundaryPushout.{u} n
    let J := simplicialJoinBifunctor.{u}
    let C := simplicialJoin (Δ[0] : SSet.{u}) K
    let k : K ⟶ C := simplicialJoinInr (Δ[0] : SSet.{u}) K
    let j := (boundary.{u} n).ι
    let e := simplicialJoinStdIso.{u} n 0
    let A := simplicialJoinAssocIso (∂Δ[n] : SSet.{u}) Δ[0] K
    let A' := simplicialJoinAssocIso (Δ[n] : SSet.{u}) Δ[0] K
    have : PreservesColimitsOfShape WalkingSpan (simplicialJoinFixedRight K) :=
      simplicialJoinFixedRight_preservesConnectedColimits WalkingSpan K
    have po : IsPushout (J.map (simplicialJoinInl (∂Δ[n] : SSet.{u}) Δ[0] ×ₘ 𝟙 K))
        (J.map (j ×ₘ 𝟙 K)) (J.map (α ×ₘ 𝟙 K)) (J.map (β ×ₘ 𝟙 K)) :=
      pb.map (simplicialJoinFixedRight K)
    let x : simplicialJoin (∂Δ[n] : SSet.{u}) C ⟶ X := P.left
    let y : simplicialJoin (Δ[n] : SSet.{u}) K ⟶ X := P.right
    let z : simplicialJoin (Δ[n] : SSet.{u}) C ⟶ S := P.base
    have w₁ : J.map (j ×ₘ 𝟙 K) ≫ y = J.map (𝟙 _ ×ₘ k) ≫ x := P.w
    have w₂ : J.map (j ×ₘ 𝟙 C) ≫ z = x ≫ p := P.w_left
    have w₃ : J.map (𝟙 _ ×ₘ k) ≫ z = y ≫ p := P.w_right
    have hA : J.map (simplicialJoinInl (∂Δ[n] : SSet.{u}) Δ[0] ×ₘ 𝟙 K) ≫ A.hom =
        J.map (𝟙 _ ×ₘ k) := mapInl_simplicialJoinAssocIso_hom _ _ _
    have hA' : J.map (simplicialJoinInl (Δ[n] : SSet.{u}) Δ[0] ×ₘ 𝟙 K) ≫ A'.hom =
        J.map (𝟙 _ ×ₘ k) := mapInl_simplicialJoinAssocIso_hom _ _ _
    have hn : J.map (J.map (j ×ₘ 𝟙 (Δ[0] : SSet.{u})) ×ₘ 𝟙 K) ≫ A'.hom =
        A.hom ≫ J.map (j ×ₘ 𝟙 C) := by
      have := simplicialJoinAssocIso_naturality j (𝟙 (Δ[0] : SSet.{u})) (𝟙 K)
      rwa [simplicialJoin_map_id] at this
    have hr {U V W : SSet.{u}} (f : U ⟶ V) (g : V ⟶ W) :
        J.map ((f ≫ g) ×ₘ 𝟙 K) = J.map (f ×ₘ 𝟙 K) ≫ J.map (g ×ₘ 𝟙 K) :=
      (simplicialJoinFixedRight K).map_comp f g
    let a : simplicialJoin (∂Δ[n + 1] : SSet.{u}) K ⟶ X := po.desc (A.hom ≫ x) y (by
      rw [reassoc_of% hA, w₁])
    have ha₁ : J.map (α ×ₘ 𝟙 K) ≫ a = A.hom ≫ x := po.inl_desc _ _ _
    have ha₂ : J.map (β ×ₘ 𝟙 K) ≫ a = y := po.inr_desc _ _ _
    let b : simplicialJoin (Δ[n + 1] : SSet.{u}) K ⟶ S := J.map (e.inv ×ₘ 𝟙 K) ≫ A'.hom ≫ z
    have hb₁ : J.map (α ×ₘ 𝟙 K) ≫ J.map (∂Δ[n + 1].ι ×ₘ 𝟙 K) =
        J.map (J.map (j ×ₘ 𝟙 (Δ[0] : SSet.{u})) ×ₘ 𝟙 K) ≫ J.map (e.hom ×ₘ 𝟙 K) := by
      rw [← hr, ← hr, hα]
    have hb₂ : J.map (β ×ₘ 𝟙 K) ≫ J.map (∂Δ[n + 1].ι ×ₘ 𝟙 K) =
        J.map (simplicialJoinInl (Δ[n] : SSet.{u}) Δ[0] ×ₘ 𝟙 K) ≫ J.map (e.hom ×ₘ 𝟙 K) := by
      rw [← hr, ← hr, hβ]
    have he : J.map (e.hom ×ₘ 𝟙 K) ≫ J.map (e.inv ×ₘ 𝟙 K) = 𝟙 _ :=
      ((simplicialJoinFixedRight K).mapIso e).hom_inv_id
    have hab : a ≫ p = J.map (∂Δ[n + 1].ι ×ₘ 𝟙 K) ≫ b := by
      apply po.hom_ext
      · rw [reassoc_of% ha₁, reassoc_of% hb₁, reassoc_of% he, reassoc_of% hn, w₂]
      · rw [reassoc_of% ha₂, reassoc_of% hb₂, reassoc_of% he, reassoc_of% hA', w₃]
    have hc : J.map ((SSet.const (boundaryLastVertex n) : (Δ[0] : SSet.{u}) ⟶ ∂Δ[n + 1]) ×ₘ
        𝟙 K) ≫ a = c := by
      rw [← inr_comp_boundary hα, hr, Category.assoc, ha₁]
      exact (mapInr_simplicialJoinAssocIso_hom_assoc _ _ _ _).trans hP
    obtain ⟨l, hl, hl'⟩ := H n a b hab hc
    have hl : J.map (∂Δ[n + 1].ι ×ₘ 𝟙 K) ≫ l = a := hl
    refine ⟨A'.inv ≫ J.map (e.hom ×ₘ 𝟙 K) ≫ l, ?_, ?_, ?_⟩
    · change J.map (j ×ₘ 𝟙 C) ≫ A'.inv ≫ J.map (e.hom ×ₘ 𝟙 K) ≫ l = x
      rw [← cancel_epi A.hom, ← reassoc_of% hn, Iso.hom_inv_id_assoc, ← reassoc_of% hb₁, hl, ha₁]
    · change J.map (𝟙 _ ×ₘ k) ≫ A'.inv ≫ J.map (e.hom ×ₘ 𝟙 K) ≫ l = y
      rw [← hA', Category.assoc, Iso.hom_inv_id_assoc, ← reassoc_of% hb₂, hl, ha₂]
    · change (A'.inv ≫ J.map (e.hom ×ₘ 𝟙 K) ≫ l) ≫ p = z
      rw [Category.assoc, Category.assoc, hl', reassoc_of% he, Iso.inv_hom_id_assoc]

end HigherAlgebra.Quasicategory
