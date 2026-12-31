module

import HigherToposTheory.Chapter1.IntervalEndomorphisms
import HigherToposTheory.Chapter5.WellOrderedDiagrams
public import HigherToposTheory.Chapter6.LeftExactLocalizations.BookCospanCoordinates
-- the definition of `bookCospanInSquare` is not exposed
import all HigherToposTheory.Chapter6.LeftExactLocalizations.BookCospanCoordinates
import HigherToposTheory.Chapter6.ProductDiagramLegs
public import HigherToposTheory.Chapter6.SmallLimitReduction

/-!
# The square as a cone over a horn

The square `Δ[1] ⊗ Δ[1]` is the cone over the horn `Λ[2, 2]`, whose two edges are the right and
the bottom edge of the square (`HigherToposTheory.bookCospanInSquare`). We show that a map from the
cone to the square is determined by its restriction to the horn if this restriction is the inclusion
of the horn into the square (`eq_horn22LeftConeIsoSquare_hom`). We also describe the edges of the
square that start at the cone point (`leftConeEdge_horn22LeftConeIsoSquare_top`,
`leftConeEdge_horn22LeftConeIsoSquare_left`) and all edges of the horn (`horn22_edge_cases`).
-/

public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory Opposite SSet
open HigherToposTheory
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherAlgebra.Limits

/-- An edge of the horn is constant or one of the two edges `ι₀₂` and `ι₁₂`. -/
theorem horn22_edge_cases (t : (Δ[1] : SSet.{u}) ⟶ Λ[2, 2]) :
    (∃ v, t = SSet.const v) ∨ t = horn₂₂.ι₀₂ ∨ t = horn₂₂.ι₁₂ := by
  have key {i : (Δ[1] : SSet.{u}) ⟶ Λ[2, 2]} {x : (Δ[1] : SSet.{u}) _⦋1⦌}
      (hx : i.app _ x = SSet.yonedaEquiv t) : (∃ v, t = SSet.const v) ∨ t = i := by
    have h : t = SSet.yonedaEquiv.symm x ≫ i := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hx]
    rcases stdSimplex_one_edge_eq_id_or_const (SSet.yonedaEquiv.symm x) with hx | ⟨j, hx⟩
    · exact Or.inr (by rw [h, hx, Category.id_comp])
    · exact Or.inl ⟨_, by rw [h, hx, SSet.const_comp]⟩
  rcases Limits.Types.eq_or_eq_of_isPushout (horn₂₂.isPushout.{u}.map
    ((evaluation _ _).obj (op ⦋1⦌))) (SSet.yonedaEquiv t) with ⟨x, hx⟩ | ⟨x, hx⟩
  · exact (key hx).imp_right Or.inl
  · exact (key hx).imp_right Or.inr

/-- The two coordinates of a vertex of an edge of the square. -/
private abbrev squareValue {n : ℕ} (f : Δ[n] ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1]) :
    Fin (n + 1) →o Fin 2 × Fin 2 :=
  prodStdSimplex.objEquiv (SSet.yonedaEquiv f)

private theorem squareValue_δ (f : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) (i : Fin 2) :
    squareValue (stdSimplex.δ i ≫ f) 0 = squareValue f (i.succAbove 0) := by
  have h : SSet.yonedaEquiv (stdSimplex.δ i ≫ f) =
      (Δ[1] ⊗ Δ[1] : SSet.{u}).δ i (SSet.yonedaEquiv f) :=
    stdSimplex.yonedaEquiv_δ_comp f i
  rw [squareValue, h]
  rfl

private theorem squarePoint_ext {f g : (Δ[0] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]}
    (h : squareValue f 0 = squareValue g 0) : f = g := by
  apply SSet.yonedaEquiv.injective
  apply prodStdSimplex.objEquiv.injective
  apply DFunLike.ext
  intro i
  fin_cases i
  exact h

/-- An edge of the square is determined by its two vertices. -/
private theorem squareEdge_ext {f g : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]}
    (h₁ : stdSimplex.δ 1 ≫ f = stdSimplex.δ 1 ≫ g) (h₀ : stdSimplex.δ 0 ≫ f = stdSimplex.δ 0 ≫ g) :
    f = g := by
  apply SSet.yonedaEquiv.injective
  apply prodStdSimplex.objEquiv.injective
  apply DFunLike.ext
  intro i
  fin_cases i
  · exact (squareValue_δ f 1).symm.trans ((congrArg (squareValue · 0) h₁).trans (squareValue_δ g 1))
  · exact (squareValue_δ f 0).symm.trans ((congrArg (squareValue · 0) h₀).trans (squareValue_δ g 0))

private theorem leftConeEdge_eq {X : SSet.{u}} (c : simplicialLeftCone (Λ[2, 2] : SSet.{u}) ⟶ X)
    (k : (Λ[2, 2] : SSet.{u}) _⦋0⦌) :
    leftConeEdge c k = SSet.yonedaEquiv.symm (limitConeLeg c k).edge := by
  refine Eq.trans ?_ ((congrArg SSet.yonedaEquiv.symm (limitConeLeg_edge c k)).trans
    (Equiv.symm_apply_apply _ _)).symm
  rw [leftConeEdge, SSet.yonedaEquiv_symm_zero]

private theorem δ_one_leftConeEdge {X : SSet.{u}}
    (c : simplicialLeftCone (Λ[2, 2] : SSet.{u}) ⟶ X) (k : (Λ[2, 2] : SSet.{u}) _⦋0⦌) :
    stdSimplex.δ 1 ≫ leftConeEdge c k = simplicialJoinInl Δ[0] Λ[2, 2] ≫ c := by
  rw [leftConeEdge_eq, Edge.δ_one_yonedaEquiv_symm]
  exact Equiv.symm_apply_apply _ _

private theorem δ_zero_leftConeEdge {X : SSet.{u}}
    (c : simplicialLeftCone (Λ[2, 2] : SSet.{u}) ⟶ X) (k : (Λ[2, 2] : SSet.{u}) _⦋0⦌) :
    stdSimplex.δ 0 ≫ leftConeEdge c k = SSet.const k ≫ simplicialJoinInr Δ[0] Λ[2, 2] ≫ c := by
  rw [leftConeEdge_eq, Edge.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, SSet.const_comp]
  rfl

/-- The canonical isomorphism of the cone over the horn with the square extends the inclusion of the
horn into the square. -/
theorem simplicialJoinInr_horn22LeftConeIsoSquare_hom :
    simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2] ≫ horn22LeftConeIsoSquare.hom =
      bookCospanInSquare := by
  rfl

/-- If a cone on the horn restricts to the inclusion of the horn into the square, then its cone
point is the first vertex of the square. -/
private theorem inl_eq_const {c : simplicialLeftCone (Λ[2, 2] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]}
    (hc : simplicialJoinInr Δ[0] Λ[2, 2] ≫ c = bookCospanInSquare) :
    simplicialJoinInl (Δ[0] : SSet.{u}) Λ[2, 2] ≫ c = SSet.const (squareShapeVertex 0 0) := by
  have hm (k : (Λ[2, 2] : SSet.{u}) _⦋0⦌) : squareValue (simplicialJoinInl Δ[0] Λ[2, 2] ≫ c) 0 ≤
      squareValue (n := 0) (SSet.const k ≫ bookCospanInSquare) 0 := by
    have h := (squareValue (leftConeEdge c k)).monotone (show (0 : Fin 2) ≤ 1 by decide)
    rw [← hc, ← δ_zero_leftConeEdge, ← δ_one_leftConeEdge c k, squareValue_δ, squareValue_δ]
    exact h
  have h₁ := hm (horn₂₂.ι₀₂.app _ (stdSimplex.obj₀Equiv.symm 0))
  have h₂ := hm (horn₂₂.ι₁₂.app _ (stdSimplex.obj₀Equiv.symm 0))
  rw [← SSet.const_comp, Category.assoc, bookCospanInSquare_first] at h₁
  rw [← SSet.const_comp, Category.assoc, bookCospanInSquare_second] at h₂
  exact squarePoint_ext
    (Prod.ext (le_antisymm h₂.1 (Fin.zero_le _)) (le_antisymm h₁.2 (Fin.zero_le _)))

/-- A cone on the horn that restricts to the inclusion of the horn into the square is the canonical
isomorphism of the cone with the square. -/
theorem eq_horn22LeftConeIsoSquare_hom
    {c : simplicialLeftCone (Λ[2, 2] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]}
    (hc : simplicialJoinInr Δ[0] Λ[2, 2] ≫ c = bookCospanInSquare) :
    c = horn22LeftConeIsoSquare.hom := by
  refine (cancel_mono squareIsoNerve.hom).1 (nerve_hom_ext_of_vertices fun x ↦ ?_)
  refine congrArg (fun y ↦ (squareIsoNerve.hom.app (op ⦋0⦌) y).obj 0) ?_
  rcases simplicialJoin_vertex_mem_range _ _ x with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app
      ((inl_eq_const hc).trans (bookCospanApexInSquare.trans
        (SSet.yonedaEquiv_symm_zero _)).symm) _) a
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hc _) b

/-- The edge of the square from the cone point to the first vertex of the horn is the top edge. -/
theorem leftConeEdge_horn22LeftConeIsoSquare_top :
    leftConeEdge horn22LeftConeIsoSquare.{u}.hom
      (horn₂₂.ι₀₂.app _ (stdSimplex.obj₀Equiv.symm 0)) =
        lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
  apply squareEdge_ext
  · refine (δ_one_leftConeEdge _ _).trans (bookCospanApexInSquare.trans ?_)
    exact squarePoint_ext rfl
  · refine (δ_zero_leftConeEdge _ _).trans ?_
    rw [simplicialJoinInr_horn22LeftConeIsoSquare_hom, ← SSet.const_comp, Category.assoc,
      bookCospanInSquare_first]
    exact squarePoint_ext rfl

/-- The edge of the square from the cone point to the second vertex of the horn is the left edge. -/
theorem leftConeEdge_horn22LeftConeIsoSquare_left :
    leftConeEdge horn22LeftConeIsoSquare.{u}.hom
      (horn₂₂.ι₁₂.app _ (stdSimplex.obj₀Equiv.symm 0)) =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) := by
  apply squareEdge_ext
  · refine (δ_one_leftConeEdge _ _).trans (bookCospanApexInSquare.trans ?_)
    exact squarePoint_ext rfl
  · refine (δ_zero_leftConeEdge _ _).trans ?_
    rw [simplicialJoinInr_horn22LeftConeIsoSquare_hom, ← SSet.const_comp, Category.assoc,
      bookCospanInSquare_second]
    exact squarePoint_ext rfl

end HigherAlgebra.Limits
