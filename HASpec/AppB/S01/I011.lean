module

public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter3.MarkedAnodyne
public import HigherToposTheory.Chapter3.SourceWeakSaturation
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

@[expose] public section

open CategoryTheory Limits SSet
open HigherToposTheory
open HigherToposTheory.MarkedSSet
open scoped Simplicial

universe u w

namespace HASpec

/-- Higher Algebra, Lemma B.1.11. Over a distinguished triangle, marking the remaining
edge 12 of the simplex with edges 01 and 02 marked is pattern-anodyne. The source is
the pushout of the sharp zeroth horn and the flat simplex along the flat horn
(`MarkedSSet.isPushout_markSubcomplex`).

As in B.1.1, `G` ranges over the seven generating families taken together. The condition
that every edge maps into `MS` expresses that the sharp target lies over the pattern.
It does not follow from membership in `T` alone. -/
def PatternAnodyneMarkedOuterHorn : Prop :=
  let isPattern (S : SSet.{u}) (MS : Set ((Δ[1] : SSet.{u}) ⟶ S)) (T : Set ((Δ[2] : SSet.{u}) ⟶ S))
      {A : Type w} (K : A → SSet.{u}) (p : ∀ α, simplicialLeftCone (K α) ⟶ S) : Prop :=
    (∀ e, SSet.yonedaEquiv e ∈ S.degenerate 1 → e ∈ MS) ∧
    (∀ σ, SSet.yonedaEquiv σ ∈ S.degenerate 2 → σ ∈ T) ∧
    ∀ α, (∀ e, e ≫ p α ∈ MS) ∧ ∀ σ, σ ≫ p α ∈ T
  ∀ (S : SSet.{u}) (MS : Set ((Δ[1] : SSet.{u}) ⟶ S)) (T : Set ((Δ[2] : SSet.{u}) ⟶ S))
    (A : Type w) (K : A → SSet.{u}) (p : ∀ α, simplicialLeftCone (K α) ⟶ S),
    isPattern S MS T K p →
    let over : ObjectProperty (MarkedSSetOver S) := fun X ↦ ∀ e ∈ X.left.marked, e ≫ X.hom.hom ∈ MS
    let liesOver {X Y : over.FullSubcategory} (i : X ⟶ Y) {U V : MarkedSSet.{u}}
        (j : U ⟶ V) (b : V.obj ⟶ S) : Prop :=
      Arrow.mk i.hom = Arrow.mk (Over.homMk j (MarkedSSet.hom_ext rfl) :
        MarkedSSetOver.mk U (j.hom ≫ b) ⟶ MarkedSSetOver.mk V b)
    let collapse : (Δ[1] : SSet.{u}) ⟶ Δ[0] := stdSimplex.σ 0
    let e02 := SSet.yonedaEquiv.symm (stdSimplex.edge.{u} 3 0 2 (by decide))
    let e13 := SSet.yonedaEquiv.symm (stdSimplex.edge.{u} 3 1 3 (by decide))
    let Q := pushout (e13 ≫ pushout.inr collapse e02) collapse
    let first (n : ℕ) : (Δ[1] : SSet.{u}) ⟶ Δ[n + 2] :=
      SSet.yonedaEquiv.symm (stdSimplex.edge _ 0 1 (by simp))
    let face (n : ℕ) : (Δ[2] : SSet.{u}) ⟶ Δ[n + 2] :=
      SSet.yonedaEquiv.symm (stdSimplex.triangle 0 1 (Fin.last _) (by simp) (Fin.le_last _))
    let cone (n : ℕ) (α : A) : simplicialLeftCone (K α) ⟶ simplicialJoin Δ[n + 1] (K α) :=
      (simplicialJoinFixedRight (K α)).map
        (SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))))
    ∀ G : MorphismProperty over.FullSubcategory,
      (∀ ⦃X Y : over.FullSubcategory⦄ (i : X ⟶ Y), G i ↔
        -- (A0)
        (∃ b ∈ T, (∀ e, e ≫ b ∈ MS) ∧ liesOver i (markSubcomplexToSharp Λ[2, 1]) b) ∨
        -- (A1)
        (∃ b : Q ⟶ S, (∀ e, e ≫ b ∈ MS) ∧ (∀ σ, σ ≫ b ∈ T) ∧
          liesOver i (flatToSharp.app Q) b) ∨
        -- (B0)
        (∃ e ∈ MS, liesOver i (sharp.map (stdSimplex.δ (1 : Fin 2))) e) ∨
        -- (B1)
        (∃ α, liesOver i (sharp.map (simplicialLeftConeDiagram.app (K α))) (p α)) ∨
        -- (C0)
        (∃ (n : ℕ) (b : Δ[n + 2] ⟶ S), first n ≫ b ∈ MS ∧ face n ≫ b ∈ T ∧
          liesOver i ((ofEdges Δ[n + 2] {first n}).comapHom Λ[n + 2, 0].ι) b) ∨
        -- (C1)
        (∃ (n : ℕ) (k : Fin (n + 1)) (b : Δ[n] ⟶ S), 0 < k.val ∧ k.val < n ∧
          liesOver i (flat.map Λ[n, k].ι) b) ∨
        -- (C2)
        (∃ (n : ℕ) (α : A) (b : simplicialJoin Δ[n + 1] (K α) ⟶ S), cone n α ≫ b = p α ∧
          liesOver i ((ofEdges _ (Set.range fun e : Δ[1] ⟶ simplicialLeftCone (K α) ↦
            e ≫ cone n α)).comapHom ((simplicialJoinFixedRight (K α)).map ∂Δ[n + 1].ι)) b)) →
      ∀ (b : Δ[2] ⟶ S), b ∈ T → (∀ e, e ≫ b ∈ MS) →
        ∀ ⦃X Y : over.FullSubcategory⦄ (i : X ⟶ Y),
          liesOver i (markSubcomplexToSharp Λ[2, 0]) b → weakSaturation.{u} G i

end HASpec
