module

public import HASpec.AppB.S01.I001
public import HASpec.AppB.S02.I011
public import HigherToposTheory.Chapter3.MarkedMappingCoreCriterion

@[expose] public section

open CategoryTheory Limits SSet
open HigherToposTheory
open HigherToposTheory.MarkedSSet
open scoped Simplicial SSet.modelCategoryQuillen

universe u w

namespace HASpec

open PatternFibrations

/-- Higher Algebra, Proposition B.1.14 (September 2017, p. 1481). For a cofibration
f : X ⟶ Y over a categorical pattern P on S and a P-fibered Z, restriction
Map♯_S(Y,Z) ⟶ Map♯_S(X,Z) is a Kan fibration between Kan complexes. If f is
P-anodyne, restriction is a trivial Kan fibration.

The last sentence prints “P₀-anodyne”. We read this as “P-anodyne” as in the
proof (pp. 1481–1482) and Example B.2.2 (p. 1482). The seven generators of B.1.1
and their weak saturation are taken in the same pattern slice as f. -/
def categoricalPatternMappingFibration : Prop :=
  ∀ (S : SSet.{u}) (MS : Set ((Δ[1] : SSet.{u}) ⟶ S))
    (T : Set ((Δ[2] : SSet.{u}) ⟶ S)) (A : Type w) (K : A → SSet.{u})
    (p : ∀ α, simplicialLeftCone (K α) ⟶ S), IsPattern S MS T K p →
    let over := OverPattern MS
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
    let G : MorphismProperty over.FullSubcategory :=
      fun ⦃_ _⦄ i ↦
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
            e ≫ cone n α)).comapHom ((simplicialJoinFixedRight (K α)).map ∂Δ[n + 1].ι)) b)
    ∀ (X Y : over.FullSubcategory) (f : X ⟶ Y), MarkedSSet.cofibrations f.hom.left →
      ∀ Z : over.FullSubcategory, IsFibered MS T p Z.obj →
        let q := sharpMapOverPrecomp f.hom Z.obj
        HomotopicalAlgebra.Fibration q ∧
        (sharpMapOver Y.obj Z.obj : SSet.{u}).KanComplex ∧
        (sharpMapOver X.obj Z.obj : SSet.{u}).KanComplex ∧
        (weakSaturation.{u} G f → trivialKanFibrations q)

end HASpec
