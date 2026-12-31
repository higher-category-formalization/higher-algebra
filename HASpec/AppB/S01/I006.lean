module

public import HASpec.AppB.S01.I001
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
public import HigherToposTheory.Chapter5.PresentableFibrationClassifiers

@[expose] public section

open CategoryTheory Limits SSet
open HigherToposTheory
open HigherToposTheory.MarkedSSet
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Proposition B.1.6. An object of the marked slice is fibered for the
pattern exactly when its map to the terminal object lifts on the right against every
pattern-anodyne morphism.

The membership test for `G` is the one in `categoricalPatternAnodyne` (B.1.1), so its
witness can be used directly. The lifting test uses the whole weak saturation. We allow
any choice of terminal object. As in B.0.20 the diagram index is small and `isFibered`
includes both classification by a limit diagram and the relative limit condition on
coCartesian sections. -/
def categoricalPatternLifting : Prop :=
  let isPattern (S : SSet.{u}) (MS : Set ((Δ[1] : SSet.{u}) ⟶ S)) (T : Set ((Δ[2] : SSet.{u}) ⟶ S))
      {A : Type u} (K : A → SSet.{u}) (p : ∀ α, simplicialLeftCone (K α) ⟶ S) : Prop :=
    (∀ e, SSet.yonedaEquiv e ∈ S.degenerate 1 → e ∈ MS) ∧
    (∀ σ, SSet.yonedaEquiv σ ∈ S.degenerate 2 → σ ∈ T) ∧
    ∀ α, (∀ e, e ≫ p α ∈ MS) ∧ ∀ σ, σ ≫ p α ∈ T
  let cocartesian {X S B : SSet.{u}} (f : X ⟶ S) (b : B ⟶ S) (e : (Δ[1] : SSet.{u}) ⟶ X)
      (k : (Δ[1] : SSet.{u}) ⟶ B) : Prop :=
    ∃ w : e ≫ f = k ≫ b, IsCocartesianEdge (pullback.snd f b) (pullback.lift e k w)
  let limitClassified {K E : SSet.{u}} (q : E ⟶ simplicialLeftCone K) : Prop :=
    ∃ χ : simplicialLeftCone (SSet.uliftFunctor.{u + 1, u}.obj K) ⟶ catInfinity.{u},
      ClassifiesCocartesianFibration q ((uliftLeftConeIso.{u, u + 1} K).hom ≫ χ) ∧
        IsLimitDiagram χ
  let oneToFour {S : SSet.{u}} (MS : Set ((Δ[1] : SSet.{u}) ⟶ S)) (T : Set ((Δ[2] : SSet.{u}) ⟶ S))
      (X : MarkedSSetOver S) : Prop :=
    let f := X.hom.hom
    InnerFibration f ∧
    (∀ e ∈ MS, IsCocartesianFibration (pullback.snd f e)) ∧
    (∀ e, e ∈ X.left.marked ↔ e ≫ f ∈ MS ∧ cocartesian f (e ≫ f) e (𝟙 _)) ∧
    ∀ e ∈ X.left.marked, ∀ σ ∈ T, e ≫ f = stdSimplex.δ (2 : Fin 3) ≫ σ →
      cocartesian f σ e (stdSimplex.δ (2 : Fin 3))
  let limitSections {X S K : SSet.{u}} (f : X ⟶ S) (p : simplicialLeftCone K ⟶ S) : Prop :=
    ∀ s : simplicialLeftCone K ⟶ X, s ≫ f = p → (∀ e, cocartesian f p (e ≫ s) e) →
      IsRelativeLimitDiagram f s
  let isFibered {S : SSet.{u}} (MS : Set ((Δ[1] : SSet.{u}) ⟶ S)) (T : Set ((Δ[2] : SSet.{u}) ⟶ S))
      {A : Type u} {K : A → SSet.{u}} (p : ∀ α, simplicialLeftCone (K α) ⟶ S)
      (X : MarkedSSetOver S) : Prop :=
    oneToFour MS T X ∧ (∀ α, limitClassified (pullback.snd X.hom.hom (p α))) ∧
      ∀ α, limitSections X.hom.hom (p α)
  ∀ (S : SSet.{u}) (MS : Set ((Δ[1] : SSet.{u}) ⟶ S)) (T : Set ((Δ[2] : SSet.{u}) ⟶ S))
    (A : Type u) (K : A → SSet.{u}) (p : ∀ α, simplicialLeftCone (K α) ⟶ S),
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
      ∀ [HasTerminal over.FullSubcategory] (X : over.FullSubcategory),
        (weakSaturation.{u} G).rlp (terminal.from X) ↔ isFibered MS T p X.obj

end HASpec
