module

public import HASpec.AppB.S02.I011
public import HigherToposTheory.Chapter2.Bifibrations
public import HigherToposTheory.Chapter3.MarkedPushoutProducts
public import HigherToposTheory.Chapter3.SourceWeakSaturation

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet
open HigherToposTheory HigherToposTheory.MarkedSSet
open scoped Simplicial

universe u v w

namespace HASpec

open PatternFibrations

/-- Higher Algebra, Proposition B.1.9 (September 2017, p. 1475). The pushout-product of
two cofibrations over categorical patterns is anodyne for the product pattern if either
factor is anodyne for its own pattern.

Cofibrations are underlying monomorphisms (B.0.20). In the seven families of B.1.1,
`someDiagram R` means that one specified cone satisfies `R`. This allows independent
index universes. The two summands of the product family are those of B.1.8.
The marked pushout-product is taken over the product base via its target. -/
def PatternPushoutProductAnodyne : Prop :=
  let anodyne {S : SSet.{u}} (MS : Set ((Δ[1] : SSet.{u}) ⟶ S))
      (T : Set ((Δ[2] : SSet.{u}) ⟶ S))
      (someDiagram : ((K : SSet.{u}) → (simplicialLeftCone K ⟶ S) → Prop) → Prop) :=
    let over := OverPattern MS
    let liesOver {X Y : over.FullSubcategory} (i : X ⟶ Y) {U V : MarkedSSet.{u}}
        (j : U ⟶ V) (b : V.obj ⟶ S) : Prop :=
      Arrow.mk i.hom = Arrow.mk (Over.homMk j (MarkedSSet.hom_ext rfl) :
        MarkedSSetOver.mk U (j.hom ≫ b) ⟶ MarkedSSetOver.mk V b)
    let collapse : (Δ[1] : SSet.{u}) ⟶ Δ[0] := stdSimplex.σ 0
    let e02 := SSet.yonedaEquiv.symm (stdSimplex.edge.{u} 3 0 2 (by decide))
    let e13 := SSet.yonedaEquiv.symm (stdSimplex.edge.{u} 3 1 3 (by decide))
    let Q := pushout (e13 ≫ pushout.inr collapse e02) collapse
    let face (n : ℕ) : (Δ[2] : SSet.{u}) ⟶ Δ[n + 2] :=
      SSet.yonedaEquiv.symm (stdSimplex.triangle 0 1 (Fin.last _) (by simp) (Fin.le_last _))
    let cone (n : ℕ) (K : SSet.{u}) : simplicialLeftCone K ⟶ simplicialJoin Δ[n + 1] K :=
      (simplicialJoinFixedRight K).map
        (SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))))
    weakSaturation.{u} (C := over.FullSubcategory) fun _ _ i ↦
      (∃ b ∈ T, (∀ e, e ≫ b ∈ MS) ∧ liesOver i (markSubcomplexToSharp Λ[2, 1]) b) ∨
      (∃ b : Q ⟶ S, (∀ e, e ≫ b ∈ MS) ∧ (∀ σ, σ ≫ b ∈ T) ∧
        liesOver i (flatToSharp.app Q) b) ∨
      (∃ e ∈ MS, liesOver i (sharp.map (stdSimplex.δ (1 : Fin 2))) e) ∨
      someDiagram (fun K p ↦ liesOver i (sharp.map (simplicialLeftConeDiagram.app K)) p) ∨
      (∃ (n : ℕ) (b : Δ[n + 2] ⟶ S), stdSimplexInitialEdge (n + 1) ≫ b ∈ MS ∧
        face n ≫ b ∈ T ∧ liesOver i
          ((ofEdges Δ[n + 2] {stdSimplexInitialEdge (n + 1)}).comapHom Λ[n + 2, 0].ι) b) ∨
      (∃ (n : ℕ) (k : Fin (n + 1)) (b : Δ[n] ⟶ S), 0 < k ∧ k < Fin.last n ∧
        liesOver i (flat.map Λ[n, k].ι) b) ∨
      ∃ n : ℕ, someDiagram fun K p ↦ ∃ b : simplicialJoin Δ[n + 1] K ⟶ S,
        cone n K ≫ b = p ∧ liesOver i
          ((ofEdges _ (Set.range fun e : Δ[1] ⟶ simplicialLeftCone K ↦
            e ≫ cone n K)).comapHom ((simplicialJoinFixedRight K).map ∂Δ[n + 1].ι)) b
  ∀ (S S' : SSet.{u}) (M : Set ((Δ[1] : SSet.{u}) ⟶ S)) (T : Set ((Δ[2] : SSet.{u}) ⟶ S))
    (A : Type v) (K : A → SSet.{u}) (p : ∀ α, simplicialLeftCone (K α) ⟶ S)
    (M' : Set ((Δ[1] : SSet.{u}) ⟶ S')) (T' : Set ((Δ[2] : SSet.{u}) ⟶ S'))
    (B : Type w) (L : B → SSet.{u}) (q : ∀ β, simplicialLeftCone (L β) ⟶ S'),
    IsPattern S M T K p → IsPattern S' M' T' L q →
    ∀ {X Y : (OverPattern M).FullSubcategory} (f : X ⟶ Y)
      {X' Y' : (OverPattern M').FullSubcategory} (g : X' ⟶ Y'),
      Mono f.hom.left.hom → Mono g.hom.left.hom →
      anodyne M T (fun R ↦ ∃ α, R (K α) (p α)) f ∨
        anodyne M' T' (fun R ↦ ∃ β, R (L β) (q β)) g →
      let edges : Set ((Δ[1] : SSet.{u}) ⟶ S ⨯ S') :=
        {e | e ≫ prod.fst ∈ M ∧ e ≫ prod.snd ∈ M'}
      let triangles : Set ((Δ[2] : SSet.{u}) ⟶ S ⨯ S') :=
        {σ | σ ≫ prod.fst ∈ T ∧ σ ≫ prod.snd ∈ T'}
      let I := (A × S' _⦋0⦌) ⊕ (S _⦋0⦌ × B)
      let shape : I → SSet.{u} := Sum.elim (fun a ↦ K a.1) (fun b ↦ L b.2)
      let diagram : ∀ i : I, simplicialLeftCone (shape i) ⟶ S ⨯ S' :=
        Sum.rec (fun a ↦ prod.lift (p a.1) (SSet.const a.2))
          (fun b ↦ prod.lift (SSet.const b.1) (q b.2))
      let j := (Arrow.mk f.hom.left □ Arrow.mk g.hom.left).hom
      let b := prod.lift ((fst Y.obj.left Y'.obj.left).hom ≫ Y.obj.hom.hom)
        ((snd Y.obj.left Y'.obj.left).hom ≫ Y'.obj.hom.hom)
      let hb : ∀ e ∈ (Y.obj.left ⊗ Y'.obj.left).marked, e ≫ b ∈ edges := by
        intro e he
        simp only [edges, Set.mem_ofPred_eq, b, Category.assoc, prod.lift_fst, prod.lift_snd]
        exact ⟨by rw [← Category.assoc]; exact Y.property _ he.1,
          by rw [← Category.assoc]; exact Y'.property _ he.2⟩
      let i : (⟨MarkedSSetOver.mk _ (j.hom ≫ b), fun _ he ↦ hb _ (j.map_mem he)⟩ :
          (OverPattern edges).FullSubcategory) ⟶ ⟨MarkedSSetOver.mk _ b, hb⟩ :=
        ObjectProperty.homMk (Over.homMk j (MarkedSSet.hom_ext rfl))
      anodyne edges triangles (fun R ↦ ∃ a, R (shape a) (diagram a)) i

end HASpec
