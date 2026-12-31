module

public import HigherToposTheory.Chapter1.SimplicialCones

@[expose] public section

open CategoryTheory Limits SSet
open HigherToposTheory (simplicialLeftCone)
open scoped Simplicial

universe u v w

namespace HASpec

/-- Higher Algebra, Definition B.1.8. The product of two categorical patterns marks an edge
and distinguishes a triangle exactly when both projections do so. For each diagram in either
factor, the other coordinate is constant at any vertex of the other factor.

As in B.0.19, a pattern contains the degenerate edges and triangles, and each of its diagrams
preserves the specified simplices. The sum indexes the printed union of the two families,
retaining the original cone domains. The two index types may lie in independent universes. -/
def categoricalPatternProduct : Prop :=
  let containsDegenerate {S : SSet.{u}} (n : ℕ) (U : Set ((Δ[n] : SSet.{u}) ⟶ S)) : Prop :=
    ∀ σ, SSet.yonedaEquiv σ ∈ S.degenerate n → σ ∈ U
  let respects {S : SSet.{u}} (M : Set ((Δ[1] : SSet.{u}) ⟶ S))
      (T : Set ((Δ[2] : SSet.{u}) ⟶ S)) {K : SSet.{u}} (p : simplicialLeftCone K ⟶ S) : Prop :=
    (∀ e, e ≫ p ∈ M) ∧ ∀ σ, σ ≫ p ∈ T
  ∀ (S S' : SSet.{u}) (M : Set ((Δ[1] : SSet.{u}) ⟶ S)) (T : Set ((Δ[2] : SSet.{u}) ⟶ S))
    (A : Type v) (K : A → SSet.{u}) (p : ∀ α, simplicialLeftCone (K α) ⟶ S)
    (M' : Set ((Δ[1] : SSet.{u}) ⟶ S')) (T' : Set ((Δ[2] : SSet.{u}) ⟶ S'))
    (B : Type w) (L : B → SSet.{u}) (q : ∀ β, simplicialLeftCone (L β) ⟶ S'),
    (containsDegenerate 1 M ∧ containsDegenerate 2 T ∧ ∀ α, respects M T (p α)) →
    (containsDegenerate 1 M' ∧ containsDegenerate 2 T' ∧ ∀ β, respects M' T' (q β)) →
    let edges : Set ((Δ[1] : SSet.{u}) ⟶ S ⨯ S') :=
      {e | e ≫ prod.fst ∈ M ∧ e ≫ prod.snd ∈ M'}
    let triangles : Set ((Δ[2] : SSet.{u}) ⟶ S ⨯ S') :=
      {σ | σ ≫ prod.fst ∈ T ∧ σ ≫ prod.snd ∈ T'}
    let I := (A × S' _⦋0⦌) ⊕ (S _⦋0⦌ × B)
    let shape : I → SSet.{u} := Sum.elim (fun a ↦ K a.1) (fun b ↦ L b.2)
    let diagram : ∀ i : I, simplicialLeftCone (shape i) ⟶ S ⨯ S'
      | .inl (α, s') => prod.lift (p α) (SSet.const s')
      | .inr (s, β) => prod.lift (SSet.const s) (q β)
    containsDegenerate 1 edges ∧ containsDegenerate 2 triangles ∧
      ∀ i, respects edges triangles (diagram i)

end HASpec
