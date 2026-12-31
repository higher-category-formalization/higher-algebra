module

public import HigherAlgebra.MarkedSimplicialSet.CategoricalPattern

/-!
# The product of two categorical patterns

Let `(MS, T, p)` and `(MS', T', q)` be categorical patterns on `S` and `S'`. Their product is a
categorical pattern on `S ⨯ S'`.

* An edge or a 2-simplex of `S ⨯ S'` belongs to the product pattern if both projections belong to
  the given patterns (`prodSimplices`).
* The diagrams are the diagrams of one pattern, with a constant second coordinate at a vertex of the
  other simplicial set (`prodPatternDiagram`).

The main result is `IsCategoricalPattern.prod`.
-/

@[expose] public section

open CategoryTheory Limits SSet
open HigherToposTheory (simplicialLeftCone)
open scoped Simplicial

universe u v w

namespace HigherAlgebra

variable {S S' : SSet.{u}}

/-- The maps `K ⟶ S ⨯ S'` with first projection in `U` and second projection in `U'`. -/
def prodSimplices {K : SSet.{u}} (U : Set (K ⟶ S)) (U' : Set (K ⟶ S')) : Set (K ⟶ S ⨯ S') :=
  {σ | σ ≫ prod.fst ∈ U ∧ σ ≫ prod.snd ∈ U'}

variable {A : Type v} {K : A → SSet.{u}} {B : Type w} {L : B → SSet.{u}}

variable (S S' K L) in
/-- The shapes of the diagrams of a product pattern. -/
abbrev prodPatternShape : (A × S' _⦋0⦌) ⊕ (S _⦋0⦌ × B) → SSet.{u} :=
  Sum.elim (fun a ↦ K a.1) fun b ↦ L b.2

/-- The diagrams of a product pattern: a diagram of one pattern and a constant map to the other
simplicial set. -/
noncomputable def prodPatternDiagram (p : ∀ α, simplicialLeftCone (K α) ⟶ S)
    (q : ∀ β, simplicialLeftCone (L β) ⟶ S') (i : (A × S' _⦋0⦌) ⊕ (S _⦋0⦌ × B)) :
    simplicialLeftCone (prodPatternShape S S' K L i) ⟶ S ⨯ S' :=
  Sum.rec (fun a ↦ prod.lift (p a.1) (SSet.const a.2))
    (fun b ↦ prod.lift (SSet.const b.1) (q b.2)) i

/-- If `U` and `U'` contain the degenerate simplices, then so does `prodSimplices U U'`. -/
theorem mem_prodSimplices_of_degenerate {n : ℕ} {U : Set ((Δ[n] : SSet.{u}) ⟶ S)}
    {U' : Set ((Δ[n] : SSet.{u}) ⟶ S')} (hU : ∀ σ, SSet.yonedaEquiv σ ∈ S.degenerate n → σ ∈ U)
    (hU' : ∀ σ, SSet.yonedaEquiv σ ∈ S'.degenerate n → σ ∈ U') (σ : (Δ[n] : SSet.{u}) ⟶ S ⨯ S')
    (hσ : SSet.yonedaEquiv σ ∈ (S ⨯ S').degenerate n) : σ ∈ prodSimplices U U' :=
  ⟨hU _ (by rw [yonedaEquiv_comp]; exact degenerate_app_apply hσ _),
    hU' _ (by rw [yonedaEquiv_comp]; exact degenerate_app_apply hσ _)⟩

/-- A map `a ≫ prod.lift f g` belongs to `prodSimplices U U'` if and only if `a ≫ f` belongs to `U`
and `a ≫ g` belongs to `U'`. -/
theorem comp_lift_mem_prodSimplices_iff {K Y : SSet.{u}} {U : Set (K ⟶ S)} {U' : Set (K ⟶ S')}
    (a : K ⟶ Y) (f : Y ⟶ S) (g : Y ⟶ S') :
    a ≫ prod.lift f g ∈ prodSimplices U U' ↔ a ≫ f ∈ U ∧ a ≫ g ∈ U' := by
  rw [prodSimplices, Set.mem_ofPred_eq, Category.assoc, Category.assoc, prod.lift_fst,
    prod.lift_snd]

/-- A constant simplex of positive dimension is degenerate. -/
private theorem yonedaEquiv_const_mem_degenerate {X : SSet.{u}} (x : X _⦋0⦌) (n : ℕ) :
    SSet.yonedaEquiv (SSet.const x : (Δ[n + 1] : SSet.{u}) ⟶ X) ∈ X.degenerate (n + 1) :=
  ⟨0, n.succ_pos, SimplexCategory.const _ _ 0, x, rfl⟩

/-- The product of two categorical patterns is a categorical pattern. -/
theorem IsCategoricalPattern.prod {MS : Set ((Δ[1] : SSet.{u}) ⟶ S)}
    {T : Set ((Δ[2] : SSet.{u}) ⟶ S)} {p : ∀ α, simplicialLeftCone (K α) ⟶ S}
    {MS' : Set ((Δ[1] : SSet.{u}) ⟶ S')} {T' : Set ((Δ[2] : SSet.{u}) ⟶ S')}
    {q : ∀ β, simplicialLeftCone (L β) ⟶ S'} (hp : IsCategoricalPattern S MS T K p)
    (hq : IsCategoricalPattern S' MS' T' L q) :
    IsCategoricalPattern (S ⨯ S') (prodSimplices MS MS') (prodSimplices T T')
      (prodPatternShape S S' K L) (prodPatternDiagram p q) := by
  refine ⟨mem_prodSimplices_of_degenerate hp.1 hq.1,
    mem_prodSimplices_of_degenerate hp.2.1 hq.2.1, ?_⟩
  rintro (⟨α, s'⟩ | ⟨s, β⟩)
  · exact ⟨fun e ↦ (comp_lift_mem_prodSimplices_iff e _ _).2
        ⟨(hp.2.2 α).1 e, hq.1 _ (yonedaEquiv_const_mem_degenerate s' 0)⟩,
      fun σ ↦ (comp_lift_mem_prodSimplices_iff σ _ _).2
        ⟨(hp.2.2 α).2 σ, hq.2.1 _ (yonedaEquiv_const_mem_degenerate s' 1)⟩⟩
  · exact ⟨fun e ↦ (comp_lift_mem_prodSimplices_iff e _ _).2
        ⟨hp.1 _ (yonedaEquiv_const_mem_degenerate s 0), (hq.2.2 β).1 e⟩,
      fun σ ↦ (comp_lift_mem_prodSimplices_iff σ _ _).2
        ⟨hp.2.1 _ (yonedaEquiv_const_mem_degenerate s 1), (hq.2.2 β).2 σ⟩⟩

end HigherAlgebra
