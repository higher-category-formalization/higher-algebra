module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.GeometricEnrichedComparison
public import HigherToposTheory.Chapter1.SimplicialOvercategories
public import HigherToposTheory.Chapter2.CocartesianEdges

@[expose] public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory (fullSubcategory simplicialOvercategoryHomEquiv
  simplicialOvercategoryProjection)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence)
open LeanFormalizations.Quasicategories (simplicialJoin simplicialJoinBifunctor)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Lemma 3.1.2.5 (p. 332). Let `C` be a quasicategory
containing a full subcategory `C⁰`, and let `σ : Δ^n ⟶ C` be a nondegenerate
simplex disjoint from `C⁰`. Let `K ⊆ C` be the simplicial subset of simplices
`τ : Δ^m ⟶ C` admitting a map `α : Δ^m ⟶ Δ¹` such that `τ|_{α⁻¹(0)}` factors
through `C⁰` and `τ|_{α⁻¹(1)}` factors through `σ`, and let `K₀ ⊆ K` be the
simplicial subset where `τ|_{α⁻¹(1)}` factors through `∂σ : ∂Δ^n ⟶ C`. Writing
`C⁰_{/σ} = C⁰ ×_C C_{/σ}`, the induced map
`K₀ ⨿_{C⁰_{/σ} ⋆ ∂Δ^n} (C⁰_{/σ} ⋆ Δ^n) ⟶ K` is a Joyal trivial cofibration
(monomorphism and categorical equivalence). -/
def simplexSliceJoinTrivialCofibration : Prop :=
  ∀ (C : SSet.{u}) [C.Quasicategory] (P : ObjectProperty C.HomotopyCategory)
    (n : ℕ) (σ : (Δ[n] : SSet.{u}) ⟶ C),
    let C0 := fullSubcategory C P
    SSet.yonedaEquiv σ ∈ C.nonDegenerate n →
    (∀ v : (Δ[n] : SSet.{u}) _⦋0⦌, σ.app (op ⦋0⦌) v ∉ C0.obj (op ⦋0⦌)) →
    let factors0 {m : SimplexCategory} (α : m ⟶ ⦋1⦌) (τ : C.obj (op m)) : Prop :=
      ∃ u₀ : pullback (stdSimplex.map α)
          (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ⟶
          (C0 : SSet.{u}),
        u₀ ≫ C0.ι = pullback.fst _ _ ≫ SSet.yonedaEquiv.symm τ
    let factors1 {m : SimplexCategory} (α : m ⟶ ⦋1⦌) (τ : C.obj (op m)) : Prop :=
      ∃ u₁ : pullback (stdSimplex.map α)
          (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ⟶
          (Δ[n] : SSet.{u}),
        u₁ ≫ σ = pullback.fst _ _ ≫ SSet.yonedaEquiv.symm τ
    let factors1Bdry {m : SimplexCategory} (α : m ⟶ ⦋1⦌) (τ : C.obj (op m)) : Prop :=
      ∃ u₁ : pullback (stdSimplex.map α)
          (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ⟶
          (∂Δ[n] : SSet.{u}),
        u₁ ≫ (boundary n).ι ≫ σ = pullback.fst _ _ ≫ SSet.yonedaEquiv.symm τ
    let K : C.Subcomplex :=
      { obj d := {τ | ∃ α : d.unop ⟶ ⦋1⦌, factors0 α τ ∧ factors1 α τ}
        map g τ hτ := by
          obtain ⟨α, ⟨u₀, hu₀⟩, ⟨u₁, hu₁⟩⟩ := hτ
          refine ⟨g.unop ≫ α, ?_, ?_⟩
          · refine ⟨pullback.lift (pullback.fst _ _ ≫ stdSimplex.map g.unop) (pullback.snd _ _)
                (by rw [Category.assoc, ← Functor.map_comp, pullback.condition]) ≫ u₀, ?_⟩
            rw [Category.assoc, hu₀, pullback.lift_fst_assoc, Category.assoc,
              SSet.yonedaEquiv_symm_naturality_left, Quiver.Hom.op_unop]
          · refine ⟨pullback.lift (pullback.fst _ _ ≫ stdSimplex.map g.unop) (pullback.snd _ _)
                (by rw [Category.assoc, ← Functor.map_comp, pullback.condition]) ≫ u₁, ?_⟩
            rw [Category.assoc, hu₁, pullback.lift_fst_assoc, Category.assoc,
              SSet.yonedaEquiv_symm_naturality_left, Quiver.Hom.op_unop] }
    let K0 : C.Subcomplex :=
      { obj d := {τ | ∃ α : d.unop ⟶ ⦋1⦌, factors0 α τ ∧ factors1Bdry α τ}
        map g τ hτ := by
          obtain ⟨α, ⟨u₀, hu₀⟩, ⟨u₁, hu₁⟩⟩ := hτ
          refine ⟨g.unop ≫ α, ?_, ?_⟩
          · refine ⟨pullback.lift (pullback.fst _ _ ≫ stdSimplex.map g.unop) (pullback.snd _ _)
                (by rw [Category.assoc, ← Functor.map_comp, pullback.condition]) ≫ u₀, ?_⟩
            rw [Category.assoc, hu₀, pullback.lift_fst_assoc, Category.assoc,
              SSet.yonedaEquiv_symm_naturality_left, Quiver.Hom.op_unop]
          · refine ⟨pullback.lift (pullback.fst _ _ ≫ stdSimplex.map g.unop) (pullback.snd _ _)
                (by rw [Category.assoc, ← Functor.map_comp, pullback.condition]) ≫ u₁, ?_⟩
            rw [Category.assoc, hu₁, pullback.lift_fst_assoc, Category.assoc,
              SSet.yonedaEquiv_symm_naturality_left, Quiver.Hom.op_unop] }
    let C0Over := pullback C0.ι (simplicialOvercategoryProjection σ)
    let ev : simplicialJoin C0Over (Δ[n] : SSet.{u}) ⟶ C :=
      (simplicialOvercategoryHomEquiv σ C0Over (pullback.snd _ _)).val
    let a : simplicialJoin C0Over (∂Δ[n] : SSet.{u}) ⟶ simplicialJoin C0Over (Δ[n] : SSet.{u}) :=
      simplicialJoinBifunctor.map (𝟙 C0Over, (boundary n).ι)
    ∃ (b : simplicialJoin C0Over (∂Δ[n] : SSet.{u}) ⟶ (K0 : SSet.{u}))
      (i : pushout a b ⟶ (K : SSet.{u})),
      b ≫ K0.ι = a ≫ ev ∧
      pushout.inl a b ≫ i ≫ K.ι = ev ∧
      pushout.inr a b ≫ i ≫ K.ι = K0.ι ∧
      Mono i ∧ IsCategoricalEquivalence i

end HASpec
