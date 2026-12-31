module

public import HASpec.Ch02.S02.S04.I011
import HigherAlgebra.Localization.FiberwiseReflection

public section

open CategoryTheory HigherAlgebra.Localization HigherAlgebra.Quasicategory Limits MonoidalCategory
  Opposite SSet
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration IsEquivalenceEdge
  IsQuasicategoryLeftAdjoint fullSubcategory)
open HigherToposTheory.PresentableFibrations (strictFiber)
open scoped Simplicial

universe u

namespace HABook

/-- Higher Algebra, Lemma 2.2.4.11 (p. 213). -/
theorem reflectiveSubcategoryCocartesian : HASpec.reflectiveSubcategoryCocartesian.{u} := by
  dsimp only [HASpec.reflectiveSubcategoryCocartesian]
  intro C D _ _ p hp P L hL hTrans
  let part (d : D _⦋0⦌) : ObjectProperty (strictFiber p d).HomotopyCategory :=
    fun c ↦ P (HomotopyCategory.mk ((pullback.fst p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)).app
      (op ⦋0⦌) (HomotopyCategory.objEquiv c)))
  have hpart : part = fiberProperty p P := by
    funext d
    ext c
    induction c using HomotopyCategory.rec with
    | mk c => rfl
  have key (Q : ∀ d : D _⦋0⦌, ObjectProperty (strictFiber p d).HomotopyCategory)
      (hQ : Q = fiberProperty p P)
      (L : ∀ d : D _⦋0⦌, strictFiber p d ⟶ (fullSubcategory (strictFiber p d) (Q d) : SSet.{u}))
      (hL : ∀ d : D _⦋0⦌,
        IsQuasicategoryLeftAdjoint (L d) (fullSubcategory (strictFiber p d) (Q d)).ι)
      (hTrans : ∀ (d d' : D _⦋0⦌) (g : Edge d d')
        (F : strictFiber p d ⟶ strictFiber p d') (H : strictFiber p d ⊗ (Δ[1] : SSet.{u}) ⟶ C),
        (ι₀ ≫ H = pullback.fst p (SSet.const d) ∧
          ι₁ ≫ H = F ≫ pullback.fst p (SSet.const d') ∧
          H ≫ p = CartesianMonoidalCategory.snd _ _ ≫ SSet.yonedaEquiv.symm g.edge ∧
          ∀ c : (strictFiber p d) _⦋0⦌,
            IsCocartesianEdge p (CartesianMonoidalCategory.lift (SSet.const c) (𝟙 _) ≫ H)) →
        ∀ u : (Δ[1] : SSet.{u}) ⟶ strictFiber p d,
          IsEquivalenceEdge (u ≫ L d) → IsEquivalenceEdge ((u ≫ F) ≫ L d')) :
      IsCocartesianFibration ((fullSubcategory C P).ι ≫ p) ∧
      ∀ (d d' : D _⦋0⦌) (g : Edge d d') (F : strictFiber p d ⟶ strictFiber p d')
        (H : strictFiber p d ⊗ (Δ[1] : SSet.{u}) ⟶ C),
        (ι₀ ≫ H = pullback.fst p (SSet.const d) ∧
          ι₁ ≫ H = F ≫ pullback.fst p (SSet.const d') ∧
          H ≫ p = CartesianMonoidalCategory.snd _ _ ≫ SSet.yonedaEquiv.symm g.edge ∧
          ∀ c : (strictFiber p d) _⦋0⦌,
            IsCocartesianEdge p (CartesianMonoidalCategory.lift (SSet.const c) (𝟙 _) ≫ H)) →
        ∀ (f : (Δ[1] : SSet.{u}) ⟶ (fullSubcategory C P : SSet.{u})) (c : (strictFiber p d) _⦋0⦌),
          f ≫ (fullSubcategory C P).ι ≫ p = SSet.yonedaEquiv.symm g.edge →
          (pullback.fst p (SSet.const d)).app (op ⦋0⦌) c =
            (f ≫ (fullSubcategory C P).ι).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) →
          (∃ α : (Δ[1] : SSet.{u}) ⟶ strictFiber p d',
            ∃ σ : (Δ[2] : SSet.{u}) ⟶ C,
              stdSimplex.δ 2 ≫ σ = CartesianMonoidalCategory.lift (SSet.const c) (𝟙 _) ≫ H ∧
              stdSimplex.δ 0 ≫ σ = α ≫ pullback.fst p (SSet.const d') ∧
              stdSimplex.δ 1 ≫ σ = f ≫ (fullSubcategory C P).ι ∧
              σ ≫ p = stdSimplex.σ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm g.edge) ∧
          ∀ α : (Δ[1] : SSet.{u}) ⟶ strictFiber p d',
            (∃ σ : (Δ[2] : SSet.{u}) ⟶ C,
              stdSimplex.δ 2 ≫ σ = CartesianMonoidalCategory.lift (SSet.const c) (𝟙 _) ≫ H ∧
              stdSimplex.δ 0 ≫ σ = α ≫ pullback.fst p (SSet.const d') ∧
              stdSimplex.δ 1 ≫ σ = f ≫ (fullSubcategory C P).ι ∧
              σ ≫ p = stdSimplex.σ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm g.edge) →
            (IsCocartesianEdge ((fullSubcategory C P).ι ≫ p) f ↔ IsEquivalenceEdge (α ≫ L d')) := by
    subst hQ
    have hTrans' : ∀ (d d' : D _⦋0⦌) (g : Edge d d')
        (F : strictFiber p d ⟶ strictFiber p d') (H : strictFiber p d ⊗ (Δ[1] : SSet.{u}) ⟶ C),
        IsEdgeTransport p g F H →
        ∀ u : (Δ[1] : SSet.{u}) ⟶ strictFiber p d,
          IsEquivalenceEdge (u ≫ L d) → IsEquivalenceEdge ((u ≫ F) ≫ L d') :=
      fun d d' g F H hT u hu ↦ hTrans d d' g F H
        ⟨hT.ι₀_comp, hT.ι₁_comp, hT.comp_eq, hT.isCocartesianEdge⟩ u hu
    refine ⟨isCocartesianFibration_of_fiberwise_leftAdjoint hp hL hTrans',
      fun d d' g F H hT f c hfp hc ↦ ?_⟩
    have hT' : IsEdgeTransport p g F H := ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2⟩
    refine ⟨?_, fun α ⟨σ, hσ₂, hσ₀, hσ₁, hσp⟩ ↦
      isCocartesianEdge_iff_of_fiberwise_leftAdjoint hp hL hTrans' hT' hfp hc hσ₂ hσ₀ hσ₁ hσp⟩
    obtain ⟨α, σ, hσ₂, hσ₀, hσ₁, hσp⟩ := exists_induced_edge_of_isEdgeTransport hT' c hfp hc
    exact ⟨α, σ, hσ₂, hσ₀, hσ₁, hσp⟩
  exact key part hpart L hL hTrans

end HABook
