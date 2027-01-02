module

public import HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams
public import HigherToposTheory.Chapter5.CocompletionInclusionAdjoint
public import HigherToposTheory.Chapter5.ConeCylinderComparison
public import HigherToposTheory.Chapter5.PresentableFibrationClassifiers
public import HigherToposTheory.Chapter5.PresentableRightLimitSections
public import HigherToposTheory.Chapter6.FiniteLimitColimitRelations

/-!
# Colimit comparison data for coCartesian fibrations

Given a coCartesian fibration `q : X ⟶ S` over a quasicategory `S`, a class of indexing shapes
`𝒦`, and a fiberwise functor property `P_fib`, this module defines a general
`ColimitComparisonDatum` presenting a colimit cocone `colimBarK : S↑ ⋆ Δ⁰ ⟶ Cat_∞(𝒦)`, its
classified coCartesian fibration `q_cone : Y_cone ⟶ S ⋆ Δ⁰`, a coCartesian-edge-preserving
comparison `Θ : X ⟶ Y_cone` satisfying the universal property on every strict fiber, and a
coCartesian pushforward cylinder realizing `mu : X ⟶ (Y_cone)_∞`.
-/

@[expose] public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory
open HigherToposTheory.CocompletionInclusionAdjoint
open HigherToposTheory.FiniteLimitColimit (functorSubcategory)
open HigherToposTheory.PresentableFibrations (strictFiber)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence)
open scoped Simplicial

universe u

namespace HigherAlgebra.RelativeTensor.BarUniversalProperty

/-- Vertex `0` of `Δ[1]`, as a 0-simplex. -/
noncomputable abbrev deltaOneZero : (Δ[1] : SSet.{u}) _⦋0⦌ :=
  (stdSimplex.δ (1 : Fin 2)).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))

/-- Vertex `1` of `Δ[1]`, as a 0-simplex. -/
noncomputable abbrev deltaOneOne : (Δ[1] : SSet.{u}) _⦋0⦌ :=
  (stdSimplex.δ (0 : Fin 2)).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))

/-- A colimit cocone in `Cat_∞(𝒦)` presented by a coCartesian fibration `q_cone` over `S ⋆ Δ⁰`,
together with a comparison map `Θ : X ⟶ Y_cone` from a coCartesian fibration `q : X ⟶ S` and a
coCartesian pushforward cylinder realizing `mu : X ⟶ (Y_cone)_∞`. -/
structure ColimitComparisonDatum (𝒦 : ObjectProperty SSet.{u})
    {X S : SSet.{u}} (q : X ⟶ S) where
  barK : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ catInfinityColimit.{u} 𝒦
  colimBarK : simplicialRightCone ((SSet.uliftFunctor.{u + 1, u}).obj S) ⟶
    catInfinityColimit.{u} 𝒦
  Y_cone : SSet.{u}
  [qcat_Y_cone : Y_cone.Quasicategory]
  q_cone : Y_cone ⟶ simplicialRightCone S
  Θ : X ⟶ Y_cone
  mu : X ⟶ strictFiber q_cone (simplicialRightConeVertex S)
  pushforward : (Δ[1] : SSet.{u}) ⊗ X ⟶ Y_cone

/-- Conditions characterizing a valid `ColimitComparisonDatum` relative to a fiberwise functor
predicate `P_fib`. -/
def IsColimitComparisonDatum (𝒦 : ObjectProperty SSet.{u})
    {X S : SSet.{u}} (q : X ⟶ S)
    (P_fib : ∀ (s : S _⦋0⦌) (E : SSet.{u}), (strictFiber q s ⟶ E) → Prop)
    (D : ColimitComparisonDatum 𝒦 q) : Prop :=
  let S_up := (SSet.uliftFunctor.{u + 1, u}).obj S
  let i := simplicialRightConeDiagram.app S
  ClassifiesCocartesianFibration D.q_cone
    ((uliftRightConeIso.{u, u + 1} S).hom ≫
      D.colimBarK ≫ catInfinityColimitToCatInfinity 𝒦) ∧
  simplicialRightConeDiagram.app S_up ≫ D.colimBarK = D.barK ∧
  IsColimitDiagram D.colimBarK ∧
  D.Θ ≫ D.q_cone = q ≫ i ∧
  (∀ e : (Δ[1] : SSet.{u}) ⟶ X,
    IsCocartesianEdge q e → IsCocartesianEdge D.q_cone (e ≫ D.Θ)) ∧
  (∀ (hΘ : D.Θ ≫ D.q_cone = q ≫ i) (s : S _⦋0⦌)
    (E : SSet.{u}) [E.Quasicategory], AdmitsColimitsIndexedBy 𝒦 E →
      let Y_s := strictFiber D.q_cone (i.app (op ⦋0⦌) s)
      let Θ_s := CartesianSections.fiberMap q hΘ s
      ∃ φ : (functorSubcategory Y_s E (PreservesColimitsIndexedBy 𝒦) : SSet.{u}) ⟶
          (functorSubcategory (strictFiber q s) E (P_fib s E) : SSet.{u}),
        φ ≫ (functorSubcategory (strictFiber q s) E (P_fib s E)).ι =
          (functorSubcategory Y_s E (PreservesColimitsIndexedBy 𝒦)).ι ≫
            (MonoidalClosed.pre Θ_s).app E ∧
        IsCategoricalEquivalence φ) ∧
  D.pushforward ≫ D.q_cone = (𝟙 (Δ[1] : SSet.{u}) ⊗ₘ q) ≫ coneCylinderCollapse S ∧
  lift (SSet.const deltaOneZero) (𝟙 X) ≫ D.pushforward = D.Θ ∧
  lift (SSet.const deltaOneOne) (𝟙 X) ≫ D.pushforward = D.mu ≫ pullback.fst _ _ ∧
  (∀ x : X _⦋0⦌,
    IsCocartesianEdge D.q_cone
      (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const x) ≫ D.pushforward))

end HigherAlgebra.RelativeTensor.BarUniversalProperty
