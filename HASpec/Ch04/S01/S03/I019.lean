module

public import HASpec.Ch04.S02.S02.I012

open CategoryTheory HigherAlgebra MonoidalClosed SSet
open HASpec.Ch04S05S01 HASpec.WeaklyEnriched
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence)

universe u

/-- Higher Algebra, Proposition 4.1.3.19 (September 2017, p. 468).
For a fibration of ∞-operads over the associative operad, restriction along
Cut induces an equivalence from algebras to A∞-algebras.

Both mapping categories are over the associative operad. An algebra is a
section which is a map of ∞-operads. On the other side we use the full
subcategory described in Variant 4.1.3.18. The equation on inclusions
specifies precomposition on the entire functor category. -/
@[expose] public def HASpec.algebrasAInfinityComparison : Prop :=
  ∀ (O : SSet.{u}) [O.Quasicategory] (q : O ⟶ assocNerve.{u}),
    IsOperadFibration assocProj q →
      let P := isOperadMap assocProj (q ≫ assocProj)
      let Q := IsAInfAlgebra (q ≫ assocProj)
      ∃ θ : (mapsOver (𝟙 assocNerve) q P : SSet.{u}) ⟶ (mapsOver cutMap q Q : SSet.{u}),
        θ ≫ mapsOverInclusion cutMap q Q =
          mapsOverInclusion (𝟙 assocNerve) q P ≫ (pre cutMap).app O ∧
        IsCategoricalEquivalence θ
