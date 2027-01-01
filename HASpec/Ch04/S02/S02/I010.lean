module

public import HASpec.Ch04.S02.S02.I012

@[expose] public section

open CategoryTheory HigherAlgebra SSet
open HASpec.Ch04S05S01
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Definition 4.2.2.10 (p. 516). For a fibration of ∞-operads
`q : O^⊗ ⟶ LM^⊗` exhibiting `M = O_m` as weakly enriched over `O_a^⊗`,
`WeaklyEnriched.aInfLeftModules q` is the full subcategory of maps over `γ`
satisfying the three conditions of `WeaklyEnriched.IsAInfModule`.

We present maps over Cut into `O_a^⊗ = O^⊗ ×_{LM^⊗} Assoc^⊗` as maps into
`O^⊗` over Cut followed by the full inclusion of Assoc into LM. Restriction
at 1 gives the forgetful functor to these A∞-algebras. Its strict fiber at
each algebra `A` is the ∞-category of left A∞-modules over `A` in `M`. -/
def AInfLeftModulesOverWeakEnrichment : Prop :=
  ∀ (O : SSet.{u}) [O.Quasicategory] (q : O ⟶ lmNerve.{u}),
    WeaklyEnriched.IsOperadFibration lmProj q →
    let modules := WeaklyEnriched.aInfLeftModules q
    let algebras := WeaklyEnriched.mapsOver (cutMap ≫ assocToLMMap) q
      (WeaklyEnriched.IsAInfAlgebra (q ≫ lmProj))
    Nonempty (modules : SSet.{u}).Quasicategory ∧
    Nonempty (algebras : SSet.{u}).Quasicategory ∧
    ∃ restrict : (modules : SSet.{u}) ⟶ (algebras : SSet.{u}),
      restrict ≫ algebras.ι = modules.ι ≫
        overMappingSpacePrecomp _ _ deltaOpInclOne deltaOpInclOne_comp_γMap q ∧
      ∀ A : (algebras : SSet.{u}) _⦋0⦌,
        Nonempty (strictPullback restrict
          (SSet.const A : (Δ[0] : SSet.{u}) ⟶ (algebras : SSet.{u}))).Quasicategory

end HASpec
