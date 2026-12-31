module

public import HigherAlgebra.Excision.Defs
public import HigherAlgebra.FiniteSpaces.Defs
public import HigherAlgebra.Spectra.Defs
public import HigherAlgebra.Spectra.Evaluation.Defs
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter4.FiniteColimits
public import HigherToposTheory.Chapter6.SmallLimitReduction
public import LeanFormalizations.Quasicategories.InitialObjects
import HigherAlgebra.Excision.ChangeOfSource
import HigherAlgebra.Excision.Interchange
import HigherAlgebra.Excision.StableReducedExcisive
import HigherAlgebra.Spectra.StabilityEvaluation
import HigherAlgebra.Stable.FiniteLimits
import HigherToposTheory.Chapter2.InfinityColimits
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences

/-!
# Universal property of spectrum objects and excisive functors

[Higher Algebra, Proposition 1.4.2.22](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=147).
For a pointed quasicategory `C` admitting pushouts and a quasicategory `D` with a final object
and pullbacks, postcomposition with evaluation `Ω∞ : Sp(D) ⟶ D` at any pointed zero-sphere
induces a categorical equivalence `Exc_*(C, Sp(D)) ⟶ Exc_*(C, D)`.

By variable interchange (`HigherAlgebra.Excision.reducedExcisiveSwapIso_hom_evalAtVertex`),
postcomposition with `Ω∞` on `Exc_*(C, Sp(D))` corresponds strictly to evaluation
`Ω∞ : Sp(E) ⟶ E` on `E = Exc_*(C, D)`. Since `E` is stable
(`HigherAlgebra.Excision.isStable_reducedExcisiveFunctors`), Proposition 1.4.2.21
(`HigherAlgebra.Spectra.isStableQuasicategory_iff_isCategoricalEquivalence_omegaInfinity`)
implies that `Ω∞ : Sp(E) ⟶ E` is a categorical equivalence.
-/

public section

open CategoryTheory MonoidalClosed SSet HigherToposTheory
open HigherAlgebra.Excision HigherAlgebra.FiniteSpaces HigherAlgebra.Stable
open LeanFormalizations.Quasicategories (IsFinal IsPointed)
open scoped Simplicial

universe u

namespace HigherAlgebra.Spectra

/-- **Higher Algebra, Proposition 1.4.2.22.** For a pointed quasicategory `C` admitting pushouts
and a quasicategory `D` with a final object and pullbacks, postcomposition with `Ω∞ : Sp(D) ⟶ D`
at any pointed zero-sphere induces a categorical equivalence `Exc_*(C, Sp(D)) ⟶ Exc_*(C, D)`. -/
theorem exists_categoricalEquivalence_reducedExcisive_spectrumObjects
    {C D : SSet.{u + 1}} [C.Quasicategory] [D.Quasicategory]
    (hC : IsPointed C) (hc : AdmitsPushouts C)
    (ht : ∃ t, IsFinal D t) (hp : AdmitsPullbacks D)
    {s0 : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌} (hs0 : IsZeroSphere s0) :
    let Ωinf : (spectrumObjects D : SSet.{u + 1}) ⟶ D :=
      (spectrumObjects D).ι ≫ evalAtVertex s0 D
    let E₁ := reducedExcisiveFunctors C (spectrumObjects D : SSet.{u + 1})
    let E₂ := reducedExcisiveFunctors C D
    ∃ θ : (E₁ : SSet.{u + 1}) ⟶ (E₂ : SSet.{u + 1}),
      θ ≫ E₂.ι = E₁.ι ≫ (ihom C).map Ωinf ∧
      SimplicialMap.IsCategoricalEquivalence θ := by
  intro Ωinf E₁ E₂
  let P : SSet.{u + 1} := pointedFiniteSpaces.{u}
  let : (E₂ : SSet.{u + 1}).Quasicategory := quasicategory_reducedExcisiveFunctors C D
  let swap := reducedExcisiveSwapIso C P ht hp
  let θ : (E₁ : SSet.{u + 1}) ⟶ (E₂ : SSet.{u + 1}) :=
    swap.hom ≫ (spectrumObjects (E₂ : SSet.{u + 1})).ι ≫ evalAtVertex s0 (E₂ : SSet.{u + 1})
  refine ⟨θ, ?_, ?_⟩
  · dsimp only [θ, Ωinf, E₁, E₂, swap, spectrumObjects]
    rw [Category.assoc, Category.assoc]
    exact reducedExcisiveSwapIso_hom_evalAtVertex C P ht hp s0
  · have hStab : IsStable (E₂ : SSet.{u + 1}) :=
      isStable_reducedExcisiveFunctors hC hc ht hp
    have hLim : ∀ (J : SSet.{u + 1}) [J.Finite] (p : J ⟶ (E₂ : SSet.{u + 1})),
        ∃ q : simplicialLeftCone J ⟶ (E₂ : SSet.{u + 1}),
          simplicialLeftConeDiagram.app J ≫ q = p ∧ IsLimitDiagram q := fun J _ p => by
      obtain ⟨c, hc⟩ := hStab.exists_isInfinityLimit p
      exact ⟨(simplicialOvercategoryVertexEquiv p c).1, (simplicialOvercategoryVertexEquiv p c).2,
        (isInfinityLimit_iff_isLimitDiagram p c).1 hc⟩
    have hSwap : SimplicialMap.IsCategoricalEquivalence swap.hom :=
      SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences swap.hom
        (categoricalEquivalences.of_isIso swap.hom)
    have hΩ : SimplicialMap.IsCategoricalEquivalence
        (omegaInfinity (E₂ : SSet.{u + 1}) ⟨s0, hs0⟩) :=
      (isStableQuasicategory_iff_isCategoricalEquivalence_omegaInfinity (E₂ : SSet.{u + 1})
        hLim ⟨s0, hs0⟩).1 (isStable_iff_isStableQuasicategory.1 hStab)
    exact hSwap.comp hΩ

end HigherAlgebra.Spectra
