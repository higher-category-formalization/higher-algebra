module

public import HigherAlgebra.Excision.Defs
public import HigherToposTheory.Chapter4.FiniteColimits
public import HigherToposTheory.Chapter5.LiteralPresentableSections
public import LeanFormalizations.Quasicategories.InitialObjects

open CategoryTheory MonoidalClosed SSet HigherToposTheory
open HigherToposTheory.LiteralPresentableSections (IsAccessibleLocalization)
open LeanFormalizations.Quasicategories (IsPointed)
open HigherAlgebra.Excision

universe u

/-- Higher Algebra, Remark 1.4.2.4 (p. 141). Let `C` be small and pointed with finite
colimits and let `D` be presentable. The reduced functors, the excisive functors and
their intersection are accessible localizations of the functor category. Each of
the three is presentable.

We work in universe `u + 1` with smallness relative to `u`. The source is degreewise
`u`-small. For each subcomplex we require equality with the full subcategory of a
replete object property. Its inclusion has a left adjoint such that the resulting
localization endofunctor preserves small κ-filtered colimits for some small regular
cardinal κ. This is the accessible localization predicate of the pinned HTT library. -/
@[expose] public def HASpec.excisionAccessibleLocalizations : Prop :=
  ∀ (C D : SSet.{u + 1}) [C.Quasicategory] [D.Quasicategory] [FunctorToTypes.Small.{u} C],
    IsPointed C → AdmitsFiniteColimits C → IsPresentableQuasicategory.{u, u + 1} D →
      let FunCD := (ihom C).obj D
      let Localized (A : FunCD.Subcomplex) : Prop :=
        (∃ P : ObjectProperty FunCD.HomotopyCategory,
          fullSubcategory FunCD P = A ∧ IsAccessibleLocalization.{u} P) ∧
        IsPresentableQuasicategory.{u, u + 1} (A : SSet.{u + 1})
      Localized (reducedFunctors C D) ∧
      Localized (excisiveFunctors C D) ∧
      Localized (reducedExcisiveFunctors C D)
