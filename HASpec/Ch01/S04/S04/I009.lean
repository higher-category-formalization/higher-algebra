module

public import HigherAlgebra.Spectra.Defs
public import HigherToposTheory.Chapter5.AdjointCompactObjects
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter5.RightExact
public import HigherToposTheory.Chapter6.SlicePresentability
public import LeanFormalizations.Quasicategories.StableQuasicategories
public import Mathlib.Data.List.TFAE

open CategoryTheory MonoidalClosed SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsStableQuasicategory)
open HigherAlgebra.Spectra

universe u

/-- Higher Algebra, Proposition 1.4.4.9 (p. 159). For a quasicategory `C`, the
following three conditions are equivalent:
(1) `C` is presentable and stable;
(2) there exists a presentable, stable quasicategory `D` and an accessible
    left-exact localization `L : D → C`;
(3) there exists a small quasicategory `E` such that `C` is equivalent to an
    accessible left-exact localization of `Fun(E, Sp)`.

An accessible left-exact localization `D → C` is a left-exact functor `L : D → C`
admitting a fully faithful right adjoint `G : C → D` such that `L ≫ G` preserves
small `κ`-filtered colimits for some small regular cardinal `κ`, matching
HTT Definition 5.2.7.2 and Proposition 5.5.1.2. -/
@[expose] public def HASpec.presentableStableCharacterization : Prop :=
  let Sp : SSet.{u + 1} := spectrumObjects spaces.{u}
  let IsAccessibleLeftExactLocalization (D C : SSet.{u + 1}) : Prop :=
    ∃ (L : D ⟶ C) (G : C ⟶ D),
      IsQuasicategoryLeftAdjoint L G ∧
      SimplicialMap.IsFullyFaithful G ∧
      IsLeftExact L ∧
      ∃ κ : Cardinal.{u}, IsSmallKappaContinuous.{u + 1, u, u} (L ≫ G) κ
  ∀ (C : SSet.{u + 1}) [C.Quasicategory],
    [IsPresentableQuasicategory.{u, u + 1} C ∧ IsStableQuasicategory C,
     ∃ (D : SSet.{u + 1}) (_ : D.Quasicategory),
       IsPresentableQuasicategory.{u, u + 1} D ∧
       IsStableQuasicategory D ∧
       IsAccessibleLeftExactLocalization D C,
     ∃ (E : SSet.{u}) (_ : E.Quasicategory),
       IsAccessibleLeftExactLocalization
         ((ihom ((SSet.uliftFunctor.{u + 1, u}).obj E)).obj Sp) C].TFAE
