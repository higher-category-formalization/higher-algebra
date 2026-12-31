module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter5.RightExact
public import LeanFormalizations.Quasicategories.StableQuasicategories

open CategoryTheory SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsStableQuasicategory)

universe u

/-- Higher Algebra, Lemma 1.4.4.7 (p. 158). Let `C` be a stable quasicategory,
let `C' ⊆ C` be a localization (a full subcategory whose inclusion admits a
left adjoint `L : C → C'`). Then `L` is left exact if and only if `C'` is
stable. -/
@[expose] public def HASpec.localizationStableIffLeftExact : Prop :=
  ∀ (C : SSet.{u}) [C.Quasicategory], IsStableQuasicategory C →
    ∀ (P : ObjectProperty C.HomotopyCategory)
      (L : C ⟶ (fullSubcategory C P : SSet.{u})),
      IsQuasicategoryLeftAdjoint L (fullSubcategory C P).ι →
      (IsLeftExact L ↔ IsStableQuasicategory (fullSubcategory C P : SSet.{u}))
