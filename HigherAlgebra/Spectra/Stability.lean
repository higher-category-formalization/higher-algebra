module

public import HigherAlgebra.Spectra.Defs
public import HigherAlgebra.Stable.StableQuasicategory
public import HigherToposTheory.Chapter6.SmallLimitReduction
import HigherAlgebra.Excision.ChangeOfSource
import HigherAlgebra.Excision.StableReducedExcisive
import HigherAlgebra.FiniteSpaces.Colimits
import HigherAlgebra.Stable.FiniteLimits

/-!
# Stability of spectrum objects

If `C` is a quasicategory admitting a final object and pullbacks, then the
quasicategory `Sp(C)` of spectrum objects of `C` is stable. This specializes
`HigherAlgebra.Excision.isStable_reducedExcisiveFunctors` (Higher Algebra,
Proposition 1.4.2.16) to the pointed quasicategory of pointed finite spaces,
which admits finite colimits and in particular pushouts.
-/

public section

open SSet HigherToposTheory
open HigherAlgebra.Excision HigherAlgebra.FiniteSpaces HigherAlgebra.Stable
open LeanFormalizations.Quasicategories (IsFinal IsStableQuasicategory)

universe u

namespace HigherAlgebra.Spectra

/-- The simplicial set of spectrum objects of a quasicategory is a quasicategory. -/
theorem quasicategory_spectrumObjects (C : SSet.{u+1}) [C.Quasicategory] :
    (spectrumObjects C : SSet.{u+1}).Quasicategory :=
  quasicategory_reducedExcisiveFunctors pointedFiniteSpaces.{u} C

/-- If `C` has a final object and pullbacks, then its quasicategory of spectrum
objects is stable. -/
theorem isStable_spectrumObjects {C : SSet.{u+1}} [C.Quasicategory]
    (ht : ∃ t, IsFinal C t) (hp : AdmitsPullbacks C) :
    IsStable (spectrumObjects C : SSet.{u+1}) := by
  let : (pointedFiniteSpaces.{u} : SSet.{u+1}).Quasicategory :=
    pointedFiniteSpaces_quasicategory
  exact isStable_reducedExcisiveFunctors isPointed_pointedFiniteSpaces
    (fun p => admitsFiniteColimits_pointedFiniteSpaces _ p) ht hp

/-- If `C` has a final object and pullbacks, then `Sp(C)` satisfies the shared
`IsStableQuasicategory` predicate. -/
theorem isStableQuasicategory_spectrumObjects {C : SSet.{u+1}} [C.Quasicategory]
    (ht : ∃ t, IsFinal C t) (hp : AdmitsPullbacks C) :
    IsStableQuasicategory (spectrumObjects C : SSet.{u+1}) := by
  let : (spectrumObjects C : SSet.{u+1}).Quasicategory := quasicategory_spectrumObjects C
  exact isStable_iff_isStableQuasicategory.1 (isStable_spectrumObjects ht hp)

end HigherAlgebra.Spectra
